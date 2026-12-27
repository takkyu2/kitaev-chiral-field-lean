#!/usr/bin/env python3
"""One deterministic pass over the project, its two Lean interfaces and its witnesses,
or an offline static/manifest verification via --manifest."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
GOAL = "Kitaev.theorem_I"
TC = "leanprover/lean4:v4.36.0"
REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LICENSE = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
BANNED = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by|extern|"
    r"opaque|partial|elab|macro|run_tac|run_cmd|ofReduceBool|ofReduceNat|"
    r"trustCompiler|debug_skipKernelTC)\b"
)
SLOT = "private axiom requested_statement : Claim.TheoremI"
ROOT_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "LICENSE",
              "comparator.json", "formalization.yaml", "CITATION.cff")
JOBS = ("quadrature", "columns", "axioms", "interface")
MAX_REPO_BYTES = 500 * 1024 * 1024


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def capture(*args):
    return subprocess.check_output(args, encoding="utf-8").strip()


def obj(path):
    def pairs(rows):
        result = dict(rows)
        require(len(rows) == len(result), f"Duplicate key in {path}")
        return result
    return json.loads(read(path), object_pairs_hook=pairs)


def verify_static_metadata():
    require(sha256(Path("LICENSE").read_bytes()).hexdigest() == LICENSE, "License digest")
    require(read("lean-toolchain").strip() == TC, "Toolchain pin")
    deps = obj("lake-manifest.json")["packages"]
    require([p["rev"] for p in deps if p["name"] == "mathlib"] == [MATHLIB], "Mathlib manifest")
    for dep in deps:
        name = dep["name"]
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name) and dep["type"] == "git", name)
    require(obj("comparator.json") == dict(challenge_module="Challenge",
            solution_module="Solution", theorem_names=[GOAL], permitted_axioms=AXIOMS),
            "Comparator target or axiom policy changed")
    metadata = obj("formalization.yaml")
    person = dict(name="Kou Misaki", github="takkyu2", orcid="0009-0002-7439-7066")
    project = metadata["project"]
    require(metadata["version"] == "v0.4" and project["license"] == "Apache-2.0" and
            project["authors"] == [person] and project["responsible_maintainers"] == [person] and
            0 < len(project["name"]) <= 300 and 0 < len(project["description"]) <= 10000,
            "Project metadata contract")
    require(metadata["alignment"]["targets"] == [GOAL], "Metadata target")
    status = metadata["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0 and
            status["axioms"] == AXIOMS, "Proof status")
    require(status["main_results"] == [dict(declaration=GOAL, file="Solution.lean",
            sorry_count=0, axioms=AXIOMS, comparator_config="comparator.json",
            literature_dependencies=[])], "Metadata result")
    cff = read("CITATION.cff")
    require(f'title: "{project["name"]}"' in cff and "license: Apache-2.0" in cff and
            f'https://orcid.org/{person["orcid"]}' in cff and
            'repository-code: "https://github.com/takkyu2/kitaev-chiral-field-lean"' in cff,
            "CITATION.cff alignment")
    return deps


def verify_metadata():
    deps = verify_static_metadata()
    require(REV in capture("lean", "--version"), "Lean revision")
    for dep in deps:
        name = dep["name"]
        path = Path(".lake/packages") / name
        git = ["git", "--no-optional-locks", "-C", str(path)]
        require(capture(*git, "rev-parse", "HEAD") == dep["rev"], f"Revision of {name}")
        require(not capture(*git, "status", "--porcelain", "--untracked-files=all"),
                f"Modified dependency sources in {name}")
    print(f"Checked revisions and clean worktrees of {len(deps)} dependency packages.")


def source_check():
    graph = {}
    longest = 0
    total_lines = 0
    files = list(Path(".").glob("*.lean"))
    files += list(Path("Chiral").rglob("*.lean")) + list(Path("scripts").rglob("*.lean"))
    files = sorted(files)
    challenge = read("Challenge.lean")
    head, sep, _ = challenge.partition("/- Independent statement slot")
    require(sep and head.rstrip() + "\n\nend Kitaev\n" == read("Chiral/MainStatement.lean"),
            "Public definitions differ")
    require(challenge.count(SLOT) == 1 and
            challenge.count("theorem theorem_I : Claim.TheoremI := requested_statement") == 1,
            "Independent specification")
    for p in files:
        name = ".".join(p.with_suffix("").parts)
        src = read(p)
        lines = len(src.splitlines())
        total_lines += lines
        longest = max(longest, lines)
        require(src.startswith("module\n") and lines <= 10000 and not p.is_symlink(),
                f"Module or line count: {p}")
        if name == "Challenge":
            require(lines <= 1000 and p.stat().st_size <= 100*1024, "Challenge size")
            src = src.replace(SLOT, "")
        if name.startswith("scripts."):
            continue
        code = re.sub(r"/-.*?-/|--[^\n]*", "", src, flags=re.S)
        match = BANNED.search(code)
        require(not match, f"Disallowed construct in {p}: {match}")
        imports = re.findall(r"^(?:public )?import (.+)$", code, flags=re.M)
        require(imports and all(m == "Mathlib" or re.fullmatch(r"Chiral\.\w+", m)
                                for m in imports), f"Imports of {name}")
        if name == "Challenge":
            require(imports == ["Mathlib"], "Challenge must import Mathlib only")
        else:
            graph[name] = [m for m in imports if m != "Mathlib"]
    seen = set()
    active = set()

    def visit(n):
        require(n not in active and n in graph, f"Import cycle or missing module: {n}")
        if n in seen:
            return
        active.add(n)
        for dep in graph[n]:
            visit(dep)
        active.remove(n)
        seen.add(n)

    visit("Solution")
    require(seen == set(graph), f"Unreferenced source modules: {set(graph)-seen}")
    lean_manifest = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n"
                            for p in files)
    paths = files + [Path(n) for n in ROOT_FILES]
    paths += list(Path("scripts").glob("*.py")) + list(Path("scripts").glob("*.sh"))
    manifest = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n"
                       for p in sorted(paths))
    print(f"Solution closure: {len(graph)} modules. Total Lean files: {len(files)} ({total_lines} lines). Longest: {longest} lines.")
    print(f"Challenge: {len(challenge.splitlines())} lines, {len(challenge.encode())} bytes.")
    print(f"lean-sha256:   {sha256(lean_manifest.encode()).hexdigest()}")
    print(f"inputs-sha256: {sha256(manifest.encode()).hexdigest()} ({len(paths)} files)")
    return sorted(graph), manifest


def check_repo_footprint():
    total_bytes = 0
    total_files = 0
    for folder, subdirs, filenames in os.walk("."):
        subdirs[:] = sorted(d for d in subdirs if d not in (".lake", ".git", "__pycache__"))
        for d in subdirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink: {folder}/{d}")
        for name in sorted(filenames):
            if name == ".DS_Store":
                continue
            p = Path(folder, name)
            require(p.is_file() and not p.is_symlink(), f"Unexpected non-regular file: {p}")
            total_files += 1
            total_bytes += p.stat().st_size
    require(total_bytes <= MAX_REPO_BYTES, f"Repository exceeds 500 MiB: {total_bytes} B")
    print(f"Repository footprint: {total_files} files, {total_bytes:,} bytes ({total_bytes / (1024*1024):.2f} MiB).")


def run_manifest():
    verify_static_metadata()
    _, manifest = source_check()
    check_repo_footprint()
    recorded = Path("docs/verification/sources.sha256")
    require(recorded.exists(), "Missing docs/verification/sources.sha256")
    require(read(recorded) == manifest, "Source manifest mismatch against docs/verification/sources.sha256")
    print("Offline manifest and static contract checks passed.")


def transcript(output, label, args, env):
    log = output / (label + ".log")
    with log.open("xb") as handle:
        p = subprocess.run(args, env=env, stdout=handle, stderr=subprocess.STDOUT)
    text = read(log)
    if p.returncode or "PANIC" in text or "declaration uses " + chr(96) + "sorry" in text:
        raise RuntimeError(f"{label} failed, see {log}\n{text[-3000:]}")
    return text


def check_axioms(log):
    expected = re.findall(r"^#print axioms (\S+)$", read("scripts/Axioms.lean"), re.M)
    require(expected and expected[0] == GOAL and len(expected) == len(set(expected)), "Axiom list")
    results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", log)
    require([n for n, _ in results] == expected, f"Incomplete axiom report\n{log}")
    for name, raw in results:
        used = {v.strip() for v in raw.split(",")}
        require(used <= set(AXIOMS), f"Unexpected axiom for {name}")
        if name == GOAL:
            require(used == set(AXIOMS), "Principal axiom report differs from metadata")


def run():
    threads = ("LEAN_NUM_THREADS LEAN_IMPORT_WORKERS OMP_NUM_THREADS OPENBLAS_NUM_THREADS "
               "MKL_NUM_THREADS VECLIB_MAXIMUM_THREADS BLIS_NUM_THREADS NUMEXPR_NUM_THREADS")
    require(sys.platform == "linux" and not sys.flags.optimize and sys.flags.utf8_mode and
            all(os.getenv(k) == "1" for k in threads.split()) and
            os.getenv("VERIFY_JOBS") == "4" and os.getenv("PYTHONHASHSEED") == "0" and
            not os.getenv("LEAN_PATH"), "Use VERIFY_JOBS=4 scripts/verify.sh on Linux")
    started = time.monotonic()
    verify_metadata()
    modules, manifest = source_check()
    output = Path(tempfile.mkdtemp(prefix="kitaev-chiral-verify-", dir=".lake")).resolve()
    (output / "sources.sha256").write_text(manifest)
    inventory = output / "modules.txt"
    inventory.write_text("".join(m + "\n" for m in modules))
    print("Verification directory:", output.relative_to(ROOT), flush=True)
    print(capture("lean", "--version"))
    print(f"Mathlib {MATHLIB}, Python {sys.version.split()[0]}")
    print("Single pass. Four workers maximum, single-threaded Lean and BLAS.")
    if os.getenv("PALOMAR"):
        transcript(output, "registry", [sys.executable, "-B", "scripts/registry.py",
                                        str(output / "sources.sha256")], os.environ.copy())
        print("PalomarSubmission static checks passed.", flush=True)
    # Build the two roots in one invocation. Keep previous artifacts for incremental use.
    transcript(output, "build", ["lake", "--no-ansi", "--no-cache", "build",
                                  "Challenge", "Solution"], os.environ.copy())
    env = os.environ.copy()
    env["LEAN_PATH"] = capture("lake", "env", "printenv", "LEAN_PATH")
    project = (ROOT / ".lake/build/lib/lean").resolve()
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep)]
    for mod in modules + ["Challenge"]:
        objfile = Path(*mod.split(".")).with_suffix(".olean")
        require([p for p in paths if (p / objfile).exists()] == [project],
                f"Missing or shadowed compiled module: {mod}")
    lib = Path(capture("lean", "--print-prefix"), "lib/lean/libLake_shared.so")
    lean = ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]
    witness = [sys.executable, "-B", "scripts/witnesses.py"]
    commands = {
        "quadrature": [*witness, "quadrature"],
        "columns": [*witness, "columns"],
        "axioms": [*lean, "scripts/Axioms.lean"],
        "interface": [*lean, f"--load-dynlib={lib}", "--run", "scripts/Interface.lean",
                      "comparator.json", str(inventory)],
    }
    # No comparison pass reruns a job. Baselines are the saved outputs of the first pass.
    with ThreadPoolExecutor(max_workers=4) as pool:
        pending = {k: pool.submit(transcript, output, k, commands[k], env) for k in JOBS}
        for k in JOBS:
            result = pending[k].result()
            if k == "axioms":
                check_axioms(result)
            if k == "interface":
                require("Compared the full theorem" in result, "Interface did not finish")
            baseline = Path("docs/verification") / (k + ".log")
            if baseline.exists():
                require(read(baseline) == result, f"{k} differs from the committed baseline")
            print(f"{k}: {sha256(result.encode()).hexdigest()}", flush=True)
    for row in manifest.splitlines():
        digest, path = row.split("  ", 1)
        require(sha256(Path(path).read_bytes()).hexdigest() == digest, f"Changed input: {path}")
    recorded = Path("docs/verification/sources.sha256")
    if recorded.exists():
        require(read(recorded) == manifest, "Source manifest mismatch")
    print(f"All local checks passed in {time.monotonic()-started:.2f} s.", flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--manifest"]:
        run_manifest()
    elif len(sys.argv) == 1:
        run()
    else:
        raise SystemExit("Usage: scripts/check.py [--manifest]")
