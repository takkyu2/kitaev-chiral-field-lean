"""Run the installed PalomarSubmission source checks on the verified project inputs."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import yaml

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = Path(os.environ["PALOMAR"]).resolve(strict=True)
sys.path.insert(0, str(PALOMAR))

from scripts import source_requirements as sr, submission_contract as sc, verify_submission as vs


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def snapshot(manifest):
    """Keep dev scripts in the host's scratch tree outside the inspected source root."""
    root = Path(tempfile.mkdtemp(dir=ROOT / ".lake", prefix="kitaev-chiral-registry-inputs-"))
    for row in manifest.read_text().splitlines():
        digest, name = row.split("  ", 1)
        rel = Path(name)
        require(not rel.is_absolute() and ".." not in rel.parts and
                (rel.parent.as_posix() in (".", "Chiral", "scripts")), name)
        source = ROOT / rel
        require(source.resolve() == source and source.is_file(), name)
        data = source.read_bytes()
        require(sha256(data).hexdigest() == digest, name)
        path = root / rel
        path.parent.mkdir(exist_ok=True)
        with path.open("xb") as handle:
            handle.write(data)
    return root


def run(manifest):
    require(vs.ROOT == PALOMAR, "Unexpected registry checkout")
    root = snapshot(manifest)
    print("Installed PalomarSubmission source inspection, PyYAML", yaml.__version__)
    for f in ("scripts/verify_submission.py", "scripts/submission_contract.py",
              "scripts/source_requirements.py", "checker-revisions.json"):
        print(sha256((PALOMAR / f).read_bytes()).hexdigest(), f)
    meta = sc.load_formalization_metadata(root / "formalization.yaml")
    provenance = sc.normalized_provenance(meta)
    print(meta["version"], provenance["result_origin"], provenance["repository_role"])
    print(meta["classification"])
    require(sc.declared_orcids(meta, provenance) == ["0009-0002-7439-7066"], "ORCID")
    config = vs.load_comparator_config(root / "comparator.json")
    require(config["theorem_names"] == meta["alignment"]["targets"] and
            "external_kernels" not in config, "Comparator policy")
    print(config["theorem_names"], config["permitted_axioms"])
    lic = vs.repository_license_file(root)
    cit = yaml.safe_load((root / "CITATION.cff").read_text())
    require(lic.name == "LICENSE" and cit["license"] == meta["project"]["license"] ==
            "Apache-2.0" and cit["title"] == meta["project"]["name"], "Citation")
    print(lic.name, sha256(lic.read_bytes()).hexdigest())
    toolchain = (root / "lean-toolchain").read_text().strip()
    record = json.loads((PALOMAR / "checker-revisions.json").read_text())["checkers"][toolchain]
    checker = Path(shutil.which("con-ron")).resolve(strict=True)
    digest = sha256(checker.read_bytes()).hexdigest()
    require(record["binary_sha256"]["con-ron"] == digest, "Checker revision")
    print("Lean", vs.supported_toolchain(toolchain), "con-ron", record["release_tag"], digest)
    packages = vs.manifest_packages(root)
    mathlib, = (p for p in packages if p["name"] == "mathlib")
    require(vs.allowed_roots()[1][mathlib["repository"].lower()]["include_semver_release_tags"],
            "Mathlib source restriction")
    print(len(packages), "pinned packages", mathlib["repository"], mathlib["revision"])
    counts, issues = sr.inspect_lean_sources(root)
    require(not issues, issues)
    files = sr.lean_source_files(root)
    rows = json.loads(subprocess.check_output(["lean", "-j1", "--deps-json", *files],
                                              cwd=ROOT))["imports"]
    headers = {p: vs.parse_lean_header(json.dumps({"imports": [row]}))
               for p, row in zip(files, rows, strict=True)}
    require(all(h.is_module for h in headers.values()), "Lean module flags")
    q = root / "Challenge.lean"
    require(headers[q].imports == ("Mathlib",) and q.stat().st_size <= vs.MAX_CHALLENGE_BYTES and
            sr.physical_lines(q.read_text()) <= vs.MAX_CHALLENGE_LINES, "Challenge restrictions")
    print(counts["files_checked"], "Lean modules. Challenge imports", *headers[q].imports)
    print("Static checks passed.")


if __name__ == "__main__":
    run(Path(sys.argv[1]))
