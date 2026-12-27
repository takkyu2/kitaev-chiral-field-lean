# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module inventory](Modules.md) · [Comparator log](verification/result.log) ·
[Timings](verification/times.log) · [Axioms](verification/axioms.log) ·
[Interface audit](verification/interface.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the complete Linux x86-64 verification executed directly
on this standalone repository on 2026-12-27 UTC, together with the offline
integrity checks and static contract audits. Following the Linux verification
run, only the release title metadata in [`README.md`](../README.md),
[`CITATION.cff`](../CITATION.cff), and
[`formalization.yaml`](../formalization.yaml) (together with this document and
[`docs/verification/sources.sha256`](verification/sources.sha256)) were
synchronized to the final paper title (*Weak-Field Chiral Spin Liquid in the
Kitaev Honeycomb Model*), leaving all `1,087` `.lean` files, `comparator.json`,
`lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, `LICENSE`, and
`scripts/` byte-for-byte identical (preserving `lean-sha256` unchanged).

## Dual-kernel comparison summary

The comparison target in [`comparator.json`](../comparator.json) is
`Kitaev.theorem_I : Kitaev.Claim.TheoremI`. [`Challenge.lean`](../Challenge.lean)
imports only `Mathlib`, defines the microscopic spin model and theorem
statement independently, and places a single `private axiom requested_statement`
in the statement slot. [`Solution.lean`](../Solution.lean) never imports
`Challenge.lean`, shares identical model definitions via
[`Chiral/MainStatement.lean`](../Chiral/MainStatement.lean), and uses only
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry` and zero `native_decide`.

On 2026-12-27 UTC (`15:11:11` to `15:18:25` UTC),
[`scripts/record_compare.py`](../scripts/record_compare.py) ran
[`scripts/compare.sh`](../scripts/compare.sh) inside `bubblewrap` on a Linux
x86-64 host, adding `con-ron --jobs=2 --verified` only to a temporary
configuration file while keeping [`comparator.json`](../comparator.json) free
of `external_kernels`
([`result.log`](verification/result.log), [`times.log`](verification/times.log)):

| Stage | Result | Elapsed time |
| --- | --- | ---: |
| `con-ron --jobs=2 --verified` | Accepted `89,765` exported declarations | `53.483 s` |
| Lean `4.36.0` default kernel | Accepted solution | `304.406 s` |
| Total (dependency check, export, comparison, both kernels) | Exit code `0` (`Your solution is okay!`) | `433.700 s` |

Across `866` process-tree samples (at `0.5 s` intervals, including `bubblewrap`
children), the peak sampled aggregate process-tree RSS was
`7,836,248 KiB` (about `7.47 GiB`) and the peak sampled single-process `VmHWM`
was `7,722,264 KiB`. Aggregate RSS counts shared pages once per process and
short sub-interval peaks can lie between samples.

## Verification workflow on the Linux host (2026-12-27 UTC)

All Lean builds and kernel replays were executed on the Linux x86-64 host with
`LEAN_NUM_THREADS=1`, `LEAN_IMPORT_WORKERS=1`, single-threaded BLAS, and
`PYTHONHASHSEED=0`:

1. **Full build and local audit pass (`scripts/verify.sh`).**
   `lake --no-ansi --no-cache build Challenge Solution` compiled all `1,084`
   solution modules (`Solution.lean` and `1,083` modules under `Chiral/`) and
   `Challenge.lean` with zero warnings (`20,421` Lake jobs, exit code `0`).
   A single `VERIFY_JOBS=4` pass then verified all `9` pinned dependencies,
   `PalomarSubmission` static contract checks, both exact rational witness jobs
   (`quadrature` and `columns`), the `92`-declaration axiom audit
   (`scripts/Axioms.lean`), and the `14,992`-declaration interface audit
   (`scripts/Interface.lean`), exiting with status `0`.
2. **Dual-kernel Lake Comparator replay (`scripts/record_compare.py`).**
   Running [`scripts/compare.sh`](../scripts/compare.sh) inside `bubblewrap`
   replayed `Kitaev.theorem_I` from the exported `.olean` artifacts through
   both `con-ron --jobs=2 --verified` (`89,765` exported declarations accepted
   in `53.483 s`) and Lean `4.36.0`'s default kernel (accepted in `304.406 s`),
   completing in `433.700 s` with `7.47 GiB` peak sampled aggregate RSS
   ([`result.log`](verification/result.log), [`times.log`](verification/times.log)).

## Scope of local audits

| Audit | Scope and result | Saved transcript |
| --- | --- | --- |
| Interface and declaration audit | All `1,084` solution modules (`14,992` logical declarations: `11,692` theorems, `2,849` definitions; `56` recursive and `3` constructor-index helpers verified outside the logical closure; `11,835` local declarations reached by `Kitaev.theorem_I`), all `366` challenge model declarations (`71` theorems, `275` definitions; `5` recursive and `1` constructor-index helpers), and exact `Lake.Check.compareAt` agreement with zero definition holes | [`interface.log`](verification/interface.log) |
| Axiom audit | All `92` checked declarations (`42` reached by `Kitaev.theorem_I`, `50` additional corollaries) depend solely on `[propext, Classical.choice, Quot.sound]` | [`axioms.log`](verification/axioms.log) |
| Quadrature witness | Independent exact rational reconstruction of the degree-14 polynomial, 14 lower endpoints, and 29 upper endpoints matching [`Chiral/Nodes14.lean`](../Chiral/Nodes14.lean) | [`quadrature.log`](verification/quadrature.log) |
| Column and moment witnesses | Independent exact rational reconstruction of 62 odd moments (denominator $10^{120}$), two cyclic Jacobi chains and common/transverse chains (14 rows, denominator $10^{32}$), and primary/adjoint trial column checks matching `Chiral/WalkAnchors.lean`, `Chiral/BathData.lean`, `Chiral/SpokeJacobi.lean`, and the integer certificates | [`columns.log`](verification/columns.log) |
| `PalomarSubmission` static audit | Verified `v0.4` metadata, ORCID `0009-0002-7439-7066`, `comparator.json` (no `external_kernels`), Apache-2.0 `LICENSE`, `CITATION.cff`, `con-ron` SHA-256, 9 pinned packages, `1,087` `module` Lean files, and `Challenge.lean` importing only `Mathlib` within size limits | [`registry.log`](verification/registry.log) |

No Lean proof reads the output of any Python script; the integer data are
checked entirely inside Lean by integer arithmetic, and `scripts/witnesses.py`
provides an independent deterministic cross-check using only the Python
standard library.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`9` pinned packages) |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| `lean-sha256` (1,087 Lean files, unchanged) | `f430aae83b11059cf985b1d1865244c77535db6ae1e6f6fb9bad636a7169cfba` |
| `inputs-sha256` (1,106 verification inputs, final tree) | `22749b0e3ccf51deeece3839a59eb6af892872ac038762435bbe2711a205eaa1` |
| `inputs-sha256` (2026-12-27 UTC Linux VM timed run, pre-title-sync) | `49df7a4b92b182ff3fb64c1d2df90e0bc244532f5a95cef11a82ef11dda1759c` |
| `comparator.log` SHA-256 | `4542f8a927641439034184259d1f698cd2935fc3eb05fd76683555e69170c3e2` |
| Lean source inventory | `1,087` `module` files (`105,258` lines), longest `4,676` lines; `Challenge.lean` `746` lines / `32,526` bytes |

## Reproducing the verification

To validate all `1,106` recorded verification inputs, metadata contracts, and
exact rational witnesses offline without invoking Lean:

```bash
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
python3 -B scripts/witnesses.py quadrature | diff -u docs/verification/quadrature.log -
python3 -B scripts/witnesses.py columns | diff -u docs/verification/columns.log -
```

To reproduce the full Linux x86-64 verification and dual-kernel comparison
(with Lean `4.36.0`, Mathlib `v4.36.0` cache, `bubblewrap`, `taskset`, and
Palomar's `con-ron` binary installed):

```bash
PALOMAR=/opt/palomar/PalomarSubmission VERIFY_JOBS=4 ./scripts/verify.sh
python3 -B scripts/record_compare.py
```

These timings and resource measurements reflect the local Linux verification
host and do not constitute an independent third-party review or Palomar
Registry acceptance decision.
