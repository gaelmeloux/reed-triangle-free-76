# Reproduction guide

Run these commands from a checkout of the tagged version. From the repository root, `shasum -a 256 -c SHA256SUMS` checks the distributed files. The audit reports distinguish earlier retained checks, replays during the audit, and the spot checks used to prepare this release.

## Exact numerical checks

Use Python with assertions **enabled** (no `-O`, no `PYTHONOPTIMIZE`). The audit used Python 3.13.5, NetworkX 3.7, NumPy 2.5.5 and SciPy 1.18.1. From `source/`:

```sh
python3 -B checks/Cap77Coverage.py > /tmp/Cap77Coverage.json
cmp checks/Cap77Coverage.json /tmp/Cap77Coverage.json
python3 -B checks/Cap77IntegrationAudit.py > /tmp/Cap77IntegrationAudit.json
cmp checks/Cap77IntegrationAudit.json /tmp/Cap77IntegrationAudit.json
python3 -B checks/Cap77WidthPlanes.py > /tmp/Cap77WidthPlanes.json
cmp checks/Cap77WidthPlanes.json /tmp/Cap77WidthPlanes.json
```

Coverage checks the completeness and linkage of selected receipts; it cannot replace regeneration. For the main independent finite bounds, run the following from the same directory and compare JSON with the corresponding files in `checks/`. The full runs take substantially longer.

```sh
python3 -B checks/Cap77NarrowBudgetIndependent.py
python3 -B checks/Cap77RetainedChord.py
python3 -B checks/Cap77RetainedChordIndependent.py
python3 -B checks/Cap77PositiveAudit.py --controls
python3 -B checks/Cap77PositiveAudit.py --all
```

The main and independent numerical inputs, historical receipts, exact arithmetic checks and their comparisons are indexed in the [computational audit](evidence/compute/COMPUTATIONAL_AUDIT.md) and [command ledger](evidence/compute/out/replay_manifest.json). For the primary binary projection and signature cross-check, use [nauty 2.9.3](https://pallini.di.uniroma1.it/), put its tarball at `source/.local/nauty2_9_3.tar.gz`, and verify it against [the pinned hash](source/nauty-2.9.3.sha256) from `source/`. Extract into `.local/nauty2_9_3` and build the shared-library objects with `./configure --enable-shared && make`. The [Python helper](source/checks/Cap77NarrowBinaryShapes.py) lists the specific objects it links; it checks each returned permutation before reindexing. Then run `python3 -Bu checks/Cap77NarrowBinary.py` and `python3 -B checks/Cap77PositiveAudit.py --compare-primary-shapes --shapes 9`.

## Lean source and export replay

Use **Lean 4.37.0-rc1** explicitly, with built Mathlib at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its pinned dependencies. The [Lean scope note](evidence/lean/LEAN-SCOPE.md) and [module provenance](evidence/lean/module-provenance.json) distinguish staged fresh endpoints from retained imports. The audit did not finish an all-fresh rebuild. The included cold-build driver is adapted only to accept external installation paths. It expects Lean, leanexport, leanchecker and the listed independent checkers in `LEAN_BIN`, and the built checkout in `MATHLIB`. Run in a separate build directory from the repository root:

```sh
mkdir -p .build/lean
cp evidence/lean/reproduce_lean.py .build/lean/
LEAN_BIN=/absolute/path/to/lean/bin MATHLIB=/absolute/path/to/mathlib \
  python3 -B .build/lean/reproduce_lean.py
```

To replay the already archived cap-77 terms without a source rebuild, download `cap77-retained.jsonl.gz` from the release. Decompress it with `gzip -dc cap77-retained.jsonl.gz > cap77-retained.jsonl`. Verify its uncompressed size (222,810,881 bytes) and SHA-256 (`c715703d0f9724a607db1e05cf27b68f56a7ecfe9d59b7a0afaef84134026654`). With the corresponding checker binaries, run:

```sh
con-ron cap77-retained.jsonl
leanchecker-paranoid --silent --from-export cap77-retained.jsonl
```

For Nanoda, set `export_file_path` to the absolute path of the same file in a copy of [the release config template](evidence/lean/nanoda-retained.template.json), and run `nanoda_bin path/to/config.json`. The retained replay accepted 34,566 declarations with only `propext`, `Classical.choice`, and `Quot.sound` permitted. See [the recorded status](evidence/lean/status.json) for the other checkers and for the staged aggregate export (277,058,992 uncompressed bytes; SHA-256 `84115c28f7c85a785275e73d37eb3edece89d50b20e3231d67291b2fb689696b`). A replay proves only the statements as typed. In particular it does not discharge premises of the conditional cap-77 endpoint.
