"""Rebuild the transition from pinned sources, or check the retained kernel export."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "lean"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
MODULES = {
    "CountingKernel": ["starProductBound"],
    "StarCount": ["extend_independent", "number_star"],
    "DeletionBound": ["twoDeletion", "colourCountCriterion"],
    "Threshold": ["expBound", "thresholdBudget"],
    "HighDegree": ["reedAtCap", "reedAtLargeMaximum"],
    "Frontier": ["full_iff_odd_caps"],
    "ScalarBarrier": ["scalarGap", "scalarGrowthImpossible"],
    "AffineBarrier": ["affineGrowthImpossible", "affineBarrierSmall", "smallCapsNoAffine"],
    "TwinObstruction": ["falseTwinHole", "falseTwinNotTight", "fiveColourOfTwinsAndForest"],
    "MycielskiWitness": ["mycTriangleFree", "mycUpper", "mycLower", "witnessNotFive",
                         "witnessSix", "witnessTriangleFree", "witnessParameters",
                         "witnessNoForest", "forestFailure"],
    "StructuralBounds": ["sliceLedger", "residualOfPacking", "transversalOfExcess"],
    "ForestTransfer": ["receiverPartBudget", "receiverFourthContact", "receiverPrivateContacts",
                       "exclusiveOfReceiverBudget", "fiveColourOfReceiverBudgets", "exchangeBalance"],
}
TARGETS = ["TriangleFreeTransition." + name for names in MODULES.values() for name in names]
PRIMITIVES = """Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub
Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
semiOutParam outParam""".split()
PIN = json.loads((HERE / "pins.json").read_text())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def call(argv, cwd, env=None):
    result = subprocess.run(argv, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{argv[0]} exited {result.returncode}\n{result.stdout[-4000:]}")
    return result.stdout.strip()


def kernels(work, export, bins):
    config = work / "nanoda.json"
    config.write_text(json.dumps(dict(export_file_path=str(export), use_stdin=False, num_threads=4,
        permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True, nat_extension=True,
        string_extension=True, stack_size_bytes=1073741824, pp_declars=[], pp_to_stdout=True,
        print_success_message=True)))
    checked = call([bins / "nanoda_bin", config], work)
    require(re.search(r"Checked [\d,]+ declarations with no errors", checked), checked)
    results = {"nanoda_bin": checked}
    for tool, args in [("leanchecker-paranoid", ["--silent", "--from-export"]),
                       ("lean4lean", ["--import"]), ("con-leche", []), ("con-ron", []),
                       ("leanchecker", ["--silent", "--from-export"])]:
        call([bins / tool, *args, export], work)
        results[tool] = "exit 0"
    return results


def dependencies(project):
    old = project / "manuscript/repro"
    report = old / "results/orbit-kernel.json"
    require(sha(report) == PIN["previous_report_sha256"], "previous certification report changed")
    hashes = {it["module"]: it["source_sha256"] for it in json.loads(report.read_text())["checks"]}
    ordered = {}

    def visit(name):
        if name in ordered or name.startswith("Mathlib"):
            return
        path = (SRC if name in MODULES else old / "src") / (name + ".lean")
        if name not in MODULES:
            require(sha(path) == hashes[name], f"original source changed: {name}")
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                for dep in line.split()[1:]:
                    visit(dep)
        ordered[name] = path

    for name in MODULES:
        visit(name)
    return ordered


def rebuild(work, bins, project, lib, record):
    paths = []
    for name, revision in PIN["git_pins"].items():
        dep = lib if name == "mathlib" else lib / ".lake/packages" / name
        require(call(["git", "rev-parse", "HEAD"], dep) == revision, f"revision: {name}")
        require(not call(["git", "--no-optional-locks", "status", "--porcelain", "-uno"], dep),
                f"modified tracked dependency: {name}")
        paths.append(dep / ".lake/build/lib/lean")
    require(sha(lib / "lake-manifest.json") == PIN["manifest_sha256"], "manifest mismatch")
    env = dict(os.environ, LEAN_SYSROOT=str(bins.parent),
               LEAN_PATH=os.pathsep.join(map(str, [work, *paths, bins.parent / "lib/lean"])),
               PATH=str(bins) + os.pathsep + os.environ["PATH"])
    version = call([bins / "lean", "--version"], work)
    require(PIN["lean_commit"] in version, "wrong Lean release")
    require({s.stem for s in SRC.glob("*.lean")} == MODULES.keys() | json.loads((HERE / "frontier/targets.json").read_text())["modules"].keys(), "unchecked source module")
    ordered = dependencies(project)
    for name, source in ordered.items():
        shutil.copyfile(source, work / (name + ".lean"))
        out = call([bins / "lean", "-R", work, "-o", name + ".olean", name + ".lean"], work, env)
        require("declaration uses 'sorry'" not in out, f"placeholder: {name}")
        if name in MODULES:
            call([bins / "leanchecker", name], work, env)
        print("built", name, flush=True)
    shutil.copyfile(HERE / "Endpoints.lean", work / "Endpoints.lean")
    call([bins / "lean", "Endpoints.lean"], work, env)
    control = (HERE / "Endpoints.lean").read_text().replace("196 ≤ G.maxDegree", "195 ≤ G.maxDegree")
    (work / "NegativeControl.lean").write_text(control)
    test = subprocess.run([bins / "lean", "NegativeControl.lean"], cwd=work, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    require(test.returncode and "195 ≤ G.maxDegree" in test.stdout and "196 ≤ G.maxDegree" in test.stdout,
            f"unexpected control outcome: {test.stdout}")
    wrapper = work / "TransitionChecks.lean"
    wrapper.write_text("".join(f"import {name}\n" for name in MODULES) +
                       "".join(f"#print axioms {target}\n" for target in TARGETS))
    axioms = call([bins / "lean", "-o", "TransitionChecks.olean", wrapper], work, env)
    for target in TARGETS:
        match = re.search(re.escape("'" + target + "'") +
                          r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", axioms)
        require(match and set(filter(None, (match[1] or "").split(", "))) <= set(AXIOMS), target)
    export = work / "terms.jsonl"
    with export.open("wb") as out:
        subprocess.run([bins / "leanexport", "TransitionChecks", "--", *TARGETS, *PRIMITIVES],
                       cwd=work, env=env, stdout=out, check=True)
    results = kernels(work, export, bins)
    checked_sources = {name: sha(work / (name + ".lean")) for name in ordered}
    require(all(sha(source) == checked_sources[name] for name, source in ordered.items()),
            "a source file changed during verification")
    result = dict(lean=version, previous_modules=[n for n in ordered if n not in MODULES],
        sources=checked_sources, new_modules=list(MODULES), targets=TARGETS,
        per_new_module_leanchecker="all exit 0", endpoint_check="accepted",
        negative_control=test.stdout.strip(), axioms=axioms, independent_checks=results,
        export_bytes=export.stat().st_size, export_sha256=sha(export),
        binaries={n: sha(bins / n) for n in sorted(set(results) | {"lean", "leanexport"})})
    if record:
        record.mkdir(exist_ok=True, parents=True)
        with export.open("rb") as src, (record / "proof.jsonl.gz").open("wb") as dst:
            with gzip.GzipFile(filename="", mode="wb", fileobj=dst, mtime=0, compresslevel=6) as gz:
                shutil.copyfileobj(src, gz)
        result["gzip_sha256"] = sha(record / "proof.jsonl.gz")
        (record / "certification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(results, indent=2), "targets", len(TARGETS), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bin", type=Path, required=True)
    p.add_argument("--mathlib", type=Path)
    p.add_argument("--project", type=Path, default=HERE.parents[1] / "Five-Colouring — Girth ≥ 4")
    p.add_argument("--record", type=Path, help="retain a rebuilt export and a fresh report here")
    p.add_argument("--bundle-only", action="store_true")
    opt = p.parse_args()
    bins = opt.bin.expanduser().resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if opt.bundle_only:
            report = json.loads((HERE / "certification.json").read_text())
            bundle = HERE / "proof.jsonl.gz"
            require(sha(bundle) == report["gzip_sha256"], "compressed export hash")
            export = work / "terms.jsonl"
            with gzip.open(bundle, "rb") as inp, export.open("wb") as out:
                shutil.copyfileobj(inp, out)
            require(sha(export) == report["export_sha256"], "export hash")
            print(json.dumps(kernels(work, export, bins), indent=2))
        else:
            if not opt.mathlib:
                p.error("--mathlib is required for a source rebuild")
            rebuild(work, bins, opt.project.expanduser().resolve(), opt.mathlib.expanduser().resolve(),
                    opt.record.resolve() if opt.record else None)


if __name__ == "__main__":
    main()
