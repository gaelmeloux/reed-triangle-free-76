"""Check the continuation from fresh source builds or replay its retained proof terms.

Source mode uses --mathlib and optionally --record checks/frontier. Replay mode
uses --bundle-only, optionally --bundle-dir for an alternative bundle location
and --record for a fresh replay receipt. See REUSABLE_RESULTS.md for tool pins.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from verify import AXIOMS, HERE, MODULES, PIN, PRIMITIVES, SRC, call, kernels, require, sha

FRONTIER = HERE / "frontier"
REGISTRY = FRONTIER / "targets.json"
ENDPOINTS = FRONTIER / "Endpoints.lean"
OLD_REPORT = HERE / "certification.json"
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "lean4lean",
         "nanoda_bin", "con-leche", "con-ron")


def binary_hashes(bins):
    return {name: sha(bins / name) for name in TOOLS}


def build_environment(work, bins, lib):
    paths = []
    for name, revision in PIN["git_pins"].items():
        dep = lib if name == "mathlib" else lib / ".lake/packages" / name
        require(call(["git", "rev-parse", "HEAD"], dep) == revision, f"revision mismatch for {name}")
        require(not call(["git", "--no-optional-locks", "status", "--porcelain", "-uno"], dep),
                f"modified tracked dependency {name}")
        paths.append(dep / ".lake/build/lib/lean")
    require(sha(lib / "lake-manifest.json") == PIN["manifest_sha256"], "Mathlib manifest mismatch")
    return dict(os.environ, LEAN_SYSROOT=str(bins.parent),
                LEAN_PATH=os.pathsep.join(map(str, [work, *paths, bins.parent / "lib/lean"])),
                PATH=str(bins) + os.pathsep + os.environ["PATH"])


def source_graph(project, registry):
    require(sha(OLD_REPORT) == registry["legacy_report_sha256"], "legacy report mismatch")
    legacy = json.loads(OLD_REPORT.read_text())
    require(set(legacy["new_modules"]) == set(MODULES), "legacy module set changed")
    modules = set(registry["modules"])
    require(modules.isdisjoint(MODULES), "new modules shadow a legacy module")
    sources_on_disk = {p.stem for p in SRC.glob("*.lean")}
    require(sources_on_disk == modules | set(MODULES),
            f"registry and source directory differ: {sources_on_disk ^ (modules | set(MODULES))}")
    original = project / "manuscript/repro"
    report = original / "results/orbit-kernel.json"
    require(sha(report) == PIN["previous_report_sha256"], "original certification report mismatch")
    originals = {r["module"]: r["source_sha256"] for r in json.loads(report.read_text())["checks"]}
    sources, imports = {}, {}

    def visit(name):
        if name in sources:
            return
        if name in modules or name in MODULES:
            path = SRC / (name + ".lean")
        else:
            require(name in originals, f"unregistered dependency {name}")
            path = original / "src" / (name + ".lean")
        if name not in modules:
            if name in legacy["sources"]:
                require(sha(path) == legacy["sources"][name], f"legacy source changed: {name}")
            if name in originals:
                require(sha(path) == originals[name], f"original source changed: {name}")
        sources[name] = path
        deps = []
        for line in path.read_text().splitlines():
            if re.match(r"^\s*(?:public\s+)?import\s+", line):
                header = line.split("--", 1)[0].strip().split()
                for dep in header[header.index("import") + 1:]:
                    if dep != "Mathlib" and not dep.startswith("Mathlib."):
                        deps.append(dep)
                        visit(dep)
        imports[name] = list(dict.fromkeys(deps))

    for name in sorted(modules):
        visit(name)
    return sources, imports


def compile_modules(work, bins, env, imports, jobs):
    order = TopologicalSorter(imports)
    order.prepare()

    def compile_one(name):
        out = call([bins / "lean", "-R", work, "-o", name + ".olean", name + ".lean"], work, env)
        require("declaration uses 'sorry'" not in out, f"placeholder in {name}")
        call([bins / "leanchecker", name], work, env)
        return name

    futures = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                futures[pool.submit(compile_one, name)] = name
            done, _ = wait(futures, return_when=FIRST_COMPLETED)
            for future in done:
                name = future.result()
                del futures[future]
                order.done(name)
                print("built and checked", name, flush=True)


def endpoints(work, bins, env):
    path = work / "FrontierEndpoints.lean"
    shutil.copyfile(ENDPOINTS, path)
    call([bins / "lean", path.name], work, env)
    positive = path.read_text()
    require(positive.count("92 ≤ G.maxDegree") == 1, "ambiguous negative-control replacement")
    negative = work / "FrontierNegative.lean"
    negative.write_text(positive.replace("92 ≤ G.maxDegree", "91 ≤ G.maxDegree"))
    test = subprocess.run([bins / "lean", negative.name], cwd=work, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    require(test.returncode != 0 and "91 ≤ G.maxDegree" in test.stdout and
            "92 ≤ G.maxDegree" in test.stdout, f"unexpected negative-control result: {test.stdout}")
    return test.stdout.strip()


def axioms_and_export(work, bins, env, modules, targets):
    wrapper = work / "FrontierChecks.lean"
    wrapper.write_text("".join(f"import {m}\n" for m in modules) +
                       "".join(f"#print axioms {name}\n" for name in targets))
    output = call([bins / "lean", "-o", "FrontierChecks.olean", wrapper.name], work, env)
    ax = {}
    for name in targets:
        found = re.search(re.escape(f"'{name}'") +
                          r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
        require(found is not None, f"missing axiom report for {name}")
        values = [value.strip() for value in (found[1] or "").split(",") if value.strip()]
        require(set(values) <= set(AXIOMS), f"unapproved axioms for {name}: {values}")
        ax[name] = values
    export = work / "frontier-terms.jsonl"
    with export.open("wb") as out:
        subprocess.run([bins / "leanexport", "FrontierChecks", "--", *targets, *PRIMITIVES],
                       cwd=work, env=env, stdout=out, check=True)
    return ax, export


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")


def rebuild(work, bins, args):
    registry_hash, endpoints_hash = sha(REGISTRY), sha(ENDPOINTS)
    registry = json.loads(REGISTRY.read_text())
    modules = registry["modules"]
    targets = [registry["namespace"] + "." + name for group in modules.values() for name in group]
    require(len(targets) == len(set(targets)) and all(modules.values()), "invalid target registry")
    version = call([bins / "lean", "--version"], work)
    require(PIN["lean_commit"] in version, "wrong Lean release")
    env = build_environment(work, bins, args.mathlib.resolve())
    sources, imports = source_graph(args.project.resolve(), registry)
    hashes = {}
    for name, source in sources.items():
        dst = work / (name + ".lean")
        shutil.copyfile(source, dst)
        hashes[name] = sha(dst)
    compile_modules(work, bins, env, imports, args.jobs)
    negative = endpoints(work, bins, env)
    ax, export = axioms_and_export(work, bins, env, modules, targets)
    checks = kernels(work, export, bins)
    require(all(sha(source) == hashes[name] for name, source in sources.items()) and
            registry_hash == sha(REGISTRY) and endpoints_hash == sha(ENDPOINTS),
            "source, targets or endpoint changed during verification")
    result = dict(lean=version, legacy_report_sha256=sha(OLD_REPORT), pins_sha256=sha(HERE / "pins.json"),
                  target_registry_sha256=registry_hash, endpoints_sha256=endpoints_hash,
                  sources=dict(sorted(hashes.items())), imports=dict(sorted(imports.items())),
                  new_modules=list(modules), targets=targets, checked_axioms=ax,
                  per_module_leanchecker="all exit 0", endpoint_check="accepted",
                  negative_control=negative, independent_checks=checks,
                  export_bytes=export.stat().st_size, export_sha256=sha(export),
                  binaries=binary_hashes(bins))
    if args.record:
        dst = args.record.resolve()
        dst.mkdir(exist_ok=True, parents=True)
        with tempfile.TemporaryDirectory(dir=dst) as tmp:
            pending = Path(tmp)
            compressed = pending / "proof.jsonl.gz"
            with export.open("rb") as src, compressed.open("wb") as out:
                with gzip.GzipFile(filename="", fileobj=out, mode="wb", mtime=0, compresslevel=6) as gz:
                    shutil.copyfileobj(src, gz)
            result["gzip_sha256"] = sha(compressed)
            write_json(pending / "certification.json", result)
            compressed.replace(dst / compressed.name)
            (pending / "certification.json").replace(dst / "certification.json")
    print(json.dumps(checks, indent=2), "targets", len(targets), flush=True)


def replay(work, bins, args):
    source = args.bundle_dir.resolve()
    report = json.loads((source / "certification.json").read_text())
    bundle = source / "proof.jsonl.gz"
    require(sha(bundle) == report["gzip_sha256"], "compressed export hash mismatch")
    export = work / "frontier-terms.jsonl"
    with gzip.open(bundle, "rb") as src, export.open("wb") as dst:
        shutil.copyfileobj(src, dst)
    require(export.stat().st_size == report["export_bytes"] and sha(export) == report["export_sha256"],
            "uncompressed export mismatch")
    checks = kernels(work, export, bins)
    result = dict(gzip_sha256=report["gzip_sha256"], export_sha256=report["export_sha256"],
                  export_bytes=report["export_bytes"], targets=len(report["targets"]),
                  independent_checks=checks, binaries=binary_hashes(bins))
    if args.record:
        args.record.mkdir(exist_ok=True, parents=True)
        write_json(args.record / "bundle-replay.json", result)
    print(json.dumps(result, indent=2), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--project", type=Path, default=HERE.parents[1] / "Five-Colouring — Girth ≥ 4")
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--record", type=Path, help="retain proof/report or fresh replay receipt here")
    parser.add_argument("--jobs", type=int, default=3, help="maximum concurrent source builds")
    parser.add_argument("--bundle-only", action="store_true")
    parser.add_argument("--bundle-dir", type=Path, default=FRONTIER)
    args = parser.parse_args()
    if not args.bundle_only and not args.mathlib:
        parser.error("--mathlib is required for a source rebuild")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.record and args.record.resolve() == HERE:
        parser.error("choose a record directory separate from the original certificate")
    with tempfile.TemporaryDirectory(prefix="reed-checked-frontier-") as tmp:
        work = Path(tmp)
        bins = args.bin.expanduser().resolve()
        if args.bundle_only:
            replay(work, bins, args)
        else:
            rebuild(work, bins, args)


if __name__ == "__main__":
    main()
