"""Independently rebuild and check the continuation declarations in the registry."""
import argparse
import gzip
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from verify import HERE, PIN, SRC, call, kernels, require, sha
from verify_frontier import (
    axioms_and_export, binary_hashes, build_environment, compile_modules, write_json,
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--registry", type=Path, default=HERE / "next_audit_targets.json")
    parser.add_argument("--record", type=Path)
    parser.add_argument("--endpoint", type=Path, help="check the degree-86 endpoint and its degree-85 negative control")
    parser.add_argument("--bundle", type=Path, help="save the checked, compressed proof export")
    parser.add_argument("--bin", type=Path, default=Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin")
    previous = HERE.parents[1] / "Five-Colouring — Girth ≥ 4"
    parser.add_argument("--mathlib", type=Path, default=previous / ".local/lean-4.37/mathlib")
    parser.add_argument("--original", type=Path, default=previous / "manuscript/repro/src")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    registry = json.loads(args.registry.read_text())
    registry_sha = sha(args.registry)
    targets = [target for group in registry.values() for target in group]
    require(targets and len(targets) == len(set(targets)), "empty or duplicate targets")
    base = HERE / "frontier/certification.json"
    certified = json.loads(base.read_text())["sources"]
    sources, deps = {}, {}
    hashes = {}

    def visit(module):
        if module in sources:
            return
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module), f"unsupported module name {module}")
        path = SRC / "continuation" / (module + ".lean")
        if path.exists():
            require(module not in certified, f"continuation shadows old module {module}")
        else:
            path = SRC / (module + ".lean")
            if not path.exists():
                path = args.original / (module + ".lean")
            require(module in certified and certified[module] == sha(path), f"unverified dependency {module}")
        sources[module] = path
        hashes[module] = sha(path)
        depends = []
        for line in path.read_text().splitlines():
            header = line.partition("--")[0].strip()
            if match := re.fullmatch(r"(?:public\s+)?import\s+(.+)", header):
                for dep in match[1].split():
                    if dep != "Mathlib" and not dep.startswith("Mathlib."):
                        depends.append(dep)
                        visit(dep)
        deps[module] = list(dict.fromkeys(depends))

    for module in registry:
        visit(module)
    bins = args.bin.expanduser().resolve()
    with tempfile.TemporaryDirectory(prefix="reed-continuation-audit-") as tmp:
        work = Path(tmp)
        env = build_environment(work, bins, args.mathlib.resolve())
        version = call([bins / "lean", "--version"], work)
        require(PIN["lean_commit"] in version, "unexpected Lean version")
        for module, path in sources.items():
            dst = work / (module + ".lean")
            shutil.copyfile(path, dst)
            require(sha(dst) == hashes[module], f"source changed at copy: {module}")
        compile_modules(work, bins, env, deps, args.jobs)
        endpoint = {}
        if args.endpoint:
            positive = args.endpoint.read_text()
            dst = work / "Applications.lean"
            dst.write_text(positive)
            call([bins / "lean", dst.name], work, env)
            require(positive.count("86 ≤ G.maxDegree") == 1, "ambiguous negative control")
            dst.write_text(positive.replace("86 ≤ G.maxDegree", "85 ≤ G.maxDegree"))
            test = subprocess.run([bins / "lean", dst.name], cwd=work, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(test.returncode != 0 and "85 ≤ G.maxDegree" in test.stdout
                    and "86 ≤ G.maxDegree" in test.stdout, "unexpected control outcome: " + test.stdout)
            endpoint = dict(source_sha256=sha(args.endpoint), positive="accepted",
                            negative_control=test.stdout.strip())
        axioms, export = axioms_and_export(work, bins, env, list(registry), targets)
        checks = kernels(work, export, bins)
        require(all(sha(p) == hashes[m] for m, p in sources.items()) and sha(args.registry) == registry_sha,
                "sources or registry changed during audit")
        report = dict(lean=version, source_hashes=hashes, prior_certificate_sha256=sha(base),
                      pins_sha256=sha(HERE / "pins.json"), registry_sha256=registry_sha,
                      targets=targets, axioms=axioms, export_sha256=sha(export),
                      export_bytes=export.stat().st_size, independent_checks=checks,
                      binaries=binary_hashes(bins))
        if endpoint:
            report["endpoint"] = endpoint
        if args.bundle:
            with export.open("rb") as src, args.bundle.open("wb") as dst:
                with gzip.GzipFile(filename="", fileobj=dst, mode="wb", mtime=0, compresslevel=6) as out:
                    shutil.copyfileobj(src, out)
            report["gzip_sha256"] = sha(args.bundle)
        if args.record:
            write_json(args.record, report)
        print(json.dumps(checks, indent=2))


if __name__ == "__main__":
    main()
