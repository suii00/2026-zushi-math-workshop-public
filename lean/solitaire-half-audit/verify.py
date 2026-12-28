"""Audit the unmodified v1.0.0 checkout after building it as described in README.md."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


TOOLCHAIN = "f0762daa887268d43a6198ba4c4eed7f8e3ad59b"
MATHLIB = "3b556f815b813d7d43e156c4ffc2c07abb413ce0"
MANIFEST = "e486dedf2ed5a488a7a7b17bae4fb5ec5f4b2a7d8b90eb05b26d597e765c8d39"
FINAL_LOG = "df6c336ae8bc3d23a9508400cfd1678f47c281d114f8a133af292d48b338029e"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BRIDGE = "PegBridge.half_bound"
LOCAL = [BRIDGE, "PegBridge.fixed_floor"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_inputs():
    manifest = Path("SHA256SUMS")
    assert digest(manifest) == MANIFEST
    paths = set()
    for line in manifest.read_text().splitlines():
        expected, file = line.split("  ")
        path = Path(file)
        assert digest(path) == expected, path
        paths.add(path)
    sources = set(Path("LeanPractice").rglob("*.lean"))
    assert len(sources) == 136
    assert paths == sources | {Path(x) for x in (
        "lean-toolchain", "lakefile.toml", "LeanPractice.lean", "Final.lean")}
    for path in paths:
        if path.suffix == ".lean":
            # Preliminary screen. The kernel replay and axiom check are decisive.
            assert not re.search(
                r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|run_tac|run_cmd|"
                r"implemented_by|set_option|macro|elab|initialize)\b", path.read_text()), path
    for path in sources | {Path("LeanPractice.lean")}:
        assert (Path(".lake/build/lib/lean") / path.with_suffix(".olean")).is_file()
    assert digest(Path("verification/Final.txt")) == FINAL_LOG
    assert subprocess.check_output(["lean", "--githash"], text=True).strip() == TOOLCHAIN
    packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
    pins = {p["name"]: p["rev"] for p in packages}
    assert pins["mathlib"] == MATHLIB
    for name, rev in sorted(pins.items()):
        dep = Path(".lake/packages") / name
        cmd = ["git", "-C", dep, "rev-parse", "HEAD"]
        assert subprocess.check_output(cmd, text=True).strip() == rev
        print(name, rev)
    print("source hashes OK", len(paths), "proof modules", len(sources))


def check_output(output, targets):
    results = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output.decode(), re.M)
    assert len(results) == len(targets) and {n for n, _ in results} == set(targets)
    for name, axioms in results:
        assert set(axioms.split(", ")) == AXIOMS, (name, axioms)
        print(name, axioms)


def inspect_export(path, targets, negative=None):
    # Lean 4.38 exports one JSON record per line. Resolve the indexed Lean names.
    names = {0: ""}
    axioms = set()
    found = set()
    replace = None
    count = 0
    with path.open("rb") as src:
        for line_no, line in enumerate(src):
            if line_no == 0:
                assert json.loads(line)["meta"]["lean"]["githash"] == TOOLCHAIN
            elif line.startswith(b'{"in":'):
                record = json.loads(line)
                atom = record.get("str") or record["num"]
                prefix = names[atom["pre"]]
                suffix = atom["str"] if "str" in atom else str(atom["i"])
                names[record["in"]] = (prefix + "." if prefix else "") + suffix
            elif b'"axiom":' in line:
                decl = json.loads(line)["axiom"]
                assert not decl["isUnsafe"]
                axioms.add(names[decl["name"]])
            elif line.startswith(b'{"thm":'):
                decl = json.loads(line)["thm"]
                name = names[decl["name"]]
                count += 1
                if name in targets:
                    assert name not in found and "value" in decl
                    found.add(name)
                    if name == BRIDGE:
                        replace = line_no
            assert b'"isUnsafe":true' not in line
    assert axioms == AXIOMS, axioms
    assert found == set(targets), found
    print("export", len(found), "roots", count, "theorem records", sorted(axioms))
    if negative is not None:
        assert replace is not None
        # Type-correct syntax, but replace the proof term by the proposition itself.
        with path.open("rb") as src, negative.open("xb") as dst:
            for line_no, line in enumerate(src):
                if line_no == replace:
                    record = json.loads(line)
                    record["thm"]["value"] = record["thm"]["type"]
                    line = json.dumps(record, separators=(",", ":")).encode() + b"\n"
                dst.write(line)


def verify(tmp):
    check_inputs()
    targets = re.findall(r"^#print axioms (\S+)$", Path("Final.lean").read_text(), re.M)
    assert len(set(targets)) == len(targets) == 12
    lake = ["lake", "env"]
    strict = lake + ["lean", "-t0", "-DwarningAsError=true"]
    log = Path("verification/Final.txt").read_bytes()
    assert subprocess.check_output(lake + ["lean", "Final.lean"]) == log
    assert subprocess.check_output(strict + ["Final.lean"]) == log
    print("Final.lean replayed twice, log matches", FINAL_LOG)
    check_output(log, targets)

    bridge = tmp / "PegBridge.lean"
    shutil.copyfile(Path(__file__).resolve().with_name(bridge.name), bridge)
    out = subprocess.check_output(strict + ["-R", tmp, "-o", bridge.with_suffix(".olean"), bridge])
    check_output(out, LOCAL)
    lib = subprocess.check_output(lake + ["printenv", "LEAN_PATH"], text=True).strip()
    negative = tmp / "replaced.ndjson"
    for module, roots in [("LeanPractice", targets), ("PegBridge", LOCAL)]:
        export = tmp / (module + ".ndjson")
        cmd = lake if module == "LeanPractice" else lake + ["env", f"LEAN_PATH={tmp}{os.pathsep}{lib}"]
        with export.open("xb") as stream:
            subprocess.run(cmd + ["leanexport", module, "--", *roots], stdout=stream, check=True)
        inspect_export(export, roots, negative if module == "PegBridge" else None)
        for checker in ("leanchecker", "leanchecker-paranoid"):
            result = subprocess.check_output(lake + [checker, "--from-export", export], text=True)
            assert "accepts the solution" in result
            print(module, checker, result.strip())
    broken = subprocess.run(lake + ["leanchecker", "--from-export", negative],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert broken.returncode == 1 and BRIDGE in broken.stdout
    assert "declaration type mismatch" in broken.stdout
    print("negative control", BRIDGE, "rejected with declaration type mismatch")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Use python3.12 -B verify.py PATH_TO_BUILT_RELEASE (without -O)")
    os.chdir(sys.argv[1])
    with TemporaryDirectory() as tmpdir:
        verify(Path(tmpdir).resolve())
