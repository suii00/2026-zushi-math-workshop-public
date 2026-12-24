"""Link the checked table, witness shards and counting lemma, then audit the final theorem."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "research-round-4/pass"))
from make_certificate import certify_range


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("base", type=Path, help="round-4 and round-8 binaries")
    parser.add_argument("wide", type=Path, help="WideBox build")
    parser.add_argument("shards", type=Path, help="directory from verify_cube.py")
    args = parser.parse_args()
    work, base, wide, shards = [item.resolve() for item in (args.work, args.base, args.wide, args.shards)]
    work.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((shards / "cube-shards.json").read_text())
    rows = 0
    for shard in manifest:
        if shard["start"] != rows or shard["stop"] <= rows:
            parser.error("witness shard gap or overlap")
        rows = shard["stop"]
    if rows != 14270:
        parser.error(f"expected 14270 rows, got {rows}")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(work), str(base), str(wide), str(shards), env.get("LEAN_PATH", "")])
    for module in ("CubeSemantics", "CubeBound", "CubeRecords", "State149423"):
        if module == "CubeRecords":
            imports = "\n".join("import " + s["module"] for s in manifest)
            proof = certify_range([s["theorem"] for s in manifest])
            (work / "CubeRecords.lean").write_text(f"""{imports}
namespace PassNim.Large
open PassNim
theorem cubeRecords : Checked (cubeCheck wideData cubeOwner cubeGroup cubeCode cubeValue 1963 14270) 0 14270 :=
  {proof}
end PassNim.Large
""")
        else:
            shutil.copyfile(HERE / (module + ".lean"), work / (module + ".lean"))
        result = subprocess.run(["lean", "-j1", "-o", module + ".olean", module + ".lean"],
                                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(module, result.stdout, flush=True)
        if result.returncode or "sorry" in result.stdout:
            raise SystemExit(f"{module} failed")
        if module == "State149423" and "[propext, Classical.choice, Quot.sound]" not in result.stdout:
            raise SystemExit("unexpected final axioms")


if __name__ == "__main__":
    main()
