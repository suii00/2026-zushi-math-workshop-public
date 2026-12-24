"""Run in a mathlib Lean environment. Rebuild both modules in a fresh directory."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

with tempfile.TemporaryDirectory() as temporary:
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([temporary, env.get("LEAN_PATH", "")])
    for module in ("DyadicGossip14", "OrderedGraph14"):
        result = subprocess.run(
            ["lean", "-o", Path(temporary)/f"{module}.olean", f"{module}.lean"],
            cwd=HERE, env=env, text=True, stdout=subprocess.PIPE)
        if result.returncode:
            print(result.stdout)
            result.check_returncode()
        for line in result.stdout.splitlines():
            if "depends on axioms" not in line or "sorryAx" in line:
                raise ValueError(line)
            print(line)
