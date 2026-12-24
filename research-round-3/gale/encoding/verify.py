"""Compile the exact bit-mask inventory and its encoding with the archived Gale module."""
import hashlib
from pathlib import Path
import shutil
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_representatives import build

ARCHIVE_PATH = "lean/problem02-gale-lower-bound/GaleLowerBound.lean"


def check_encoding(work, compile_module):
    with ZipFile(HERE.parent / "gale-round3-final.zip") as bundle:
        source = bundle.read(ARCHIVE_PATH)
    (work / "GaleLowerBound.lean").write_bytes(source)
    print("Archived GaleLowerBound.lean SHA-256:", hashlib.sha256(source).hexdigest(), flush=True)
    for module in ("GaleLowerBound", "PrefixEncoding", "ActualWords"):
        if module != "GaleLowerBound":
            shutil.copyfile(HERE / (module + ".lean"), work / (module + ".lean"))
        print("lean -j1 -o", module + ".olean", module + ".lean", flush=True)
        compile_module(module, memory_limit_mb=None)


if __name__ == "__main__":
    build(after_inventory=check_encoding)
