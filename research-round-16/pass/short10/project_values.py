"""Compile the completion values separately from the game's row-usage anchors."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

from verify_base10 import Base10Build, dependencies, dependency_stamp, put


class ProjectBuild(Base10Build):
    def __init__(self, work, foundation, wide):
        super().__init__(work, foundation, wide)
        self.stamp = hashlib.sha256(
            (self.stamp + dependency_stamp([Path(__file__)])).encode("ascii")
        ).hexdigest()


def generate(wide, work):
    parts = []
    for path in sorted(wide.glob("WidePart*.lean")):
        name = path.stem.replace("WidePart", "ProjectedPart")
        rows = [line.replace("wideRow", "projectedRow") for line in path.read_text().splitlines()
                if re.match(r"^def wideRow\d+ ", line)]
        if len(rows) != 1:
            raise ValueError(f"expected one completion-row definition in {path}")
        put(work/f"{name}.lean", "import PassCertificate\nnamespace PassNim\n" + rows[0] + "\nend PassNim\n")
        parts.append(name)
    wide_source = (wide/"WideData.lean").read_text()
    value = re.search(r"^def wideValue .+?(?=^def widePlainAnchor )", wide_source, flags=re.M | re.S)
    if value is None or not parts:
        raise ValueError(f"incomplete source table in {wide}")
    source = "".join(f"import {name}\n" for name in parts) + "namespace PassNim\n"
    source += value[0].replace("wideValue", "projectedValue").replace("wideRow", "projectedRow")
    source += "def projectedData : Certificate := ⟨projectedValue, fun _ _ _ => 0⟩\nend PassNim\n"
    put(work/"ProjectedWide.lean", source)
    put(work/"ProjectionBridge.lean", """import ProjectedWide
import WideData

namespace PassNim
set_option maxHeartbeats 0
set_option maxRecDepth 500000

theorem projectedValue_eq : projectedData.value = wideData.value := rfl

#print axioms projectedValue_eq
end PassNim
""")
    return parts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("base", type=Path, help="build containing PassCertificate")
    parser.add_argument("wide", type=Path, help="directory containing the generated WideData sources")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--bridge", action="store_true", help="compare against the compiled unprojected data")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    work, base, wide = (p.resolve() for p in (args.work, args.base, args.wide))
    work.mkdir(parents=True, exist_ok=True)
    parts = generate(wide, work)
    build = ProjectBuild(work, base, wide)
    build.compile_all(parts, args.jobs)
    source_stamp = dependency_stamp([work/f"{name}.olean" for name in parts])
    print(build.compile("ProjectedWide", source_stamp), flush=True)
    if args.bridge:
        original = dependencies(wide, ("WideData",), ("WideData*", "WidePart*"))
        bridge_inputs = dependency_stamp([work/"ProjectedWide.olean", *original])
        print(build.compile("ProjectionBridge", bridge_inputs), flush=True)


if __name__ == "__main__":
    main()
