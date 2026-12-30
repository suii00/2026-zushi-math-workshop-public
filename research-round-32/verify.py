"""第32巡の各報告の数表と Lean の公理を検査する。手順は Verify.md 参照。"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


BASE = Path(__file__).resolve().parent
PYTHON = [sys.executable, "-B"]
COMPILE = ["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic"]
# 左が報告名。右はこの順で実行する。Markdown のコマンドは実行しない。
# 接頭辞なしは check_*.py、: は下の特別なビルドなどを表す。
GROUPS = {
    "matching": {
        "Twelve": ":twelve",
        "Odd": "odd_pairs",
        "Prescribed": "prescribed prescribed_small",
        "GeneralProducts": "general_products",
        "General": ":general",
        "Kernel": "kernel kernel_small",
        "Adjacent": "adjacent adjacent_small",
        "Component": "component component_small",
        "CoverPair": "cover_pair pair_small",
        "CoverTree": ":tree odd :trees",
        "DGap": "d_gap",
        "LeafStability": "leaf_stability",
        "Leaves": "leaves",
        "Rematch": "rematch",
        "SpecialPairs": "special",
        "Stable": "stable",
        "Three": "three three_small",
        "Four": "four four_dual :triple",
        "Spider": "spider",
        "TwoHoles": "two_holes",
        "Union": ":union union_small",
        "Join": "join",
        "Lift": "lift",
    },
    "counter": {
        "Weak": ":weak",
        "Balance": "projection",
        "Collision": "collision",
        "Connected": "connected connected_choices",
        "Edge": "edge :small_edge",
        "Lattice": "lattice",
        "Mixed": ":mixed mixed",
        "Overlay": ":overlay overlay",
        "Period": "period",
        "Representatives": "representatives",
        "Sharp": "sharp",
        "Subdivide": ":subdivide subdivide_small",
    },
    "counts": {
        "Project": "project",
        "Boundary": "boundary",
        "Count": "count",
        "Dyadic": "dyadic",
        "DyadicCapacity": "dyadic_capacity",
        "DyadicCounts": "dyadic_counts",
        "DyadicSupport": "dyadic_support",
        "Equality": "equality",
        "Forest": "forest",
        "FullRing": "full_ring",
        "GcfHome": "gcf_home",
        "GssHome": "gss_home",
        "GssPeriod": "gss_period",
        "PairRepair": "pair_repair",
        "Progressions": "progressions",
        "SLPChecks": "slp",
        "Threshold": "threshold",
        "Transfers": "transfers",
    },
    "cuts": {"Parameter": "parameter", "Supplies": "supplies"},
    "verification": {"Frontiers": "frontiers", "Return": "return", "Two": ":two"},
}
LEAN = {
    "matching/General": ("GeneralCost", "odd twelve combine_credit end_play word ratio six"),
    "counts/Price": ("RunPrice", "cycle_bound total budget exit_bound"),
    "counts/Parity": ("DyadicRun", "chain settlement"),
}


def run(args, directory, data=None):
    return subprocess.run(args, cwd=directory, input=data, stdout=subprocess.PIPE,
                          text=True, check=True).stdout


def execute(folder, action):
    if not action.startswith(":"):
        return run([*PYTHON, folder / f"check_{action}.py"], folder)
    name = action[1:]
    if name == "trees":
        return run([*PYTHON, BASE / "verification/trees.py"], folder)
    with TemporaryDirectory() as tmp:
        exe = Path(tmp).resolve() / "check"
        source = folder / f"check_{name}.cpp"
        args, data = [], None
        if name == "tree":
            source = folder / "check_cover_tree.cpp"
            data = run([*PYTHON, folder / "cover_rules.py"], folder)
        if name == "twelve":
            text = (folder / "check_general.cpp").read_text(encoding="utf-8")
            if text.count("goal=6") != 1:
                raise ValueError("Unexpected goal")
            source = exe.with_suffix(".cpp")
            source.write_text(text.replace("goal=6", "goal=12"), encoding="utf-8")
        if name in {"mixed", "overlay"}:
            source = folder / "check_subdivide.cpp"
            args.append("--" + name)
        run([*COMPILE, source, "-o", exe], folder)
        return run([exe, *args], folder, data)


def inspect_lean(stem):
    directory = BASE.parent / "lean/edge-loss"
    version = run(["lake", "env", "lean", "--version"], directory)
    if "version 4.37.0-rc1" not in version:
        raise ValueError(version)
    file = BASE / (stem + ".lean")
    output = run(["lake", "env", "lean", file], directory)
    namespace, names = LEAN[stem]
    expected = {f"'{namespace}.{name}' depends on axioms: "
                "[propext, Classical.choice, Quot.sound]" for name in names.split()}
    if set(output.strip().splitlines()) != expected:
        raise ValueError(output)
    return len(expected)


def expected_lines(doc, name):
    if name == "SLPChecks":
        return doc.split("```text\n")[-1].split("\n```")[0].splitlines()
    if name == "Project":
        return [row.replace("|", " ") for row in re.findall(
            r"^\|([1-5](?:\|\d+){6})\|$", doc, re.M)]
    if name in {"LeafStability", "Rematch"}:
        return re.findall(r"^# (.+)$", doc.split("~~~sh")[-1], re.M)
    return [row for block in re.findall(r"^~~~text\n(.*?)^~~~$", doc, re.M | re.S)
            for row in block.splitlines() if row.strip()]


def check(task):
    group, title = task
    try:
        if group == "lean":
            return True, f"{title} {inspect_lean(title)} theorems"
        folder = BASE / group
        doc = (folder / (title + ".md")).read_text(encoding="utf-8")
        expected = expected_lines(doc, title)
        if not expected:
            raise ValueError("Missing table")
        rows = []
        for action in GROUPS[group][title].split():
            rows.extend(execute(folder, action).splitlines())
        # 一部の報告は、既に別の報告にある途中経過を省いている。
        actual = iter(rows)
        for line in expected:
            if not any(row.split() == line.split() for row in actual):
                raise ValueError(f"Missing {line!r} in {rows!r}")
        return True, f"{group}/{title} {len(expected)} lines"
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        return False, f"{group}/{title}: {exc}"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=1, choices=(1, 2, 3))
    parser.add_argument("groups", nargs="*", help="matching counter counts cuts verification lean")
    args = parser.parse_args()
    if not __debug__ or sys.version_info[:2] != (3, 12):
        parser.error("Python 3.12 with assertions required")
    groups = args.groups or [*GROUPS, "lean"]
    if any(g not in GROUPS and g != "lean" for g in groups):
        parser.error("unknown group")
    todo = [(g, title) for g in dict.fromkeys(groups)
            for title in (LEAN if g == "lean" else GROUPS[g])]
    failed = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for ok, result in pool.map(check, todo):
            print("OK" if ok else "FAIL", result, flush=True)
            failed += not ok
    print("checks", len(todo), "failures", failed)
    return int(bool(failed))


if __name__ == "__main__":
    sys.exit(main())
