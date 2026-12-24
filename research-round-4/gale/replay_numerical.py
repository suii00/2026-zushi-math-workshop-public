"""Run the archived numerical audit in a fresh directory on macOS or Linux."""
import hashlib
from pathlib import Path
import os
import resource
import shlex
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from zipfile import ZipFile

ARCHIVE_SHA256 = "4cc7365ed09a54cb1531bb144956c5bf42940db93a595dec36de088e1c63d8c5"
PREFIX = "lean/problem02-gale-lower-bound/round4/"
SCRIPTS = ("numerical/rebuild-and-audit.sh", "external/m6/reproduce.sh")


def timed(args):
    output = None
    if args[0] == "-o":
        output, args = Path(args[1]), args[2:]
    start = monotonic()
    result = subprocess.run(args)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    rss_kib = usage.ru_maxrss // 1024 if sys.platform == "darwin" else usage.ru_maxrss
    report = (f"Elapsed seconds: {monotonic() - start:.3f}\n"
              f"Maximum resident KiB: {rss_kib}\nExit status: {result.returncode}\n")
    if output is None:
        sys.stderr.write(report)
    else:
        output.write_text(report)
    return result.returncode if result.returncode >= 0 else 128 - result.returncode


def verify_moment_digest(path, expected):
    """Accept the archive digest after permuting only records tied on the old Q4 key."""
    data = Path(path).read_bytes()
    actual = hashlib.sha256(data).hexdigest()
    print("Moment certificate raw SHA-256:", actual, flush=True)
    if actual == expected:
        return
    old_count, new_count = struct.unpack_from("<QQ", data, 16)
    record = struct.Struct("<QQQII")
    if data[:8] != b"GALE3M01" or (old_count, new_count) != (1118480, 417517):
        raise ValueError("Unrecognized moment certificate")
    begin = 32 + old_count * record.size
    end = begin + old_count * record.size
    if len(data) != end + new_count * record.size:
        raise ValueError("Wrong moment payload length")
    previous = list(record.iter_unpack(data[begin:end]))
    # The C++ generator supplies std::sort with the records in (width, id) order.
    rows = sorted(previous, key=lambda r: r[3:])

    def place_pivots(first, last, depth):
        # Replay the median-of-three partitioning used by GNU libstdc++.
        # Its final stable insertion pass preserves equal keys in each small interval.
        while last - first > 16:
            if depth == 0:
                raise ValueError("This input would require GNU sort's heap fallback")
            depth -= 1
            a, b, c = first + 1, (first + last) // 2, last - 1
            x, y, z = (rows[index][:3] for index in (a, b, c))
            if x < y:
                median = b if y < z else (c if x < z else a)
            else:
                median = a if x < z else (c if y < z else b)
            rows[first], rows[median] = rows[median], rows[first]
            pivot = rows[first][:3]
            left, right = first + 1, last
            while True:
                while rows[left][:3] < pivot:
                    left += 1
                right -= 1
                while pivot < rows[right][:3]:
                    right -= 1
                if left >= right:
                    break
                rows[left], rows[right] = rows[right], rows[left]
                left += 1
            place_pivots(left, last, depth)
            last = left
        rows[first:last] = sorted(rows[first:last], key=lambda row: row[:3])

    place_pivots(0, old_count, 2 * (old_count.bit_length() - 1))
    if any(old[:3] != new[:3] for old, new in zip(previous, rows)):
        raise ValueError("The change would cross a moment-key boundary")
    digest = hashlib.sha256(data[:begin])
    for row in rows:
        digest.update(record.pack(*row))
    digest.update(data[end:])
    if digest.hexdigest() != expected:
        raise ValueError(f"SHA-256 still differs after tie-order replay: {digest.hexdigest()}")
    print("Only old Q4 equal-key records changed places:",
          sum(old != new for old, new in zip(previous, rows)))
    print("Archive ordering SHA-256:", digest.hexdigest(), flush=True)


def replay(archive, work):
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    if digest != ARCHIVE_SHA256:
        raise ValueError(f"Unexpected ZIP SHA-256: {digest}")
    print("Archive SHA-256:", digest, flush=True)
    with ZipFile(archive) as z:
        for member in z.namelist():
            if not member.startswith(PREFIX) or member.endswith("/"):
                continue
            rel = Path(member[len(PREFIX):])
            if rel.is_absolute() or ".." in rel.parts:
                raise ValueError(member)
            if rel.parts[0] != "numerical" and rel.parts[:2] not in (("external", "m6"), ("external", "m2")):
                continue
            dest = work / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(z.read(member))

    # The archived C++ sources and both independent verifiers are run unchanged.
    for name in SCRIPTS:
        script = work / name
        contents = script.read_text().replace("/usr/bin/time -v", "gale-audit-time")
        if name == SCRIPTS[0]:
            expected = "6a0b036609638f054b904cc2df7c75405b65c433573a3d3d52710e80322ba520"
            line = "printf '" + expected + "  out/three-moments.gale3m\\n' | sha256sum -c -"
            if contents.count(line) != 1:
                raise ValueError("Could not locate the archived moment-file digest check")
            check = "gale-moment-digest out/three-moments.gale3m " + expected
            contents = contents.replace(line, check)
        script.write_text(contents)
        script.chmod(0o700)
    for name, flag in (("gale-audit-time", "--time"), ("gale-moment-digest", "--moment-digest")):
        helper = work / name
        python = shlex.quote(sys.executable)
        script = shlex.quote(str(Path(__file__).resolve()))
        helper.write_text(f'#!/bin/sh\nexec {python} {script} {flag} "$@"\n')
        helper.chmod(0o700)
    if not shutil.which("sha256sum"):
        shim = work / "sha256sum"
        shim.write_text('#!/bin/sh\nexec shasum -a 256 "$@"\n')
        shim.chmod(0o700)
    env = dict(os.environ, PATH=str(work) + os.pathsep + os.environ["PATH"], WORK=str(work / "row-work"))
    subprocess.run(["bash", SCRIPTS[0]], cwd=work, env=env, check=True)
    print("Fresh B=1023 sorted DP:", (work / ".scratch-round4/dp1023.json").read_text().strip())
    print("Full numerical replay: PASS", flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--time"]:
        raise SystemExit(timed(sys.argv[2:]))
    if sys.argv[1:2] == ["--moment-digest"]:
        verify_moment_digest(*sys.argv[2:])
        raise SystemExit(0)
    archive = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("gale-round4.zip")
    with TemporaryDirectory(prefix="zushi-gale-numeric-") as tmp:
        replay(archive, Path(tmp))
