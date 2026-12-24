"""Replay the OS game DP and residual checker on the locally kernel-counted mask."""

import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "gale-round3-final.zip"
ARCHIVE_SHA = "df338c771e16b467bf29c35e248ef79860c17f21f0b31e57b3da4d9e7594aff7"
CHECKPOINT_SHA = "a6f3cf82ddc0467b6f1c58aceb785189248b7229b2f37061bbab19f3e6bd1f1d"
NUMERICAL = "lean/problem02-gale-lower-bound/round3/numerical/"


def local_codes_in_os_order():
    mask = gzip.decompress((HERE / "six-prefix-mask.bin.gz").read_bytes())
    assert len(mask) == 524_288
    assert hashlib.sha256(mask).hexdigest() == "e628bc666725bd84262d6670f162bd791291233e33940bc7e0243d98536f8f34"
    codes = []
    for byte_offset, byte in enumerate(mask):
        for bit in range(8):
            if byte & (1 << bit):
                local_id = byte_offset * 8 + bit
                # Components a,b,c,d run from high to low in the local C++
                # index, and from low to high in the OS audit_target.cpp.
                a, b, c, d = ((local_id >> shift) & 63 for shift in (18, 12, 6, 0))
                codes.append(a | (b << 6) | (c << 12) | (d << 18))
    codes.sort()
    assert len(codes) == len(set(codes)) == 417_517
    return codes


def main():
    assert hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() == ARCHIVE_SHA
    with TemporaryDirectory() as directory, ZipFile(ARCHIVE) as archive:
        work = Path(directory)
        for name in ("gale_sort_dp", "audit_target"):
            source = work / (name + ".cpp")
            source.write_bytes(archive.read(NUMERICAL + source.name))
            subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                            str(source), "-o", str(work / name)], check=True)
        local_codes = local_codes_in_os_order()
        os_target = archive.read(NUMERICAL + "target417517.u32le.bin")
        os_codes = {record[0] for record in struct.iter_unpack("<I", os_target)}
        assert len(os_codes) == 417_517 and len(os_target) == len(os_codes) * 4
        print(f"width-6 representatives: local={len(local_codes)}, OS={len(os_codes)}, "
              f"identical prefixes={len(os_codes.intersection(local_codes))}", flush=True)
        target_file = work / "local-representatives.u32le"
        target_file.write_bytes(struct.pack(f"<{len(local_codes)}I", *local_codes))
        checkpoint = work / "position-table.bin"
        subprocess.run([str(work / "gale_sort_dp"), "--max-heap", "1023",
                        "--checkpoint", str(checkpoint)], check=True)
        digest = hashlib.sha256()
        with checkpoint.open("rb") as stream:
            for block in iter(lambda: stream.read(1 << 20), b""):
                digest.update(block)
        assert digest.hexdigest() == CHECKPOINT_SHA
        print(f"position checkpoint: {checkpoint.stat().st_size} bytes, SHA-256 {digest.hexdigest()}", flush=True)
        result = subprocess.check_output([str(work / "audit_target"), str(checkpoint), str(target_file)], text=True)
        print(result.rstrip())
        stats = json.loads(result)
        assert stats["old_Q5_distinct"] == stats["old_total"] == 1_118_480
        assert stats["target_old_Q4_collisions"] == stats["target_pairwise_Q4_duplicate_classes"] == 0
        assert stats["candidate_total"] == 1_535_997


if __name__ == "__main__":
    main()
