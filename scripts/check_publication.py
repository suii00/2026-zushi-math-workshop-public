"""Check inline Markdown file links in the Git tree and its ZIPs, without a network."""

import hashlib
import posixpath
import re
import subprocess
from pathlib import Path, PurePosixPath
from urllib.parse import unquote, urlsplit
from zipfile import ZipFile

PUBLIC = "/suii00/2026-zushi-math-workshop-public/"
PRIVATE = PUBLIC.removesuffix("-public/") + "/"
PASS_ZIP = "research-round-4/pass/pass-nim-137116-certificate.zip"


def paths(files):
    """Include directories, even when the ZIP contains only files."""
    return set(files) | {str(p) for name in files for p in PurePosixPath(name).parents}


def check_links(files, read, repo, prefix=""):
    local = paths(files)
    count = 0
    for name in sorted(files):
        if not name.endswith(".md"):
            continue
        for line_no, line in enumerate(read(name).decode().splitlines(), 1):
            for link in re.findall(r"\]\(([^\s()]+)\)", line):
                url = urlsplit(link)
                path = unquote(url.path)
                if (
                    url.scheme in {"file", "conversation"}
                    or (url.hostname == "github.com" and path.lower().startswith(PRIVATE))
                    or (url.hostname == "os.openmathmodel.org" and path.startswith("/app/"))
                ):
                    raise ValueError(f"{prefix}{name}:{line_no}: non-public link")
                if url.hostname == "github.com" and path.startswith(PUBLIC + "blob/"):
                    # Pinned references in the certificate should remain easy to find.
                    target = path.removeprefix(PUBLIC + "blob/").partition("/")[2]
                    available = repo
                elif not url.scheme and not url.netloc and path:
                    target = posixpath.normpath(posixpath.join(posixpath.dirname(name), path))
                    available = local
                else:
                    continue
                if target not in available:
                    raise ValueError(f"{prefix}{name}:{line_no}: missing {target}")
                count += 1
    return count


def check_certificate(archive):
    root = "pass-nim-137116/"
    manifest = root + "SOURCE-SHA256.txt"
    names = archive.namelist()
    if len(names) != len(set(names)):
        raise ValueError("Duplicate certificate entries")
    pending = set(names) - {manifest}
    for line in archive.read(manifest).decode().splitlines():
        digest, name = line.split("  ", 1)
        pending.remove(root + name)
        if hashlib.sha256(archive.read(root + name)).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch for {name}")
    if pending:
        raise ValueError(f"Missing checksums for {sorted(pending)}")


def main():
    files = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")[:-1]
    repo = paths(files)
    count = check_links(files, lambda name: Path(name).read_bytes(), repo)
    with ZipFile(PASS_ZIP) as archive:
        check_certificate(archive)
    for name in files:
        if name.endswith(".zip"):
            with ZipFile(name) as archive:
                count += check_links(archive.namelist(), archive.read, repo, name + "/")
    print(f"Checked {count} file links and the pass certificate manifest.")


if __name__ == "__main__":
    main()
