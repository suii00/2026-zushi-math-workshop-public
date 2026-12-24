"""Check Git identities and common disclosure risks in staged changes.

Run from the repository root. This supplements a review of the actual diff,
binary metadata, third-party rights and the proposed commit message.
"""

import io
import re
import subprocess
import sys
from zipfile import ZipFile

from check_publication import PRIVATE


def git(*args):
    return subprocess.check_output(["git", *args])


RULES = {
    "local path": rb"(?:/(?:Users|home)/[^\s/]+/|/var/folders/[a-z0-9_]{2}/|[A-Z]:[\\/]Users[\\/])",
    "private reference": (
        rb"(?:github\.com[/:]" + re.escape(PRIVATE.strip("/").encode())
        + rb"(?=[/.\s?#):!]|$)|os\.openmathmodel\.org/app/|conversation:/{2}|file:/{3})"
    ),
    "possible credential": (
        rb"-----BEGIN (?:[A-Z0-9]+ )?PRIVATE KEY-----|github_pat_\w{20,}|"
        rb"gh[pors]_[A-Za-z0-9]{30,}|sk-[\w-]{20,}|AKIA[A-Z0-9]{16}\b"
    ),
    "machine email": rb"@[\w.-]+\.local\b",
}


def inspect(name, data):
    if re.search(r"(?:^|[/!])(?:\.env(?:\..+)?|id_rsa|id_ed25519|certificate\.json)$", name, re.I):
        yield f"{name}: check for private configuration"
    for label, pattern in RULES.items():
        if re.search(pattern, name.encode(), re.I) or re.search(pattern, data, re.I):
            yield f"{name}: {label}"
    if name.lower().endswith(".zip"):
        with ZipFile(io.BytesIO(data)) as archive:
            for member in archive.infolist():
                if not member.is_dir():
                    yield from inspect(f"{name}!{member.filename}", archive.read(member))


def main():
    subprocess.run(["git", "diff", "--cached", "--check"], check=True)
    issues = []
    for role in ("GIT_AUTHOR_IDENT", "GIT_COMMITTER_IDENT"):
        if not re.search(rb"<[^<>\s@]+@users\.noreply\.github\.com>", git("var", role)):
            issues.append(f"{role}: use your GitHub noreply address")
    paths = git("diff", "--cached", "--name-only", "-z", "--diff-filter=ACMRT")
    for name in paths.decode().split("\0"):
        if name:
            issues.extend(inspect(name, git("cat-file", "blob", ":" + name)))
    if issues:
        sys.exit("\n".join(issues))
    print("Staged paths and contents checked. Review the diff and binary metadata manually.")


if __name__ == "__main__":
    main()
