"""Check access to Open Math OS or round-trip a verified workshop certificate."""

import argparse
from getpass import GetPassWarning, getpass
import hashlib
from http.client import HTTPException, HTTPSConnection
import json
import os
from pathlib import Path
import sys
from uuid import uuid4
import warnings

from orbits import verify


HOST = "os.openmathmodel.org"
CHECK_PATH = "/v1/orgs"
UPLOAD_PATH = "/v1/files_upload"
DOWNLOAD_PATH = "/v1/files_download"


def request_label(path):
    return f"POST https://{HOST}{path}"


def show_plan(plan):
    print(json.dumps(plan, ensure_ascii=False), file=sys.stderr, flush=True)


def platform_key(*, prompt):
    if prompt:
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("error", GetPassWarning)
                key = getpass("Open Math OS Platform key (hidden): ")
        except (EOFError, GetPassWarning):
            raise ValueError("run this command in a terminal that supports hidden input") from None
    else:
        key = os.environ.get("OPENMATHOS_PLATFORM_KEY", "")
        if not key:
            raise ValueError("use --prompt-key or configure OPENMATHOS_PLATFORM_KEY")
    if (not key.startswith("nuc_oc_") or key == "nuc_oc_"
            or not all("!" <= char <= "~" for char in key)):
        raise ValueError("expected a valid Open Math OS Platform API key (nuc_oc_…)")
    return key


def check_access(*, dry_run=False):
    plan = {"requests": [request_label(CHECK_PATH)], "project_writes": False}
    if dry_run:
        return plan
    show_plan(plan)
    key = platform_key(prompt=True)
    connection = HTTPSConnection(HOST, timeout=15)
    try:
        connection.request("POST", CHECK_PATH, body=b"{}", headers={
            "Authorization": f"Bearer {key}",
            "Content-Type": "application/json",
        })
        status = connection.getresponse().status
    finally:
        connection.close()
    if status != 200:
        raise ValueError(f"Open Math OS access check returned HTTP {status}")
    return {"ok": True, "http_status": status}


def exchange(team, project, certificate, *, prompt_key=False, dry_run=False):
    verify(json.loads(certificate))
    path = f"interop/workshop-orbits/{uuid4().hex}.json"
    digest = hashlib.sha256(certificate).hexdigest()
    plan = {
        "requests": [request_label(UPLOAD_PATH), request_label(DOWNLOAD_PATH)],
        "project_writes": True,
        "team": team,
        "project": project,
        "path": path,
        "bytes": len(certificate),
        "sha256": digest,
    }
    if dry_run:
        return plan
    if prompt_key:
        show_plan(plan)
        try:
            with open("/dev/tty", encoding="utf-8") as terminal:
                print("Type upload to confirm this write: ", end="", file=sys.stderr, flush=True)
                confirmed = terminal.readline().strip() == "upload"
        except OSError:
            raise ValueError("confirm the write from a terminal") from None
        if not confirmed:
            raise ValueError("write cancelled before contacting Open Math OS")
    key = platform_key(prompt=prompt_key)
    headers = {
        "Authorization": f"Bearer {key}",
        "X-Nucleus-Arg": json.dumps({"team": team, "project": project, "path": path}),
    }
    connection = HTTPSConnection(HOST, timeout=30)
    try:
        connection.request("POST", UPLOAD_PATH, body=certificate,
                           headers={**headers, "Content-Type": "application/octet-stream"})
        upload = connection.getresponse()
        if upload.status != 200:
            raise ValueError(f"upload returned HTTP {upload.status}")
        upload.read()
        connection.request("POST", DOWNLOAD_PATH, headers=headers)
        download = connection.getresponse()
        if download.status != 200:
            raise ValueError(f"download of {path} returned HTTP {download.status}")
        if download.read(len(certificate) + 1) != certificate:
            raise ValueError(f"download of {path} differs from the uploaded bytes")
    finally:
        connection.close()
    return {"ok": True, "path": path, "sha256": digest}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="prompt for the key and check access without writing to a project")
    parser.add_argument("--prompt-key", action="store_true",
                        help="confirm the write and ask for the key in the terminal")
    parser.add_argument("--dry-run", action="store_true",
                        help="show the planned requests without reading a key or using the network")
    parser.add_argument("team", nargs="?", help="Open Math OS team ID")
    parser.add_argument("project", nargs="?", help="Open Math OS project name")
    parser.add_argument("certificate", nargs="?", type=Path)
    args = parser.parse_args()
    positional = (args.team, args.project, args.certificate)
    if args.check:
        if any(value is not None for value in positional):
            parser.error("--check does not take a team, project or certificate")
    elif any(value is None for value in positional):
        parser.error("provide a team, project and certificate, or use --check")
    try:
        result = (check_access(dry_run=args.dry_run) if args.check else
                  exchange(args.team, args.project, args.certificate.read_bytes(),
                           prompt_key=args.prompt_key, dry_run=args.dry_run))
    except ValueError as error:
        print(str(error), file=sys.stderr)
        return 1
    except (HTTPException, OSError):
        print("Could not read the input file or complete the Open Math OS request.",
              file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        return 130
    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
