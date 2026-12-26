#!/usr/bin/env python3
"""Idempotently upload Paper 1 to Prove2Me as PRIVATE content only.

The script never calls make-public and refuses any payload not marked private.
Every external action is recorded before and after the API call. An interrupted
call with no recorded id stops for manual reconciliation instead of duplicating.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "papers" / "sum-permutation-classification" / "prove2me"
PAYLOAD_FILE = HERE / "upload_payloads.json"
STATE_FILE = HERE / "private_upload_state.json"
API_HELPER = ROOT / ".skill" / "prove2me" / "scripts" / "prove2me.py"
SCRATCH = ROOT / ".scratch" / "prove2me-private-api"


def digest(x) -> str:
    return hashlib.sha256(json.dumps(x, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


class Uploader:
    def __init__(self, execute: bool, poll_seconds: int, timeout_seconds: int):
        self.payload = json.loads(PAYLOAD_FILE.read_text())
        assert self.payload["private"] is True
        assert self.payload["status"] == "READY_FOR_PRIVATE_UPLOAD_NOT_PUBLIC"
        self.execute = execute
        self.poll_seconds = poll_seconds
        self.timeout_seconds = timeout_seconds
        self.state = json.loads(STATE_FILE.read_text()) if STATE_FILE.exists() else {}
        self.plan = json.loads((HERE / "upload_plan.json").read_text())
        SCRATCH.mkdir(parents=True, exist_ok=True)

    def save(self):
        tmp = STATE_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.state, indent=2, ensure_ascii=False) + "\n")
        tmp.replace(STATE_FILE)

    def entry(self, key: str, payload):
        h = digest(payload)
        e = self.state.get(key)
        if e is None:
            e = {"payload_sha256": h, "status": "planned"}
            self.state[key] = e
            self.save()
        assert e["payload_sha256"] == h, f"Payload changed after upload began: {key}"
        return e

    def api(self, method: str, path: str, *, body=None, query=None, form=None, file=None, form_file=None):
        tag = hashlib.sha256(f"{time.time_ns()}:{method}:{path}".encode()).hexdigest()[:16]
        out = SCRATCH / f"response-{tag}.json"
        cmd = ["python3", str(API_HELPER), "api", method, path, "--out", str(out)]
        if body is not None:
            request = SCRATCH / f"request-{tag}.json"
            request.write_text(json.dumps(body, ensure_ascii=False))
            cmd += ["--data-file", str(request)]
        for k, v in (query or {}).items():
            cmd += ["--query", f"{k}={v}"]
        for k, v in (form or {}).items():
            cmd += ["--form", f"{k}={v}"]
        for k, v in (form_file or {}).items():
            cmd += ["--form-file", f"{k}={v}"]
        if file:
            cmd += ["--file", file]
        result = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True)
        if result.returncode:
            detail = (out.read_text() if out.exists() else result.stdout + result.stderr)
            raise RuntimeError(f"API call failed ({result.returncode}): {method} {path}\n{detail}")
        text = out.read_text()
        return json.loads(text) if text.strip() else {}

    def poll_job(self, e):
        deadline = time.monotonic() + self.timeout_seconds
        while True:
            job = self.api("GET", f"/publish-jobs/{e['job_id']}")
            status = job.get("status")
            e["status"] = status
            e["last_job_status"] = status
            if status == "PUBLISHED":
                for field in ("definition_id", "theorem_id"):
                    if job.get(field):
                        e[field] = job[field]
                e["visibility"] = job.get("visibility")
                assert e["visibility"] == "private", (e["visibility"], e["job_id"])
                self.save()
                return job
            if status in {"FAILED", "ERROR"}:
                e["error_message"] = job.get("error_message")
                self.save()
                raise RuntimeError(f"Publish job {e['job_id']} ended {status}: {e['error_message']}")
            self.save()
            if time.monotonic() > deadline:
                raise TimeoutError(f"Publish job still {status}: {e['job_id']}")
            time.sleep(self.poll_seconds)

    def submit_with_job(self, key, payload, endpoint, id_field):
        e = self.entry(key, payload)

        def normalize_id():
            # Prove2Me 0.14.10 returns theorem_id on definition publish jobs;
            # GET /definitions/:id exposes that same UUID as definition_id.
            if id_field == "definition_id" and not e.get(id_field) and e.get("theorem_id"):
                e[id_field] = e["theorem_id"]
                self.save()

        normalize_id()
        if e["status"] == "PUBLISHED":
            assert e.get(id_field)
            return e
        if e["status"] == "submitting" and not e.get("job_id"):
            raise RuntimeError(f"Uncertain interrupted submission for {key}; inspect publish-jobs before retrying")
        if e.get("job_id"):
            self.poll_job(e)
            normalize_id()
            return e
        if not self.execute:
            print("DRY", endpoint, key)
            return e
        e["status"] = "submitting"
        self.save()
        response = self.api("POST", endpoint, body=payload)
        job_id = response.get("job_id")
        if not job_id and response.get("jobs"):
            assert len(response["jobs"]) == 1
            job_id = response["jobs"][0].get("job_id")
        assert job_id, response
        e["job_id"] = job_id
        e["status"] = "job_pending"
        self.save()  # record the id before the first poll
        self.poll_job(e)
        normalize_id()
        assert e.get(id_field)
        print("PUBLISHED PRIVATE", key, e[id_field])
        return e

    def definitions(self):
        for d in self.payload["definitions"]:
            assert d["private"] is True
            self.submit_with_job("definition:" + d["definition_name"], d, "/submit-definition", "definition_id")

    def theorems(self):
        for p in self.payload["problems"]:
            assert p["private"] is True
            self.submit_with_job("theorem:" + p["theorem_name"], p, "/submit-problem", "theorem_id")

    def theorem_status(self, name):
        e = self.state.get("theorem:" + name)
        assert e and e.get("theorem_id"), f"Theorem not uploaded: {name}"
        obj = self.api("GET", f"/theorems/{e['theorem_id']}")
        status = obj.get("status")
        assert obj.get("visibility") == "private", (name, obj.get("visibility"))
        return status

    def poll_submission(self, e):
        deadline = time.monotonic() + self.timeout_seconds
        while True:
            obj = self.api("GET", "/verify", query={"submission_id": e["submission_id"]})
            status = obj.get("status")
            e["status"] = status
            if status == "ACCEPTED":
                self.save()
                return obj
            # SKETCH_ACCEPTED can be a transient state even in leaves-first
            # order while the server recomputes children and definition imports.
            # Keep polling the same submission; never resubmit it.
            if status == "SKETCH_ACCEPTED":
                self.save()
                if time.monotonic() > deadline:
                    raise TimeoutError(f"Submission remained SKETCH_ACCEPTED: {e['submission_id']}")
                time.sleep(self.poll_seconds)
                continue
            if status in {"CE", "WA", "SORRY", "FAILED", "ERROR"}:
                e["error_message"] = obj.get("error_message")
                self.save()
                raise RuntimeError(f"Submission {e['submission_id']} ended {status}: {e['error_message']}")
            self.save()
            if time.monotonic() > deadline:
                raise TimeoutError(f"Submission still {status}: {e['submission_id']}")
            time.sleep(self.poll_seconds)

    def solutions(self):
        for s in self.payload["solutions"]:
            name = s["theorem_name"]
            key = "solution:" + name
            solution_path = ROOT / s["file"]
            explanation_path = ROOT / s["explanation_file"]
            record = {
                "theorem_name": name,
                "solution_sha256": hashlib.sha256(solution_path.read_bytes()).hexdigest(),
                "explanation_sha256": hashlib.sha256(explanation_path.read_bytes()).hexdigest(),
            }
            e = self.entry(key, record)
            if e["status"] == "ACCEPTED":
                continue
            if e["status"] == "submitting" and not e.get("submission_id"):
                raise RuntimeError(f"Uncertain interrupted proof for {name}; inspect submissions before retrying")
            if not self.execute and not e.get("submission_id"):
                print("DRY /verify", name)
                continue
            target = self.state["theorem:" + name]
            assert target.get("theorem_id")
            for dep in s["node_dependencies"]:
                status = self.theorem_status(dep)
                assert status == "Proved", f"Dependency {dep} is {status}, not Proved"
            if not e.get("submission_id"):
                e["status"] = "submitting"
                self.save()
                response = self.api(
                    "POST", "/verify",
                    form={"theorem_id": target["theorem_id"]},
                    file=f"file={solution_path}",
                    form_file={"explanation": explanation_path},
                )
                submission_id = response.get("submission_id") or response.get("id")
                assert submission_id, response
                e["submission_id"] = submission_id
                e["status"] = "submission_pending"
                self.save()
            self.poll_submission(e)
            assert self.theorem_status(name) == "Proved", name
            print("PROVED PRIVATE", name, e["submission_id"])

    def check(self):
        report = {"definitions": {}, "theorems": {}, "public_release_performed": False}
        for d in self.payload["definitions"]:
            name = d["definition_name"]
            e = self.state.get("definition:" + name)
            assert e and e.get("definition_id"), name
            obj = self.api("GET", f"/definitions/{e['definition_id']}")
            assert obj.get("visibility") == "private", (name, obj.get("visibility"))
            report["definitions"][name] = {"id": e["definition_id"], "visibility": "private"}
        for p in self.payload["problems"]:
            name = p["theorem_name"]
            status = self.theorem_status(name)
            assert status == "Proved", (name, status)
            report["theorems"][name] = {"status": status, "visibility": "private"}
        report["counts"] = {"definitions": len(report["definitions"]), "proved_theorems": len(report["theorems"])}
        (HERE / "private_verification_report.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report["counts"], indent=2), "ALL PRIVATE NODES VERIFIED; NO PUBLIC RELEASE")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("phase", choices=["definitions", "theorems", "solutions", "all", "check"])
    ap.add_argument("--execute", action="store_true", help="Perform private API writes; without this, dry-run only")
    ap.add_argument("--poll-seconds", type=int, default=3)
    ap.add_argument("--timeout-seconds", type=int, default=900)
    args = ap.parse_args()
    u = Uploader(args.execute, args.poll_seconds, args.timeout_seconds)
    if args.phase in {"definitions", "all"}:
        u.definitions()
    if args.phase in {"theorems", "all"}:
        u.theorems()
    if args.phase in {"solutions", "all"}:
        u.solutions()
    if args.phase == "check":
        u.check()
    if not args.execute:
        print("Dry-run only: no API writes. All payloads remain private-ready.")


if __name__ == "__main__":
    main()
