#!/usr/bin/env python3
"""Create/update only a Draft mission proposal; never submit or make public."""
from __future__ import annotations

import argparse
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "papers" / "sum-permutation-classification" / "prove2me"
SPEC = json.loads((HERE / "mission_draft.json").read_text())
UPLOAD = json.loads((HERE / "upload_payloads.json").read_text())
STATE_FILE = HERE / "mission_proposal_state.json"
HELPER = ROOT / ".skill" / "prove2me" / "scripts" / "prove2me.py"
SCRATCH = ROOT / ".scratch" / "prove2me-mission-api"


class MissionDraft:
    def __init__(self, execute: bool):
        assert SPEC["status"] == "DRAFT_ONLY_HUMAN_MUST_AUDIT_AND_SUBMIT"
        assert UPLOAD["private"] is True
        self.execute = execute
        self.state = json.loads(STATE_FILE.read_text()) if STATE_FILE.exists() else {}
        SCRATCH.mkdir(parents=True, exist_ok=True)

    def save(self):
        tmp = STATE_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.state, indent=2, ensure_ascii=False) + "\n")
        tmp.replace(STATE_FILE)

    def api(self, method, path, body=None, query=None):
        tag = f"{time.time_ns()}"
        out = SCRATCH / f"response-{tag}.json"
        cmd = ["python3", str(HELPER), "api", method, path, "--out", str(out)]
        if body is not None:
            request = SCRATCH / f"request-{tag}.json"
            request.write_text(json.dumps(body, ensure_ascii=False))
            cmd += ["--data-file", str(request)]
        for k, v in (query or {}).items():
            cmd += ["--query", f"{k}={v}"]
        result = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True)
        if result.returncode:
            detail = out.read_text() if out.exists() else result.stdout + result.stderr
            raise RuntimeError(f"{method} {path} failed:\n{detail}")
        text = out.read_text()
        return json.loads(text) if text.strip() else {}

    def proposal_id(self):
        if self.state.get("proposal_id"):
            return self.state["proposal_id"]
        listing = self.api("GET", "/mission-proposals", query={"limit": 100, "offset": 0})
        proposals = listing.get("proposals", listing if isinstance(listing, list) else [])
        name = SPEC["proposal"]["name"]
        matches = [p for p in proposals if p.get("name") == name]
        if matches:
            assert len(matches) == 1
            p = matches[0]
            assert p.get("status") in {"Draft", "Changes requested"}, f"Existing proposal is not editable: {p}"
            self.state["proposal_id"] = p.get("id") or p.get("proposal_id")
            self.state["status"] = p.get("status")
            self.save()
            return self.state["proposal_id"]
        if not self.execute:
            print("DRY create mission proposal:", name)
            return "DRY_PROPOSAL_ID"
        self.state["status"] = "creating"
        self.save()
        p = self.api("POST", "/mission-proposals", body=SPEC["proposal"])
        pid = p.get("id") or p.get("proposal_id")
        assert pid, p
        self.state["proposal_id"] = pid
        self.state["status"] = p.get("status", "Draft")
        self.save()
        return pid

    def recover_items(self, pid):
        if pid == "DRY_PROPOSAL_ID":
            return
        p = self.api("GET", f"/mission-proposals/{pid}")
        by_theorem = {x.get("theorem_id"): x for x in p.get("items", []) if x.get("theorem_id")}
        for key, e in self.state.get("items", {}).items():
            tid = e.get("theorem_id")
            if tid in by_theorem:
                item = by_theorem[tid]
                e["item_id"] = item.get("id") or item.get("item_id")
                e["status"] = "created"
        self.state["status"] = p.get("status", self.state.get("status"))
        self.save()

    def add_reference(self, pid, name, theorem_id):
        items = self.state.setdefault("items", {})
        e = items.get(name, {"theorem_id": theorem_id, "status": "planned"})
        assert e["theorem_id"] == theorem_id
        items[name] = e
        if e.get("item_id"):
            return
        if not self.execute:
            print("DRY add reference:", name)
            return
        if e["status"] == "creating":
            self.recover_items(pid)
            if e.get("item_id"):
                return
            raise RuntimeError(f"Reference creation uncertain for {name}; inspect proposal before retrying")
        e["status"] = "creating"
        self.save()
        item = self.api("POST", f"/mission-proposals/{pid}/items", body={"kind": "reference", "theorem_id": theorem_id})
        e["item_id"] = item.get("id") or item.get("item_id")
        assert e["item_id"], item
        e["status"] = "created"
        self.save()
        print("ADDED REFERENCE", name, e["item_id"])

    def run(self):
        pid = self.proposal_id()
        upload_state = json.loads((HERE / "private_upload_state.json").read_text())
        if pid != "DRY_PROPOSAL_ID":
            self.recover_items(pid)
        for name in SPEC["definition_references"]:
            self.add_reference(pid, name, upload_state["definition:" + name]["definition_id"])
        for name in SPEC["theorem_references"]:
            self.add_reference(pid, name, upload_state["theorem:" + name]["theorem_id"])
        if not self.execute:
            print("DRY metadata and 11 milestones; no submission")
            return
        item_ids = [self.state["items"][name]["item_id"] for name in SPEC["definition_references"] + SPEC["theorem_references"]]
        goal_ids = [self.state["items"][name]["item_id"] for name in SPEC["goal_theorems"]]
        metadata = {
            "description": SPEC["proposal"]["description"],
            "field_ids": SPEC["proposal"]["field_ids"],
            "mission_type": "ResearchPaper",
            "visibility": "public",
            "goal_item_ids": goal_ids,
            "item_order": item_ids,
        }
        self.api("PATCH", f"/mission-proposals/{pid}", body=metadata)
        milestones = self.state.setdefault("milestones", {})
        for m in SPEC["milestones"]:
            name = m["theorem_name"]
            if milestones.get(name, {}).get("created"):
                continue
            body = {
                "item_id": self.state["items"][name]["item_id"],
                "milestone_title": m["milestone_title"],
                "milestone_description": m["milestone_description"],
            }
            result = self.api("POST", f"/mission-proposals/{pid}/milestones", body=body)
            milestones[name] = {"created": True, "response": result}
            self.save()
            print("ADDED MILESTONE", name)
        detail = self.api("GET", f"/mission-proposals/{pid}")
        milestone_list = self.api("GET", f"/mission-proposals/{pid}/milestones")
        assert detail.get("status") == "Draft", detail.get("status")
        assert len(detail.get("items", [])) == 33, len(detail.get("items", []))
        assert len(detail.get("goal_item_ids", [])) == 1
        entries = milestone_list.get("milestones", milestone_list if isinstance(milestone_list, list) else [])
        assert len(entries) == 11, len(entries)
        ready = {
            "proposal_id": pid,
            "status": detail["status"],
            "visibility": detail.get("visibility", "public"),
            "items": len(detail["items"]),
            "goals": detail["goal_item_ids"],
            "milestones": len(entries),
            "submitted_by_agent": False,
            "next_step": "Human audit in My missions, confirm every item, then decide whether to Submit Proposal",
        }
        (HERE / "mission_proposal_ready.json").write_text(json.dumps(ready, indent=2) + "\n")
        print("MISSION DRAFT READY", json.dumps(ready))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--execute", action="store_true")
    args = ap.parse_args()
    MissionDraft(args.execute).run()
    if not args.execute:
        print("Dry-run only: no API writes and no proposal submission")


if __name__ == "__main__":
    main()
