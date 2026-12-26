#!/usr/bin/env python3
"""Create the ResearchPaper mission-proposal draft specification."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "papers" / "sum-permutation-classification" / "prove2me"
payload = json.loads((HERE / "upload_payloads.json").read_text())
plan = json.loads((HERE / "upload_plan.json").read_text())
description = (HERE / "mission_description.md").read_text()

MILESTONES = [
    ("SumPerm.canonicalSet_imp_uniqueInDyadic", "Lemma 2.2 — Canonical sets satisfy the dyadic condition",
     "If $S\\subseteq\\mathbb Z_{>0}$ is canonical, then $|S\\cap(n,2n]|=1$ for every $n\\ge1$."),
    ("SumPerm.reflection_unique", "Lemma 3.1 — Reflection existence and uniqueness",
     "Let $n\\ge1$, let $P$ be a canonical prefix with maximum $a\\in(n,2n]$, and suppose $S\\cap[2,2n]=P$. Then there is exactly one permutation $\\pi$ of $[n]$ satisfying $i+\\pi(i)\\in S$ for every $i\\in[n]$."),
    ("SumPerm.reflection_structure", "Lemma 3.1 — Reflection on the upper and lower blocks",
     "Under the Reflection Lemma hypotheses, let $\\pi$ be a sum-permutation for $S$ on $[n]$ and $\\pi'$ a sum-permutation for $P$ on $[a-n-1]$. Then $\\pi(i)=a-i$ on $[a-n,n]$, and $\\pi$ agrees with $\\pi'$ on $[1,a-n-1]$; the lower interval is empty when $a=n+1$."),
    ("SumPerm.canonicalSet_reflection_recursion", "Theorem 3.2 — Explicit reflection recursion",
     "For a canonical set $S$, $n\\ge1$, and $a\\in S\\cap(n,2n]$, the unique sum-permutation satisfies $\\pi_n(i)=a-i$ on $[a-n,n]$ and agrees with the smaller sum-permutation $\\pi_{a-n-1}$ on $[1,a-n-1]$."),
    ("SumPerm.det_sumMatrix_eq_neg_one_pow", "Corollary 3.3 — Determinant fixed-point formula",
     "If $\\pi_n$ is the unique sum-permutation for $S$ on $[n]$ and $F(n)$ counts its fixed points, then $n-F(n)$ is even and $\\det A_n(S)=(-1)^{(n-F(n))/2}$ for the integer indicator matrix $A_n(S)=(\\mathbf1_{i+j\\in S})_{i,j=1}^n$."),
    ("SumPerm.two_matchings_of_extra", "Lemma 4.1 — Two-Matching Lemma",
     "Let $n\\ge2$, let $P$ be a canonical prefix with maximum $a\\in(n,2n]$, and let $E\\subseteq\\{2n-1,2n\\}\\setminus P$ be nonempty. Then $P\\cup E$ admits at least two distinct sum-permutations on $[n]$."),
    ("SumPerm.uniqueSumPerm_imp_canonicalSet", "Theorem 4.2 — Necessity of canonicity",
     "If $S\\subseteq\\mathbb Z_{>0}$ has exactly one sum-permutation on $[n]$ for every $n\\ge1$, then $S$ is canonical."),
    ("SumPerm.uniqueInDyadic_imp_canonicalSet", "Proposition 5.1 — Interval condition implies canonical",
     "If $S\\subseteq\\mathbb Z_{>0}$ satisfies $|S\\cap(n,2n]|=1$ for every $n\\ge1$, then $S$ is canonical."),
    ("SumPerm.canonicalPrefix_unique", "Proposition 6.1(a) — Unique canonical prefix",
     "Every integer $m\\ge2$ is the maximum of at most one canonical prefix; together with the embedded existence theorem, this gives the unique canonical prefix $P(m)$."),
    ("SumPerm.goodRestrictions_bijOn", "Proposition 6.1(b) — Restriction bijection",
     "For every $N\\ge1$, the restrictions $S\\cap[2,2N]$ of sets $S\\subseteq\\mathbb Z_{>0}$ with unique sum-permutability are in bijection with $(N,2N]$ via $m\\mapsto P(m)$."),
    ("SumPerm.goodRestrictions_ncard", "Proposition 6.1(b) — Exact restriction count",
     "For every $N\\ge1$, exactly $N$ distinct restrictions $S\\cap[2,2N]$ arise from sets $S\\subseteq\\mathbb Z_{>0}$ with unique sum-permutability."),
]

spec = {
    "status": "DRAFT_ONLY_HUMAN_MUST_AUDIT_AND_SUBMIT",
    "proposal": {
        "name": "A Complete Classification of Sum-Target Sets Admitting a Unique Permutation for Every $n$",
        "description": description,
        "mission_type": "ResearchPaper",
        "field_ids": ["55eec41b-ff24-45ad-96b6-49d7a6869286"],
        "env": payload["environment"],
        "visibility": "public"
    },
    "definition_references": [d["definition_name"] for d in payload["definitions"]],
    "theorem_references": [n["name"] for n in plan["nodes"]],
    "goal_theorems": ["SumPerm.classification_iff_ncard"],
    "milestones": [
        {"theorem_name": name, "milestone_title": title, "milestone_description": statement}
        for name, title, statement in MILESTONES
    ],
    "blind_readback_file": "papers/sum-permutation-classification/prove2me/BLIND_READBACK.md",
    "source_commit": payload["source_commit"],
}
assert len(spec["theorem_references"]) == 29
assert len(spec["definition_references"]) == 4
assert len(spec["milestones"]) == 11
(HERE / "mission_draft.json").write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n")
print("Mission draft: 1 goal, 33 references, 11 milestones; Draft only")
