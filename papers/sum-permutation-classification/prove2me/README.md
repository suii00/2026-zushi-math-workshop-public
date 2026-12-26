# Paper 1 — Prove2Me publication staging

## Current status

- Source branch: [`paper-1-prove2me`](https://github.com/suii00/2026-zushi-math-workshop-public/tree/paper-1-prove2me)
- Commit-pinned source: [`e956b020e090819cddb38ff007dfc980ec3965fd`](https://github.com/suii00/2026-zushi-math-workshop-public/tree/e956b020e090819cddb38ff007dfc980ec3965fd)
- Generated interface: **4 definition bundles, 29 theorem statements, 29 solutions** (24 helper declarations are inlined, and 4 required theorems are proved inside definition bundles).
- Local target verification: **Lean 4.33.1 / Mathlib `0df444a`**, all 62 generated files checked, all 29 elaborated types identical to the originals.
- Prove2Me server verification: **4 private definitions and all 29 private theorems `Proved`**.
- Mission proposal: **`edf7388f-6d29-4c2c-bc6a-f87295205abf`**, status **`Draft`**, with 1 goal, 33 reference items, and 11 milestones.
- **No public release has been performed.** The agent has not submitted the mission proposal and has not called `make-public`.

## Human review required before publication

Open Prove2Me → **My missions**, select the proposal above, and compare the source statement with [BLIND_READBACK.md](BLIND_READBACK.md). Confirm every item in the web interface. Only after that review, decide whether to click **Submit Proposal**. Submission publishes the referenced declarations and sends the public mission to moderation; publication is permanent.

The independent read-back covers the headline theorem and eleven principal milestone statements. Reference items do not take per-item read-back fields on the platform, so the read-back is supplied here as audit evidence.

## Reproduce local generation and verification

Run from the project root in the configured Open Math OS Lean environment:

```bash
bash papers/sum-permutation-classification/prove2me/extract_facts.sh
python3 papers/sum-permutation-classification/prove2me/generate_upload.py
bash papers/sum-permutation-classification/prove2me/verify_generated_v4_33_1.sh
python3 papers/sum-permutation-classification/prove2me/make_payloads.py
python3 papers/sum-permutation-classification/prove2me/make_explanations.py
python3 papers/sum-permutation-classification/prove2me/make_mission_draft.py
```

The generator uses only Stage 1/2 elaborator facts for declaration spans, proof cuts, docstring removal, and target renames. The target verifier compiles the original five modules and the exact generated upload text with strict flags, accepts only the 29 intentional `sorry` warnings in theorem stubs, checks solution safety, and diffs `ppExpr` output.

Paper and computational checks:

```bash
python3 verifiers/m6_sumperm_verify.py
python3 verifiers/m6_sumperm_recursion_all256.py
```

The second script checks reflection recursion for all 256 periodically extended length-8 binary words through `n <= 60`. This resolves the earlier discrepancy between the paper's stated computational coverage and the original four-pattern recursion sample.

## Private uploader and mission draft

All payload objects are marked `private: true`. The uploader records state before and after every call, polls existing jobs on resume, submits theorem solutions leaves-first, and has no public-release operation:

```bash
python3 papers/sum-permutation-classification/prove2me/upload_private.py all
python3 papers/sum-permutation-classification/prove2me/upload_private.py all --execute
python3 papers/sum-permutation-classification/prove2me/upload_private.py check --execute
```

The first command is a dry run. Use `--execute` only for the same private staging account. The final check writes a 4-definition/29-Proved report without changing visibility.

The proposal creator is also Draft-only:

```bash
python3 papers/sum-permutation-classification/prove2me/create_mission_proposal.py --execute
```

It creates or updates a Draft proposal, adds reference items and milestones, and never submits the proposal.

## API notes recorded during staging

- Prove2Me 0.14.10 adds `Def_` to the API `definition_name`. The correct payload names are `SumPerm_Defs`, `SumPerm_Reflection`, `SumPerm_TwoMatching`, and `SumPerm_Main`, producing imports `Definitions.Def_SumPerm_*`.
- An initial private definition mistakenly named `Def_SumPerm_Defs` was deprecated in the same account (`dafc9b1d-fc17-5d3b-a3a8-b14d1891d224`); it is not referenced by the generated tree. The corrected definition is `e03bd2ca-5c8e-53da-ae43-ccf7c5ef52f6`.
- One solution briefly returned `SKETCH_ACCEPTED` while the server recomputed its children. Polling the same submission reached `ACCEPTED`; no duplicate submission was made. The uploader therefore treats `SKETCH_ACCEPTED` as pending until a terminal accepted or failed verdict.

## Main files

- `upload_plan.json`: independently cross-checked 29-node DAG and leaves-first order.
- `upload_payloads.json`: private definition/theorem payloads with commit-pinned source URLs.
- `solution_explanations/`: one human-readable proof explanation per solution.
- `BLIND_READBACK.md`: independent code-only statement read-back.
- `mission_description.md`, `mission_draft.json`: ResearchPaper proposal content.
- `private_upload_state.json`, `mission_proposal_state.json`: local idempotency records (not committed to the public source branch).
- `private_verification_report.json`, `mission_proposal_ready.json`: final local status snapshots (not committed).
