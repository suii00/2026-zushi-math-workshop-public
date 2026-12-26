# Prove2Me Handoff Guide — Paper 1 (`SumPerm`)

This guide lets you move Paper 1 and its Lean 4 formalization from this **Team project** into your **Private project** and publish it on [Prove2Me](https://prove2.me) without exposing personal API credentials in a shared Team workspace.

## 1. Source files in this Team project

Source repository path (readable directly from any of your Private projects on the same VM):

```text
/workspace/nucleus/work/projects/p-accaf921ac754bf4b1f6e0b117faf8cf/repo
```

Deliverables to copy:
- `SumPerm/` (`Defs.lean`, `Interval.lean`, `Reflection.lean`, `TwoMatching.lean`, `Main.lean`)
- `papers/sum-permutation-classification/` (`main.tex`, `references.bib`, `main.pdf`, `STATEMENT_AUDIT.md`, `PROVE2ME_HANDOFF.md`)
- `.ultramath/smy4969ce/m6/verify.py` (independent Python verification script)

## 2. Copy command to run inside your Private project

Open (or create and reuse) a **Private project** in Open Math OS, and run:

```bash
SRC=/workspace/nucleus/work/projects/p-accaf921ac754bf4b1f6e0b117faf8cf/repo
cp -r "$SRC/SumPerm" ./SumPerm
mkdir -p ./papers
cp -r "$SRC/papers/sum-permutation-classification" ./papers/sum-permutation-classification
cp "$SRC/.ultramath/smy4969ce/m6/verify.py" ./papers/sum-permutation-classification/verify.py
```

## 3. Prove2Me authentication & environment setup (inside the Private project)

Load `/skill prove2me` in your Private project chat, then:

```bash
python3 .skill/prove2me/scripts/prove2me.py setup-workspace
python3 .skill/prove2me/scripts/prove2me.py auth init
```

1. Open `.prove2me-key.txt` in the Private project's **Files** editor (never paste API keys in chat).
2. Paste your `p2m_...` API key from `https://prove2.me` (account menu → **API key**) and save (`Cmd/Ctrl+S`).
3. Import and verify:
   ```bash
   python3 .skill/prove2me/scripts/prove2me.py auth import
   python3 .skill/prove2me/scripts/prove2me.py auth status --verify
   python3 .skill/prove2me/scripts/prove2me.py doctor
   ```
4. If `doctor` confirms that Prove2Me's active Lean/Mathlib environment (default: Lean v4.33.1 / Mathlib `0df444a`, dated 2026-08-21) differs from system Lean v4.35.0, install an isolated toolchain only if no exact preinstalled environment is available:
   ```bash
   python3 .skill/prove2me/scripts/prove2me.py lean-setup --yes
   ```
   In the current Private project, `/opt/lean.orig` + `/opt/mathlib.orig` already match the live target, so no installation is needed. Run `bash papers/sum-permutation-classification/prove2me/verify_generated_v4_33_1.sh` for the exact generated-text build and elaborated-type diff.
   Primary-source verification and the actual 4.33.1 build confirmed **0 breaking API incompatibilities** in `SumPerm/` (`Set.mem_ofPred_eq`, `Set.mem_sdiff`, `Set.InjOn.ncard_image`, and `push Not` all already exist in `0df444a` — do **not** downgrade them). See `COMPAT_v4_33_1.md` for the full check and the Prove2Me `Definitions/` bundling requirements (notably embedding `exists_canonicalPrefix` inside `canonicalPrefixOf`'s `Definitions` bundle to avoid `sorryAx` taint).

## 4. Publish via `upload_full_project` + Mission Proposal

Follow `.skill/prove2me/references/upload_full_project.md` and `.skill/prove2me/references/mission_captain.md`:
1. Run `extract_decl_graph.lean` and `extract_sketch_info.lean` over `SumPerm/` (do not hand-split).
2. Generate `Definitions/Def_*.lean`, `Theorems/Thm_*.lean`, `Solutions/Sol_*.lean` in `prove2me_workspace/`, `lake build` them, and diff elaborated types (`ppExpr`) against the original `SumPerm/`.
3. Run an independent blind read-back audit (`.skill/prove2me/references/mission_auditor.md`) on the main theorem statements.
4. Upload in strict topological order (definitions → theorems leaf-to-root → solutions leaf-to-root, polling every `job_id` and `submission_id`; optionally start with `private: true` before calling `make-public`).
5. Draft a `ResearchPaper` Mission Proposal on top of the published Proved nodes, targeting:
   - Headline goal: `SumPerm.classification_iff_ncard` (Theorem 1.1)
   - Key milestones: `SumPerm.canonicalSet_imp_uniqueInDyadic` (Lemma 2.2), `SumPerm.reflection_unique` + `SumPerm.reflection_structure` (Lemma 3.1), `SumPerm.canonicalSet_reflection_recursion` (Theorem 3.2), `SumPerm.det_sumMatrix_eq_neg_one_pow` (Corollary 3.3), `SumPerm.two_matchings_of_extra` (Lemma 4.1), `SumPerm.uniqueSumPerm_imp_canonicalSet` (Theorem 4.2), `SumPerm.uniqueInDyadic_imp_canonicalSet` (Proposition 5.1), `SumPerm.goodRestrictions_bijOn` + `SumPerm.goodRestrictions_ncard` (Proposition 6.1).

## 5. Ready-to-paste prompt for your Private project chat

```text
/skill prove2me
/skill lean-statement-audit
Team プロジェクト `/workspace/nucleus/work/projects/p-accaf921ac754bf4b1f6e0b117faf8cf/repo` から
`SumPerm/` と `papers/sum-permutation-classification/` をこの Private プロジェクトへコピーし、
`papers/sum-permutation-classification/PROVE2ME_HANDOFF.md` に従って
Prove2Me への認証準備（`setup-workspace` と `auth init`）まで進めてください。
```
