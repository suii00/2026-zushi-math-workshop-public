# `SumPerm/` 互換性チェック・修正案（Prove2Me: Lean v4.33.1 / Mathlib `0df444a`）

## 1. 結論サマリー

| チェック層 | 結果 | 概要 |
|---|---|---|
| **A. Lean v4.33.1 / Mathlib `0df444a` API 互換性** | **既知の破壊的非互換 0 件（修正不要見込み）** | `0df444a`（2026-08-21）と本 VM の `56a0058`（2026-10-13）の差は 53 日。`Set.mem_ofPred_eq`・`Set.mem_sdiff`・`Set.InjOn.ncard_image`・`push Not` を含め、参照シンボル・直接 import はすべて一次ソース上で `0df444a` に存在確認済み。 |
| **B. `-DautoImplicit=false` 厳格ビルド** | **ローカル通過（0 errors / 0 warnings）** | Prove2Me サーバと同等の `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` で全 5 ファイル完走（Lean v4.35.0 環境）。 |
| **C. Prove2Me 公開構造（`upload_full_project.md`）** | **要対応 3 点（変換時対応）** | ① `canonicalPrefixOf` の **Def-embedded theorem**（`exists_canonicalPrefix` 等の同梱必須）、② 4 ファイルに分散した 12 個の `def` の `Definitions/` バンドル化、③ `namespace SumPerm` を閉じてトップレベル `theorem solution` とする変換。ASCII 命名規則は 69 実宣言すべて合格。 |
| **D. Lean v4.33.1 実バイナリでの実コンパイル** | **実機 PASS（原本・生成公開テキストとも全件）** | `/opt/lean.orig` + `/opt/mathlib.orig` が目標環境と一致。原本 5 モジュールと downstream import、および生成した 4 定義バンドル・29 定理スタブ・29 証明を厳格フラグで検証。 elaborated type も 29/29 一致。 |

---

## 2. 一次ソース照合結果（Lean v4.33.1 / Mathlib `0df444a`）

- ターゲット Mathlib コミット: `leanprover-community/mathlib4` @ `0df444a360eaa60ab8c11dca51a86af692955474`（2026-08-21、`lean-toolchain = leanprover/lean4:v4.33.1`）
- 本 VM の Mathlib コミット: `56a005855ea17e0b0958f73ec801ae140b0a1679`（2026-10-13、`lean-toolchain = leanprover/lean4:v4.35.0`）

### 2.1 旧版ハンドオフで懸念していた 4 項目（すべて `0df444a` 互換確認済み・ダウングレード不要）

以前の推測と異なり、以下 4 項目はいずれも `2026-08-21` 以前に改名済みであり、`0df444a` に現行名がそのまま存在します（旧名へ戻すと逆に deprecation 警告が発生します）：

| シンボル / タクティク | `SumPerm/` 内の箇所 | `0df444a` での状態（一次ソース確認） |
|---|---|---|
| `Set.mem_ofPred_eq` | `Defs.lean:173,207`, `Interval.lean:78`, `Reflection.lean:288`, `Main.lean:37,58,275,320,328,345,397`（計 11 箇所） | `Mathlib/Data/Set/Operations.lean` に存在（旧名 `mem_setOf_eq` は `2026-07-09` に非推奨化済み） |
| `Set.mem_sdiff` | `Defs.lean:130`, `Interval.lean:142`, `TwoMatching.lean:294`, `Main.lean:275,294`（計 5 箇所） | `Mathlib/Data/Set/Operations.lean` に存在（旧名 `mem_diff` は `2026-06-03` に非推奨化済み） |
| `Set.InjOn.ncard_image` | `Main.lean:381,416`（計 2 箇所） | `Mathlib/Data/Set/Card.lean:816` に存在（旧名 `ncard_image_of_injOn` は `2026-01-30` に非推奨化済み） |
| `push Not` | `Main.lean:91`（1 箇所） | `Mathlib/Tactic/Push.lean` に存在（旧名 `push_neg` は `2026-03-29` に非推奨化済み） |

### 2.2 直接 import（4 本すべて `0df444a` で存在確認済み）

1. `Mathlib.GroupTheory.Perm.Basic`（`SumPerm/Defs.lean:1`）
2. `Mathlib.Data.Set.Card`（`SumPerm/Defs.lean:2`）
3. `Mathlib.Data.Nat.Find`（`SumPerm/Defs.lean:3`）
4. `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`（`SumPerm/Main.lean:2`）

### 2.3 その他の主要参照シンボル・依存モジュール精査

- `SumPerm/` が明示参照する全 95 外部シンボルを Lean メタプログラムで定義モジュールへ対応付け、主要モジュール（`Data/Set/{Basic,Operations,Insert,Function,Card}`, `Data/Finset/Card`, `Data/Nat/{Find,Init}`, `Order/Interval/Finset/Nat`, `Order/Monotone/Basic`, `GroupTheory/Perm/{Basic,Sign}`, `LinearAlgebra/Matrix/Determinant/Basic`, `Algebra/Ring/Int/Units`, `Algebra/BigOperators/Group/Finset/Basic`, `Data/Int/Cast/Lemmas`, `Tactic/Push`、および `lean4` `v4.33.1` の `Init/Data/Int/LemmasAux.lean`）を `0df444a` / `v4.33.1` で確認済み。
- 上記 19 Mathlib モジュール全体で `2026-08-21`〜`2026-10-13` に追加された deprecation は `Finset.exists_not_mem_of_card_lt_enatCard`（`Data/Set/Card.lean:1297`）1 件のみで、`SumPerm/` では未使用。
- Lean `v4.34.0`・`v4.34.1`・`v4.35.0` の Breaking Changes（`if_pos`/`if_neg` 改名、`Nat.div_eq`、`letFun`、`String.toList`、`rwa at h` 厳格化、`constructor` 警告、`Decidable`、`grind`、`reduceBool` 削除、`{f x}` 改行インデント）のいずれにも `SumPerm/` は該当しない（`Main.lean:95` の `rwa [add_comm]` はゴール適用であり `at h` ではない）。

---

## 3. Prove2Me 公開時（`upload_full_project.md`）に必須となる構造対応・修正案

`extract_decl_graph.lean` を `SumPerm/` へ適用した結果、全 69 実宣言（`def` 12 個、`lemma`/`theorem` 57 個）から以下の 3 点の対応方針が確定しました。

### 対応 1（必須・最重要）: `canonicalPrefixOf` の Def-embedded theorem 問題

- **検出箇所**: `SumPerm/Main.lean:300-302`
  ```lean
  noncomputable def canonicalPrefixOf (m : ℕ) : Set ℕ :=
    if h : 2 ≤ m then (exists_canonicalPrefix m h).choose else ∅
  ```
- **問題**: `def` の本体が定理 `SumPerm.exists_canonicalPrefix` を直接参照しています。`Definitions/Def_*.lean` が `Theorems/Thm_*`（`sorry` スタブ）を import すると、それを使う全定理（`canonicalRestrictions_bijOn`・`goodRestrictions_bijOn` 等）が **`sorryAx` 汚染** でリジェクトされます。
- **修正案（推奨）**: `canonicalPrefixOf` を含む `Definitions` バンドル内に、以下の依存閉包を **証明済み（sorry なし）のまま同梱** する：
  - `SumPerm.IsCanonicalSeq.pow_two`（`Defs.lean:117-120`）
  - `SumPerm.IsCanonicalPrefix.singleton_two`（`Defs.lean:170-176`）
  - `SumPerm.IsCanonicalPrefix.insert_next`（`Defs.lean:178-217`）
  - `SumPerm.exists_canonicalPrefix`（`Main.lean:221-234`）
  - （必要に応じて `IsCanonicalSeq.{ge_two, lt_succ, strictMono}` 等の小補題も同梱）

### 対応 2（必須）: 4 ファイルに分散した 12 個の `def` の `Definitions/` バンドル設計

| 元ファイル | `def` 名 | 公開定理の型 (`typeDeps`) で使用？ | Prove2Me 配置案 |
|---|---|---|---|
| `SumPerm/Defs.lean` | `IsSumPerm`, `HasUniqueSumPerm`, `HasUniqueInDyadic`, `IsCanonicalSeq`, `IsCanonicalSet`, `IsCanonicalPrefix` | はい | `Definitions/Def_SumPerm_Core.lean` |
| `SumPerm/Main.lean` | `sumMatrix`, `canonicalRestrictions`, `canonicalPrefixOf` | はい | `Definitions/Def_SumPerm_Main.lean`（上記 Def-embedded theorem 群を同梱、`Def_SumPerm_Core` を import） |
| `SumPerm/Reflection.lean` | `pasteReflection` | いいえ（証明内のみ） | `Definitions/Def_SumPerm_Helpers.lean`（または各 `Sol_` へインライン） |
| `SumPerm/TwoMatching.lean` | `extendFix`, `extendSwap` | いいえ（証明内のみ） | 同上 |

### 対応 3（必須）: `namespace` とトップレベル `theorem solution` 変換

- Prove2Me の `/verify` は `Solutions/Sol_*.lean` において **トップレベル `theorem solution`** を要求します（`namespace SumPerm` の内側に置くと `SumPerm.solution` になって失敗）。
- **修正案**: `upload_full_project.md` Phase 3–4 に従い、手作業で分割せず `extract_decl_graph.lean` + `extract_sketch_info.lean` の骨格減算（skeleton subtraction）で生成し、各 `Sol_*.lean` はインライン補題の直後で `end SumPerm` を閉じて `open SumPerm in theorem solution ...` とする。
- `SumPerm/Defs.lean` の入れ子 `namespace IsCanonicalSeq`（`variable {a : ℕ → ℕ}` あり）および `namespace IsCanonicalPrefix` も骨格減算によりそのまま維持される。
- **ASCII 識別子チェック**: 全 69 実宣言にプライム `'` や非 ASCII 文字は **0 件**（リネーム不要）。

---

## 4. Private プロジェクトでの実ビルド検証（v4.33.1 実機確認済み）

現在の Private プロジェクトには `/opt/lean.orig`（Lean 4.33.1）と `/opt/mathlib.orig`（Mathlib `0df444a`）が既にあり、追加インストールなしで目標環境を再現できます。以下が原本 5 モジュール、生成した 4 定義バンドル・29 定理スタブ・29 証明、および原本／公開スタブの elaborated-type diff を一括検証します：

```bash
bash papers/sum-permutation-classification/prove2me/verify_generated_v4_33_1.sh
```

2026-12-26 の実行結果は、原本・生成物とも 0 errors、定義と証明は 0 warnings、スタブは意図した 29 件の `sorry` 警告のみ、elaborated type は 29/29 完全一致でした。API 修正や局所 downgrade は不要です。
