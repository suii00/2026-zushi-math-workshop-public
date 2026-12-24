# Problem 13: generalized banana-tree local moves

Lean 形式化の独立ディレクトリです。グラフ本体や終局の最大駒数ではなく、
中心 `r`・幹 `a`・中点 `b` を `Bool` に圧縮した合法手と、その局所不変量を扱います。
各ファイルは `Mathlib` を import します。

## `BananaLocal.lean`

- `Arm k`: 葉数 `k`、占有葉数 `s`、証明フィールド `s ≤ k`、幹・中点 `a,b : Bool`。
- `Local k`: 一つの `Arm k` と中心 `r : Bool`。
- `f`: `(00,10,01,11)` と葉の全满・非全满による指定の表をそのまま定義。
- `Local.Step`: 五種類の片腕合法手を持つ `Type` 上の遷移データ。
  - `b-a-r`, `r-a-b`
  - `a-b-leaf`, `leaf-b-a`
  - 同じ中点の別葉間 `leaf-b-leaf`（`0 < s < k`）
- `Pair.State`: 葉数が異なってよい、左右に区別された二枝。
  `Pair.jumpTrunks` が `a₁-r-a₂`。
- `Local.Step_S`, `Local.Step_H`: 全片腕手で `S,H` が非増加。
- `Pair.jumpTrunks_S`, `Pair.jumpTrunks_H`, `Pair.jumpTrunks_parity`:
  影響を受ける二枝だけの局所和についての対応結果。
- `Local.jumpRAB_S`: `r-a-b` では一般に `S` が厳密に減少。
- `Local.FullExceptMid.forced`: 全满で中点だけが穴の片腕状態では、片腕合法手が
  `r-a-b` に一意であること。
- `Local.FullExceptMid.forced_S_decrease`: 強制手と厳密な `S` の減少を一つにした再利用補題。
- `Local.FullExceptMid.rab_S_drop`: 減少量は `k=0` なら 1、`k>0` なら 3。
- `Global.State`: 枝ごとに容量を変えられる有限腕族。`Global.Step` は片腕手の埋め込みと
  異なる二枝間手の全てを含みます。
- `Global.FullExceptOneMid.forced`: 全ての幹・葉が占有され、中心も占有され、指定した中点だけが
  空いている状態では、**大域の全合法手**がその `r-a-b` に一意であること。
- `Global.FullExceptOneMid.rabTarget_S_decrease` と `forced_S_decrease`:
  全枝和 `S` の厳密な減少、および強制手との組版。

### 偶奇と手順

同じ中点の別葉へのジャンプでは、幹・中点の占有数はちょうど 1 減るため偶奇が反転します。
`Local.jumpLeafLeaf_parity_flip` がその補題、
`Local.leafLeaf_parity_is_not_invariant` が `k=2,s=1,a=0,b=1` の反例です。

- `Local.Step_augmented_parity`: 一つの手について、
  `F = 幹・中点数 + 累積別葉ジャンプ回数` の mod 2 不変性。
- `Local.Run_augmented_parity`: `Run`（空列を含む有限手順）への持ち上げ。
- `Local.SafeRun_parity`: 別葉ジャンプを構文的に含まない `SafeRun` での偶奇保存。
- `Local.Run_S`, `Local.Run_H`: 手順全体でも `S,H` は非増加。

## `GlobalLift.lean`

表現に依存しない有限腕族 `Config ι α` と、局所重み関数を使う補題群です。
`BananaLocal` の各不等式・偶奇式を仮定として供給すれば、複数枝の和に利用できます。
`WithCapacity α` と `WithCapacity.measure` により、重みが枝容量 `k_i` に依存する場合も
同一の API で扱えます。

- 根と一枝の同時更新、根と異なる二枝の同時更新、根を変えない更新。
- 二枝間手に必要な「中心・変更二枝の合計が非増加」の形:
  `S_setRootTwoArms_le_of_sum`, `H_setRootTwoArms_le_of_sum`。
- 合計の偶奇: `trunkParityNat_setRootTwoArms_of_sum`（および `ZMod 2` 版）。
- 強制 `r-a-b` の厳密な大域 `S` 減少に対応する `forced_rab_S_lt`。
- `ScoreInvariant.reflTransGen`: 全手に共通の `S,H` 非増加の有限手順化。
- `StepInvariant.reflTransGen`: 保存される偶奇を持つ手の有限手順化。

なお、`GlobalLift.lean` は汎用の和の補題集です。
`BananaLocal.Global` には大域遷移と強制手の証明を実装済みですが、
その各遷移を `GlobalLift` の汎用補題へ一つずつ接続する層は省略しています。
前回相談した Fool's Solitaire の完全な終局上界・最大駒数定理は形式化していません。

## 実測環境とビルド

Lean 4.35.0。`lean-toolchain` に同じ版を記録しています。Lake は使いません。

```bash
cd lean/problem13-banana-local
lean --version
lean BananaLocal.lean
lean GlobalLift.lean
```

再現時の出力は `build.log` に保存します。両ファイルとも `sorry`, `admit`, 追加公理を使っていません。
