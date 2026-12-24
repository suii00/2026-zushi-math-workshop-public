# 問題02 Gale's Nim：正規入力と残余による DFA 状態下界

このディレクトリは、原典の大規模計算を仮定しない最小の自己完結成果です。
中心は、**接頭辞の幅を一切揃えなくてよい一般 DFA 補題**と、合法手の
有限証書まで閉じた小さい下界です。4山の XOR 公式は使っていません。

## 証明済みの主定理

### 1. 任意幅の残余識別補題（`GaleLowerBound.lean`）

```lean
Gale.DFA.card_le_of_residual_ne
Gale.card_le_of_gale_residual_ne
Gale.decode_append
```

`DFA.card_le_of_residual_ne` の証明は、等しい読了状態に同じ語 `s` を
続ければ `List.foldl_append` で同じ状態へ至る、というだけです。接頭辞
`p,q : List α` に同長条件はなく、接尾辞集合もゲームも関係しません。
残余差から接頭辞読了状態への単射を作り、全状態数を下から抑えます。
論理的には「区別できる => 状態が違う」だけで、その逆は主張しません。

`decode_append` は、下位桁優先の語について

```text
decode (p ++ s) = decode p + 2^(length p) * decode s
```

を成分ごとに証明します。したがって、別々の幅の `p` に同じ `s` を
接続する計算も、定義上の語の連結と一致します。

`card_le_of_gale_residual_ne` は、DFA の正しさ `Correct M`、完成語の
正規性、およびゲーム残余の識別を明示的な仮定として分離した橋です。
特に、これだけでは大規模残余識別の有限計算を証明したことになりません。

### 2. カーネルのみの 3 状態下界（`GaleThree.lean`）

```lean
Gale.three_states {M : DFA Column} [Fintype M.State]
  (hM : Correct M) : 3 ≤ Fintype.card M.State
```

有限残余を仮定に持たず、使うのは「その DFA が全正規語で正しい」という
当然の前提だけです。`decide` で次を検査しています。

* 座標がすべて `0,...,7` の `8^4 = 4096` 局面で、全合法一手の再帰。
* 3接頭辞 × 2接尾辞の正規性・箱内性。
* 有限残余表 `PP, NN, NP` の識別。

接尾辞の順に `(S0,S1)` とすると、3代表の復号結果は次の通りです。

| 残余 | `S0` での局面 | `S1` での局面 |
|---|---|---|
| PP | `(4,4,6,6)` P | `(2,2,6,6)` P |
| NN | `(4,4,6,7)` N | `(2,2,6,7)` N |
| NP | `(4,5,6,7)` N | `(2,3,6,7)` P |

外部 Python は証書生成と独立照合に使いますが、その結果は仮定しません。
`certificate_valid7` の後、石の総数に関する強帰納法
`value_correct_of_follows` で `Losing` と接続します。

### 3. ネイティブ信頼を明示した 5 状態下界（`GaleFive.lean`）

```lean
Gale.five_states {M : DFA Column} [Fintype M.State]
  (hM : Correct M) : 5 ≤ Fintype.card M.State
```

こちらは座標 `0,...,11` の `12^4 = 20736` 局面の合法手再帰を
`native_decide` で検査します。正規性・箱内性・残余表は `decide` です。
したがって、残余の有限仮定はありませんが、**カーネルのみの定理ではなく、
1個のネイティブ実行信頼公理が残ります**。

独立 DP では、1桁の全16接頭辞と、厳密増大する5個の `q` に対応する
5接尾辞で残余がちょうど5種類 `00000,00001,00100,01000,10000` です。
Lean 定理はその代表5接頭辞を使います。

## 正規入力・勝敗の原典対応

照合元は指定された公開短報、定理2とその直前の規則・桁読みの定義です。
確認時の PDF SHA-256 は
`a815469aed82a1264e079475cb4dfaf0c16a6f2a7aca8334ef50e9e1afd02c70` です。

* `Column := Quad Bool` が `{0,1}^4`、`Word := List Column` が下位桁からの
  同時入力、`decode` がその復号です。等長は、同じ列の四成分を一桁とする
  この表現そのものが担います。`encode` は指定幅まで零詰めして作ります。
* `NormalWord` は、非空語、正の広義昇順四山、最後の共通桁が非零を要求します。
  原典の「正の昇順4山」と、有限計算で `1 ≤ a ≤ b ≤ c ≤ d` とする記述の
  広い入力領域です。定理2の `q` を使う構成の狭義増大はその部分集合です。
* `Terminal` は非空山が高々1個の終了条件、`RawDecrease` は一山だけを減らす
  算術的関係、`Move := ¬Terminal x ∧ RawDecrease x y` が合法手です。
  終局での算術的減少を合法手と混同しないよう分けてあります。
* `Losing` は石の総数に関する整礎再帰で、終局なら P、非終局では全ての
  `Move` の行き先が非 P のとき P です。`Losing_unfold` がその再帰方程式です。
* `Correct M` は全ての正規語について `M.Accepts w ↔ Losing (decode w)`。
  桁順、正規性、P/N の橋を型の外側の約束事にせず宣言に含めています。
* `S : List Word` 上の「全ての接尾辞」は `∀ s ∈ S` の意味です。
  全ての可能な接尾辞への無限定量化ではありません。

原典定理2の具体的な接頭辞族は、`0 ≤ r_i < 32` の下位5列と、
`x_i = 32q_i + r_i` となる上位5列です。`q` は
`1 ≤ q1 < q2 < q3 < q4 ≤ 31, q4 ≥ 16` に限ります。従って公表計算の
対象は固定幅の `32^4` 個の残余です。ここで証明した DFA 補題はその特殊形に
限定せず、`S` 上の残余にだけ量化を置きます。公表計算と小例の対象や量化を
同一視していないことは、下記の未検証範囲にも明記します。

## 残る有限仮定と未検証範囲

* 原典の `1,048,576`、別途提示された `1,535,997` の大規模残余識別は
  **再計算していません**。その下界を `card_le_of_gale_residual_ne` から得る
  には、対応する全接頭辞について `hnormal` と `hresidual` を供給する必要が
  あります。ここでの一般補題は、その2つを仮定する部分と有限勝敗表を
  証明する部分を分けるためのものです。
* 小さな混在幅の Gale 残余表も計算していません。異なる幅を許すのは証明済みの
  一般 DFA 補題であり、3状態・5状態の具体表はともに1桁接頭辞です。
* B=11 の全表を `native_decide` から `decide` へ置換する試行は、約100秒、
  最大 RSS 12.2 GB で SIGKILL になりました（`kernel-decide-five-failed.log`）。
  B=7 のカーネル証明は成功しています。

## ビルドと公理

環境は VM の Lean **4.35.0**（commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）。
Lake は使わず、Mathlib とローカルの `.build` を `LEAN_PATH` に使います。

```bash
cd lean/problem02-gale-lower-bound
./build.sh 2>&1 | tee build.log
```

`build.log` が実際のコマンド・独立 Python 照合・全ビルド・`#print axioms`
です。主要出力は次の区分です。

* `DFA.card_le_of_residual_ne`： `[propext, Classical.choice, Quot.sound]`
* `value_correct_of_follows`： `[propext, Classical.choice, Quot.sound]`
* `certificate_valid7`： `[propext]`
* `three_states`： `[propext, Classical.choice, Quot.sound]`
* `certificate_valid`（B=11）： `[propext, certificate_valid._native.native_decide.ax_1_1]`
* `five_states`：上記の標準的公理と B=11 のネイティブ信頼のみ

`three_states` と一般補題に `sorryAx`、独自公理、ネイティブ実行信頼は
ありません。標準的な `Classical.choice` は Mathlib の整礎・有限型の基盤で、
ゲーム固有の仮定ではありません。

## 使用した公式 Lean スキル

公式カタログ `https://skills.openmathmodel.org/index.json` に記載された版の
`SKILL.md` を読み、次の分担で使いました。

* `lean-workflow`（catalog version `sha256:3e8c…b5ae0`）：
  `GaleLowerBound/Three/Five` の証明作成、`build.sh` による再ビルド、
  `decide` 置換試行、`#print axioms` による信頼範囲の確認。
* `lean-statement-audit`（catalog version `sha256:de2a…c2b33`）：
  `NormalWord`, `Terminal`, `RawDecrease`, `Move`, `Losing`, `Correct`,
  `card_le_of_gale_residual_ne` の原典対応。特に source fidelity と
  コンパイル成功を分け、正規性・残余の有限仮定を上記の通り記録しました。
