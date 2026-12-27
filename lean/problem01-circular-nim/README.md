# Circular Nim (6,2) の零山断面と Open Problem 3

Lean 4 で、石数に上限を置かずに T2–T5 を検証した。局面を自然数の列として表し、一手では隣接対に含まれる山の片方または両方を減らす。SG 値は合法手の行き先の値の mex で定義し、値が 0 の局面を必敗局面（P 局面）とする。

## A. CN(6,2) の零山断面

隣接する二つの山が空なら、残りの四山を円周順に読むと PN(4,2) になる。着手前後の局面を零山の挿入・削除で対応させると、合法手が両方向に一致する（T4）。任意の隣接対について成り立つ。[ZeroReduction.lean](ZeroReduction.lean)・[原論文 Example 2.8(1)](https://arxiv.org/html/2604.02587v1#S2.Ex8)

PN(4,2) の必敗局面は次の条件で完全に分類される（T5）。

$$
(a,b,c,d)\in\mathcal P\bigl(\mathrm{PN}(4,2)\bigr)
\iff
(b=0\land a=c+d)\lor(c=0\land a+b=d).
$$

したがって CN(6,2) の $(0,0,a,b,c,d)$ とその回転も同じ条件で分類できる。PN(4,2) の定理は原論文の定理4.1の一例で、1996年の文献にも式が明記されている。[PathFour.lean](PathFour.lean)・[原論文 §4](https://arxiv.org/html/2604.02587v1#S4)・[Ehrenborg–Steingrímsson §8](https://www.ms.uky.edu/~jrge/Papers/Simplicial_Nim.pdf#page=28)

一つの山を零に固定した断面は、同じく合法手が一致する PN(5,2) に帰着する。五山の一般の必敗局面分類は未解決で、本形式化では縮約までを証明した。$a\le b$ 側について提示文が参照する C1 は、命題の式と有限検証の上限を確認できていない。[ZeroReduction.lean](ZeroReduction.lean)・[篠田の講演資料 p. 8](https://www.nara-wu.ac.jp/math/personal/shinoda/20250825.pdf#page=8)

## B. Open Problem 3

原論文のゲーム $G=\mathrm{SN}(4,\{\{a,b\},\{b,c\},\{d\}\})$ の合法手は、PN(3,2) と単一 Nim 山の直和の合法手に一致する（T2）。$g(a,b,c)$ を PN(3,2) の SG 値として、$G$ の SG 値は $g(a,b,c)\oplus d$ で、必敗条件は $d=g(a,b,c)$ となる。ゆえに $G$ の必敗局面を記述することと $g$ を決定することが同値である。[OpenProblemThree.lean](OpenProblemThree.lean)・[原論文 §8](https://arxiv.org/html/2604.02587v1#S8)

PN(3,2) の必敗局面は $(a,0,a)$ に限られ（T3）、中央が空なら両端が独立に動くため $g(a,0,c)=a\oplus c$ となる。中央が正の場合の一般式は未解決で、Auxiliary Nim として既知の部分結果がある。中央が1で左端が24の断面については、このリポジトリに既存の形式証明がある。[OpenProblemThree.lean](OpenProblemThree.lean)・[Auxiliary Nim](https://math.colgate.edu/~integers/ug4/ug4.pdf)・[周期96の形式証明](../../research-round-1/01-proof/README.md)

CN(6,2) の $(a,b,c,0,d,0)$ と PN(5,2) の $(d,0,a,b,c)$ は、ともに $G$ に縮約される。したがって両方で必敗条件は $d=g(a,b,c)$ であり、五山を完全に分類すれば三山の SG 値も決まる。[Consequences.lean](Consequences.lean)

CN(6,2) では、任意の非零 0–1 ベクトル $z$ について、$p$ が必敗で $p+z$ が必勝となる局面がある。たとえば全成分が1のベクトルには、$p=(0,2,0,4,2,4)$ が反例となる。証明では、着手で外に出ない二つの有限領域（729局面と2,304局面）について、全合法手に対する必敗判定の漸化式を Lean のカーネルで検査した。Open Problem 3 の $G$ に対しても、少数の具体的な局面から非零 0–1 不変ベクトルの不存在を証明した。このため、原論文の不変ベクトルによる縮約はどちらのゲームでも全体には適用できない。[Invariance.lean](Invariance.lean)・[OpenProblemThree.lean](OpenProblemThree.lean)・[原論文 Remark 3.3(6)](https://arxiv.org/html/2604.02587v1#S3.Remarkremark1)

## C. 六山の層の周期判定から出た補題

[Observation.lean](Observation.lean) でブール立方体のハミング距離を定義した。距離を増やさない写像と等長写像がある集合で一致し、その集合が候補点の任意の二座標の値を実現すれば、候補点でも一致する。二つの座標列に正の周期または反転周期を与え、同時に現れる値がいつまでに出そろうかも検証した。[必要な観測回数](../../research-round-28/simplicial/Observation.md)の前向きの上界で使う部分である。符号付き置換の構成、必要回数の算術的な最大化、下界と任意入力での合成は本文の証明による。

## 再現

リポジトリのルートから実行する。Lean 4.36.0 と同梱の `leanchecker` を使う。主要定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` の範囲に収まる。

```sh
lean/problem01-circular-nim/verify.sh
```
