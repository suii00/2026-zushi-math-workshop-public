# 問題04　周期の始点と逆 mex の関係

Larsson–Manabe–Miyadera の予想1は、一山の三手減算で、周期部に関する条件 (a) と逆 mex の同値を問う。定義8のように全山高で解釈すると答えは **No**。最近の Hexagon 論文に反例 $\{1,4,10\}$ があり、今回、Zhang の公表式から $\{1,4,5k\}$ ($k\ge2$) がすべて反例となることを確認した。加法型の予想2は **Yes**。Fable の行ごとの議論を独立に再構成し、周期の形に依存しない、偶奇を両方扱う短い証明を Lean で検証した。両方の Yes/No は公表済みであり、等級Aの欄に再検証として記録する。[原文の定義8](https://arxiv.org/html/2605.14321v1#S2)・[予想1・2](https://arxiv.org/html/2605.14321v1#S4.SS1)・[公表済みの解答](https://hexagonmath.org/2612.01257v1)

## 予想1の全山高版で最大手が最も小さい反例

最大手の小さい順に調べると、$\{2,4,7\}$ がすでに反例となる。前周期は $00112203$、周期は $102$。各零の $a=2$ 方向の間隔は3で条件 (a) は成立するが、山高3で $G(3)=1$、$G(5),G(7),G(10)$ はそれぞれ2、3、2なので逆 mex は0になる。最大手6以下の20組には反例がなく、7を最大手とするこの例が最大手について最小である。[最大手順の全列挙](reverse_mex.log)・[全山高に対する Lean 検証](SmallCounterexample.lean)・[依存公理](small-counterexample-lean.log)

## 予想1の全山高版の無限族

$c=5k$、$k\ge2$、$H=01012$、$V=012012$ と置く。Zhang の Example 2.4(3) によれば、$\{1,4,c\}$ の Grundy 列は前周期 $H^k323013$ の後に $H^{k-1}V$ を反復する。$c+1$ 周期で、周期中の零の間隔は2か3。よって「間隔が4以上の偶数」で課される条件 (a) は満たされる。一方、$G(c)=3$ で、$G(c+1)=2$、$G(c+4)=1$、$G(2c)=2$ だから $c$ で逆 mex は0になる。$G(2c)=2$ は、$2c$ が最初の反復に含まれる $H^{k-1}$ の末尾であることによる。$\gcd(1,4,c)=1$ なので、既知例の一様拡大だけでは得られない反例族である。[Zhang, *On the linearity of the periods of subtraction games*, Example 2.4(3)](https://zhangshenxing.github.io/publications/Zhang2024tcs%20On%20the%20linearity%20of%20the%20periods%20of%20subtraction%20games.pdf#page=3)

周期部の逆 mex は成り立つ。周期では $+c$ を $-1$ に置き換えられ、$-1,+1,+4$ の値が 6 文字の窓で決まる。窓は $H$、$V$ のうち一つの中にあるか、$H\,H$、$H\,V$、$V\,H$ のいずれかの境界をまたぐ。実際に必要な全窓は $H^2V$ の周期から得られ、16箇所で逆 mex が一致する。[全窓の検査](transient_family.py)・[実行ログ](transient_family.log)

一般に最短の前周期を $t>0$ とし、周期部が逆 mex を満たすとする。$t-1$ からのすべての加算先は周期部にあるので、逆 mex は周期を後方へ延長した値 $G(t-1+p)$ になる。もし $G(t-1)$ と一致すれば周期が一つ早く始まり、$t$ の最短性に反する。従って、**逆 mex が最後に破れるのは必ず $t-1$** である。上の族では最後の破れが $c+5$ で任意に大きくなる。この補題は任意の有限個の正の減算量について成り立つ。周期部そのものに破れがあれば、その山高の剰余類では破れが無限回起きる。

## 加法型の局所偶奇則

$c=a+b$ とし、周期中の零を $Z$ と書く。$w\in Z$ の直前の $a$ 方向の零が $w-da$ とする。$w+b$ は $w$ へ減らせる。$R_i=w+b-ia$ と置くと、$R_{d-1}$ からは $w-da$ に減らせる。$1\le i\le d-2$ では、$R_i$ の減算先のうち $w-ia$ と $w-(i+1)a$ は零でない。従って $R_i\in Z$ と $R_{i+1}\notin Z$ は同値。$d\ge4$ ならこの交代を $i=2$ まで戻して、$w+c-3a\in Z$ と $d$ が偶数であることが同値になる。従って、予想2は循環中の零の再帰だけから成立する。周期で割った剰余のどの代表元から始めても同じ議論が通る。逆 mex の全ニム値、またはパス付き三山 Nim の勝敗をこの証明からは導いていない。[Lean 定理](AdditiveParity.lean)・[依存公理](additive-lean.log)・[相談と確認](../consultation/README.md)

## 再現と次の一手

```sh
python3 -B research-round-18/pass/reverse_mex.py 100
python3 -B research-round-18/pass/transient_family.py
lean research-round-18/pass/AdditiveParity.lean
lean research-round-18/pass/SmallCounterexample.lean
```

[有限探索](reverse_mex.log) は最大手100以下の全161,700組。状態に最大手の長さだけ直近の値を使い、同一状態の再現で周期を保証した。初期値から生じる周期に限ると条件 (a) と周期部の逆 mex の食い違いは見つからなかった。Hexagon 論文が逆方向を否定する際の $(3,4,6)$ の7周期は、実際の山高0で始まるゲームの周期 $000111222$ と異なる。この違いを次に詰めるには、逆 mex を満たし条件 (a) が破れる周期が、終局の初期値から到達可能かを調べる。[周期と初期値を区別した探索コード](reverse_mex.py)・[一般の純周期性の分類](https://arxiv.org/abs/2609.05358)
