# 問題13　次数の条件を満たす点数と盤の選び方

2026年12月26日。[奇数長の臨界位相](OddWindow.md)第1節 (2) の別証明。グラフの各辺の有無を使って判定するのは、その両端の二点だけである。この事実から、次数の同時分布を計算せずに同じ精度が得られる。[二因子の積評価](EdgeLoss/ReadTwo.lean)と同様に、ビットを一つずつ平均する。

## 1　有限の不等式

有限集合 $V$ 上に、異なる二点を両端とする辺の候補を有限個置く。各候補は独立に確率 $1/2$ で採用する。各 $i\in V$ の値 $f_i\in[0,1]$ は $i$ に接する候補の結果だけで決める。$D=\sum_i f_i$、$M=|V|$ とする。$r$ は全候補の結果を使ってよい実数値で、$\mathbb E r>0$ とする。すると
$$
 \operatorname{Var} D\le M/2,\qquad
 \left(\frac{\mathbb E[Dr]}{\mathbb E r}-\mathbb E D\right)^2
 \le\frac{M\,\mathbb E[(r-1)^2]}{2(\mathbb E r)^2}.             \tag{1}
$$

**証明。** $g_i=f_i-\mathbb E f_i$ と置き、実ベクトル $a$ について
$$
 Q(a)=\left(\sum_i a_i\right)^2-2\sum_i a_i^2
$$
とする。非零成分が二つ以下なら $Q(a)\le0$。一辺のビットだけを変えたときの二つの $g$ の値を $a,b$ とすれば、違い得るのは両端だけなので
$$
 \tfrac12(Q(a)+Q(b))=Q((a+b)/2)+Q(a-b)/4\le Q((a+b)/2).
$$
従って一辺を平均した新しいベクトルを使うと $\mathbb E Q(g)$ は減らない。各点で残る依存はなお接する辺だけであり、各成分の平均も零のままである。全辺を平均すれば零ベクトルになるので $\mathbb E Q(g)\le0$ である。ゆえに
$$
 \operatorname{Var} D\le 2\sum_i \operatorname{Var} f_i
 \le 2\sum_i(\mathbb E f_i)(1-\mathbb E f_i)\le M/2 .
$$
二点に一本だけ候補があり、両方がそのビットを値とすると等号である。後半は $\mathbb E[Dr]-\mathbb E D\,\mathbb E r=\mathbb E[(D-\mathbb E D)(r-1)]$ に Cauchy の不等式を使う。$\square$

## 2　奇数長への適用

前稿の遠端 $Q$ は全ての対が辺の候補である。ここでは $Q$ をグラフの記号に戻す。$f_i$ を次数 $k$ 以下の指示数とすれば $D=D_k$ である。前稿の採用条件 $\mathcal E$ に対して
$$
                 r(Q)=\Pr_C(\mathcal E\mid Q)/P_n
$$
を使えば、(1) の左の平均 $\mathbb E[Dr]/\mathbb E r$ は採用後の平均となる。$z\ge-4\sqrt{\ln n}$ のとき、前稿 (3) より $\mathbb E[(r-1)^2]=O(x^3/n)$。従って $\mathbb E r=1+o(1)$ であり、平均の差は $O(x^{3/2})$ で済む。各点の次数は $M-1$ 回の二項分布なので前稿 (2) が従う。

## 3　検証

[Lean](EdgeLoss/CountVariance.lean) の名前空間 `EdgeLoss.ReadTwo` で、`variance` は (1) 前半、`selected` は後半、`selected_low` は次数の判定に対する後半を証明する。`mean_average` は公平な一ビットを先に平均しても全体の平均が同じであることを与える。これは [ReadTwo.lean](EdgeLoss/ReadTwo.lean) の既存の補題を公開して使った。

~~~sh
lake --fail-level=warning build EdgeLoss.CountVariance
python3.12 -B check_odd_window.py
~~~

[ビルド・公理検査と再生](README.md)も参照。Lean は実数値の有限平均を定義し、非負性の条件は $f_i$ の範囲と $\mathbb E r>0$ のみを使う。第2節で採用後の分布をこの重みに書くこと、一点の次数分布、前稿 (3) と漸近評価は手証明である。[小盤検査](check_odd_window.py)は 3〜5 点で次数別の個数の分散の等式を照合し、採用に相当する重みについて共分散を検査する。全体は AI による研究であり、人による査読は未了である。一般の確率不等式の新規性は主張しない。[相対エントロピーによる別の評価](PriorWave.md)と既知の積評価との関係も参照。
