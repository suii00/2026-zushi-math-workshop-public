# 問題13　奇数の道で補正後のずれが負に発散する境目

2026年12月26日。[奇数の振動の定理](OddWave.md)で残した $t_0=t_c=\log_\varphi(3/2)$ の場合を証明する。記号は同稿に従う。特に $p$ は奇数、$M=n-p-3$、$d=F_p-M$、$P_n=\Pr(\operatorname{Bin}(M,1/2)\le d)$ である。$\phi$ は標準正規密度とする。

**定理。** $t\to t_c$ なら
$$
       Z_n=\frac{\mathrm{ED}_1/A-n(p+\sigma-P_n/2)}{x^2}
                  \le b+o(1),\qquad b=-5\beta^2/8.
$$
任意の実数 $r\le b$ について、$t\to t_c$ かつ $Z_n\to r$ となる整数列がある。さらに
$$
                 z=\frac{2(d-M/2)}{\sqrt M}
$$
が有界なら $Z_n\to-\infty$ である。

全ての有限極限を作るため、前稿の $\ell_*(n)=2x-2\log_2 x+2\log_2 e-1$ の小数部分 $\theta$ を使う。任意の固定した $\theta_0\in(0,1)$ について、$\theta\to\theta_0$ かつ
$$
             z>0,\qquad \sqrt M\,\phi(z)/x\to v\in(0,\infty)
$$
なら
$$
       \boxed{Z_n\to b-2(1+\tau)v,\qquad
              H_2(\tau)=1-\theta_0/2,\quad 0<\tau<1/2.}          \tag{1}
$$
次数の閾値が $w$ だけ上がる効果と、入口を入れ替えた後の最小交差数の効果が残る。

[続稿第5節](OddSide.md)では負の $z$ も同じ密度の条件で扱える。採用確率が零に近付くため、接続先の個数を固定して比較する。

## 1　採用条件を課した後の次数の個数

前稿 (3) を使う。
$$
            Z_n=b-\beta\frac{\langle\kappa\rangle}{2x}
                      -\frac{\langle B\rangle-MP_n}{2x^2}+o(1).
$$
$Q$ と $C$ を独立一様に選び、$\mathcal E$ を前稿の採用条件とする。$\langle\,\cdot\,\rangle$ は $\mathcal E$ の下での平均に替えてよい。$q\notin K$ に対する次数の条件は $\deg_R q\le d+1+w+a'_q$ である。
$$
           D_k(Q)=\#\{q\in Q:\deg_Q q\le k\}
$$
と置く。$\deg_R q=\deg_Q q+[q\in C]$ であるから $B\ge D_{d+w}(Q)-\kappa$。

**補題。** $t\to t_c$ かつ $z\ge-4\sqrt{\ln n}$ とする。このとき一様に、任意の整数 $k$ で
$$
      \langle D_k(Q)\rangle
         = M\Pr(\operatorname{Bin}(M-1,1/2)\le k)+O(x^{3/2}).        \tag{2}
$$

**証明。** $Q$ を固定して $f(Q)=\Pr_C(\mathcal E\mid Q)$ と置く。まず
$$
            \mathbb E_Q\big[(f(Q)/P_n-1)^2\big]=O(x^3/n)              \tag{3}
$$
を示す。$P_n$ は多項式の逆数以上である。実際 $z\ge0$ なら半分以上、負のときは[正規分布の比較](Critical.md)第2節による。$0\le h\le1+20x$ に対して
$$
            \frac{\Pr(d<|C|\le d+h)}{P_n}=O(x^{3/2}/\sqrt n).
$$
$z\ge0$ なら最大一点確率でよい。負なら同稿の局所評価、及び $\Phi(z)\ge \mathrm{const}\cdot\phi(z)/(1+|z|)$ による。

$Q$ の独立数 $w$ は、$\lambda_{w+1}\le C_1x,\ w=2x-2y+O(1)$ を除外確率 $O(n^{-40})$ で課せる。ここでは $C_1$ と上の定数を十分大きく取り直した。$z\ge-4\sqrt{\ln n}$ では上の正規分布の比較から $P_n\ge n^{-10}$ としてよいので例外の (3) への寄与は無視できる。この範囲で $f$ は $\Pr(|C|\le d+1+20x)$ 以下であり、下からは $\Pr(|C|\le d)$ から $c<2$、$c>0.52M$ 及び回避集合がある場合を除けばよい。$|c-M/2|>\sqrt n\,x$ は一様に $2^{-\Omega(x^2)}$ の誤差である。

$Y_w(Q)$ を大きさ $w$ の独立集合の個数とする。残る各 $c$ において、$C$ が少なくとも一つの最大独立集合を避ける確率は
$$
                 \min(1,2^{1-w}Y_w(Q))
$$
以下である。実際、固定した集合に対し $(1-c/M)^w\le 2^{1-w}$。これに各 $c\le d$ の二項確率を掛けて足し、$P_n$ で割っても同じ上界が使える。この上界の二乗の期待値は、一次の期待値で抑えて
$$
        \le \sum_w 2^{1-w}\lambda_w
              =\sum_w \frac{2(w+1)}{M-w}\lambda_{w+1}
              =O(x^2/n),
$$
ただし和は上で残した有限個の $w$ のみ。これで (3) が従う。

一様な $Q$ では $\operatorname{Var}D_k=O(M)$ である。異なる二点の次数は二点間の辺を与えれば独立だから、二つの指示数の共分散は $\Pr(\operatorname{Bin}(M-2,1/2)=k)^2/4=O(1/M)$。従って (3) と Cauchy の不等式から
$$
    |\langle D_k\rangle-\mathbb E_Q D_k|
       =\frac{|\operatorname{Cov}_Q(D_k,f/P_n)|}{\mathbb E_Q(f/P_n)}
       =O(x^{3/2})
$$
となる。これで補題を得た。[二端点のみを使う別証明](CountVariance.md)では、有限の不等式を Lean で証明した。$\square$

$k=d$ で (2) の右辺の主項は $MP_n$ 以上。$\kappa=O(x)$ と $B\ge D_d-\kappa$ から目的の上界が従う。$z<-4\sqrt{\ln n}$ なら二項分布の指数集中から $MP_n\le M e^{-z^2/2}=o(1)$ なので上界には $B\ge0$ だけでよい。さらに $z$ が有界なら $w\ge\lfloor x\rfloor$ を適用できる。前稿 (5) での除外は $B\le M$ を掛けてもよい。(2) を $k=d+\lfloor x\rfloor$ に使うと、この区間の二項分布の各一点確率は正の定数倍の $1/\sqrt M$ 以上なので、$\langle B\rangle-MP_n$ は正の定数倍の $x\sqrt M$ 以上となる。従って $Z_n\to-\infty$ である。

## 2　次数の小区間での最小交差数

(1) の仮定を置く。$z\to+\infty$ かつ $z=O(\sqrt{\ln n})$ なので、(3) から $\Pr(\mathcal E)\to1$。$k=\lfloor\ell_*(n)\rfloor$ とすれば
$$
         \lambda_k=n^{\theta_0+o(1)},\qquad
         \lambda_{k+1}=n^{\theta_0-1+o(1)}.
$$
一様な $Q$ で $\alpha(Q)=k$ となり、その全最大独立集合の共通部分が空になる確率は 1 に近付く。実際、$k+1$ 点独立集合は第一モーメントで除き、各点を避ける $k$ 点独立集合があることを[前稿第3節](OddWave.md)の評価で示せる。従って採用条件を課しても $\langle\kappa\rangle=o(x)$ となる。

点 $q$ を固定し、整数 $j$ を $1\le j\le1+20x$ の範囲で取る。$\deg_Q q=d+j$ で条件付ける。以下の主張は $j$ に一様である。この時点では採用条件 $\mathcal E$ をまだ課さない。$q$ の $Q$ 内での隣点そのものを固定しても、$Q-q$ は一様であり、$R-q$ はそれに $u$ を加えた一様な $M$ 点グラフである。$q\in C$ かどうかはこのグラフと独立である。

**独立数。** $\alpha(Q-q)=k$、$\alpha(R-q)=k$ はともに確率 $1-o(1)$ で成立する。点数を一つ減らしても上の $\lambda$ の二つの評価が変わらない。さらに $q$ を含む $k+1$ 点独立集合の期待個数は $\binom{M-1-d-j}{k}2^{-\binom k2}\le(1+o(1))2^{-k}\lambda_k=o(1)$。従って $w=k,\ q\notin K$ となる。

**採用確率。** $\Pr(\mathcal E\mid\deg_Q q=d+j)\to1$。実際、$C$ は独立一様なので $2\le c\le d$ は確率 $1-o(1)$ である。$\alpha(R-q)=k$ なら $Q-q$ の $k$ 点集合のうち $C$ を避ける独立集合はない。$q$ を含む $k$ 点独立集合が $C$ を避ける確率は和の上界で
$$
       2^{-k}\binom{M-1-d-j}{k-1}2^{-\binom{k-1}2}
                  \le (1+o(1))2^{1-2k}\lambda_{k-1}=o(1).
$$
ここで $\lambda_{k-1}=n^{1+\theta_0+o(1)}$ である。

**最小交差数。** $R-q$ の最大独立集合による $N_R(q)$ との最小交差数 $a'_q$ は $a'_q/k\to\tau$ を確率収束の意味で満たす。実際、$q\in C$ かどうかも固定すれば、$N_R(q)$ は固定された $(1/2+o(1))M$ 点集合である。交差数が $i$ の $k$ 点独立集合の期待個数は[前稿 (8)](OddWave.md)と同じく
$$
            n^{\theta_0-2(1-H_2(i/k))+o(1)}
$$
となる。$i/k\le\tau-\varepsilon$ の候補は総和しても $o(1)$。一方、$\tau$ と $\min(\tau+\varepsilon,1/2)$ の中間に交差率が近付く整数を選ぶと、その期待個数は $n$ の正のべき以上になる。大きい独立集合がない下でその候補群全てが失敗する確率は[相対近似の (*)](Relative.md)の積から $o(1)$ である。

採用条件の下で $B$ に数える点は、次数が $d$ 以下なら $K$ の点を除く全てである。次数が $d+j$ のときは、$q\notin K$ かつ
$$
                 j\le 1+w+a'_q-[q\in C]
$$
を満たすものを数える。$Q$ での次数が $d+1+20x$ を超える点は数えない。$1\le j\le1+20x$ の範囲で、$j/x\le2(1+\tau)-\varepsilon$ なら条件を満たして採用される確率は、次数を固定した下で $1-o(1)$、$j/x\ge2(1+\tau)+\varepsilon$ なら $o(1)$ である。一方、[正規分布の比較](Critical.md)によりこの範囲で一様に
$$
      \Pr(\deg_Q q=d+j)=(1+o(1))\,2\phi(z)/\sqrt M .
$$
全ての点と $j$ について足し、$\Pr(\mathcal E)$ で割り、$\varepsilon$ を零に近付ける。$K$ による誤差は $O(x)$ だから
$$
             \langle B\rangle-\langle D_d\rangle
                   =(4(1+\tau)v+o(1))x^2 .
$$
(2) から $\langle D_d\rangle-MP_n=O(x^{3/2})$ である。実際、試行回数が一つ少ない分の差は $M\Pr(\operatorname{Bin}(M-1,1/2)=d)/2=O(x)$。これで (1) を得た。

## 3　整数列

大きい奇数 $p$ で $m_0=2F_p/3$、$n_0$ を $m_0+p+3$ に最も近い整数とする。$t(n_0)\to t_c$ だから[前稿第5節](OddWave.md)の一様分布により、任意の $\theta_0\in(0,1)$ に対し $\theta(n_0)\to\theta_0$ の部分列を取れる。$v>0$ に対し
$$
       z_0=\sqrt{\ln m_0-2\ln(\log_2 m_0)-2\ln(v\sqrt{2\pi})}
$$
とし、$M$ を $m_0-z_0\sqrt{m_0}/3$ に最も近い整数、$n=M+p+3$ とする。[正規分布の比較](Critical.md)と同じく $z=z_0+O((1+z_0^2)/\sqrt{m_0})$ である。従って $\sqrt M\phi(z)/x\to v$ であり、$n/n_0\to1$ なので $t\to t_c$、$\theta\to\theta_0$ は保たれる。(1) から $b$ より小さい全ての実数を実現できる。$v$ を零へ近付けて対角列を取れば $b$ も実現する。これで定理を証明した。$\square$

## 4　検算と限界

[検査器](check_odd_window.py)を[前稿の検査器](check_odd_wave.py)と同じディレクトリで実行する。Python 3.12 の標準ライブラリのみを使う。

~~~sh
python3.12 -B check_odd_window.py
~~~

3〜5 点の全標識付き $Q$ と全ての $C$ で、$q$ を一点固定し、$(N_R(q),R-q)$ への変換が一対一であることを確かめた。$D_k$ の分散の恒等式、採用確率のずれを使った Cauchy の不等式、各点の次数による $B$ への寄与の上下界を整数で確認した。小さい $M$ では $c$ 自体の上下限を設けず、$a_0\ge1,\ c\le d+1+w+a_0$ を採用条件とした。$M=5$ で 32,768 通りの符号、194,387 件の閾値の検査、55 件の共分散の検査であった。

別に $v=1/\sqrt{2\pi}$ とした第3節の丸めを十進 110 桁の演算で検査した。$\theta$ が $1/2$ に近い例として $p=43,73,115,207$ を選んだ。$\sqrt M\exp(-z^2/2)/x-1$ の絶対値は順に約 $4.32\cdot10^{-4},1.30\cdot10^{-6},7.87\cdot10^{-11},6.27\cdot10^{-20}$。端数の一様分布や次数の漸近確率の証明は一般部による。

一般部は AI による手証明である。臨界点で $z$ と端数の双方を指定したときの全ての極限、先行研究との照合、人による査読、Lean 形式化は未了である。
