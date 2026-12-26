# 問題13　全域部分グラフで費用を比べ、最適な頭部に必要な閉路を数える

2026年12月26日。[閉路を断つ点数の下界](FeedbackSlope.md)で幅の対数に比例していた誤差を定数にする。余分な辺の衝突を直すとき、頭部に入れた手数や道からの供給を別々に見積もる必要はない。道と遠端を含む盤の終点で直せば、減った駒数をそのまま損失幅に振り替えられる。

## 1　全域部分グラフとの比較

有限単純連結グラフ $B$ とその連結な全域部分グラフ $S$ に同じ根 $e$ を指定する。省いた辺 $E(B)\setminus E(S)$ の全てを覆う頂点集合を一つ取り、大きさを $s$ とする。頭部 $A=B,S$ について
$$
 \alpha_0(A)=\alpha(A),\qquad \alpha_1(A)=\alpha(A-e),\qquad
 \delta_i=\alpha_i(S)-\alpha_i(B),\qquad \delta=\min(\delta_0,\delta_1)
$$
と置く。$S$ の独立集合から被覆点を除けば $B$ でも独立なので $0\le\delta_i\le s$ である。

損失幅を $k\ge1$ とし、[道の有効長の偶奇 $i$ と許す不足数 $k-1$ に対応する極限費用](FinitePrice.md)を $\Lambda_{B,i,k-1}$ と書く。$\varphi=(1+\sqrt5)/2$ として、正規化費用は $T_k(B)=\varphi^{3-|B|}\max_i\Lambda_{B,i,k-1}$ である。

**定理 1。** $j_i=k-2s+\delta_i$ とすると
$$
 \boxed{\Lambda_{B,i,k-1}\le\Lambda_{S,i,j_i-1}\quad(j_i\ge1).} \tag{1}
$$
従って $j=k-2s+\delta\ge1$ なら $T_k(B)\le T_j(S)$ である。実際、$j\le j_i$ で費用は許す不足数について非増加、正規化の因子も両者で等しい。

**証明。** まず通常の一穴のゲームで、同じ点集合の連結盤 $H\subseteq G$ を取る。$G$ のうち $H$ にない辺が $s$ 点で覆われているとする。同じ初期穴 $h$ から独立な終点に残せる最大数を $F_h$ とすると、
$$
 F_h(G)\ge F_h(H)-2s. \tag{2}
$$
$H$ での跳躍は全て $G$ で合法であり、終点には[衝突を直す手](Feedback.md)が使える。すなわち駒のある辺 $ab$ で $a$ が被覆点なら、$b$ の $H$ での隣点 $c$ は空で、$(a,b,c)$ と跳べる。さらに $c$ に隣接する駒 $u$ があれば $(u,c,b)$ と跳ぶ。前者だけなら新たな衝突はなく、二手なら最初の占有から $a,u$ を除いた形となる。いずれも $H$ での独立性を保ち、残る衝突は $a$ 以外の被覆点で覆える。これで (2) が従う。穴を選べる $F=\max_h F_h$ にも同じ比較が成り立つ。

各 $A=B,S$ の根から $\ell$ 点の道を延ばし、末端を遠端の完全グラフ $K_M$ の二点に結んだ盤を $G_A$ とする。$M\ge3$ なら遠端で接点を避けて一点を取れる。$\ell\bmod2=i$ とすると
$$
 \alpha(G_A)=\alpha_i(A)+\lceil\ell/2\rceil+1.
$$
偶数長なら根を取っても道で $\ell/2$ 点取れる。奇数長で根を取ると道で一点失うので、根を避ける最適解がある。従って $\alpha(G_S)-\alpha(G_B)=\delta_i$ であり、(2) から
$$
 F(G_S)\ge\alpha(G_S)-(j_i-1)
 \quad\Longrightarrow\quad F(G_B)\ge\alpha(G_B)-(k-1).
$$

(1) に反するとすれば、右辺の費用より大きく左辺の費用より小さい正数 $\mu$ を取る。偶奇 $i$ を保って $\ell\to\infty$ とし、フィボナッチ数 $F_{\ell+3}$ に対し $M$ を $\mu F_{\ell+3}-2$ に最も近い整数とする。十分大きい盤では完全グラフは[極限費用の定理](FinitePrice.md)の条件を満たし、接点数は二、有効長は $\ell$、$(M+2)/F_{\ell+3}\to\mu$ である。従って上の含意の前件が真、後件が偽となり矛盾する。閾値ちょうどでの挙動は使わない。$\square$

## 2　最適な頭部では何点を除けば森になるか

$S$ がサボテン、すなわち各辺が高々一つの単純閉路にしか入らないとする。閉路数を $\beta=|E(S)|-|S|+1$ とする。$j\ge2$ なら (1) と[サボテンの費用の上界](CactusPrice.md)から
$$
 \begin{aligned}
 p&=\max\{5j,(31j-2\beta)/6\},\\
 -\log_\varphi T_k(B)&\ge\lceil p\rceil-4-\log_\varphi(9+9\varphi)
                         >\lceil p\rceil-11 . \tag{3}
 \end{aligned}
$$
費用零なら左辺は $+\infty$ と読む。

**定理 2。** $k\ge2$ とし、制限なしの[最大費用](HeadBound.md) $\Theta_k$ を達成する任意の頭部 $B$ に対し、上の全ての $S$ と被覆で
$$
 \boxed{62s+2\beta-31\delta\ge k-c_k,\qquad
 c_k=\begin{cases}
  54 & (k\text{ が偶数、または }k\ge11),\\
  60 & (\text{その他})
 \end{cases}} \tag{4}
$$
が成り立つ。特に $B$ を森にするのに必要な最少削除点数 $\tau(B)$ について
$$
 \boxed{\tau(B)\ge\left\lceil (k-54)/62\right\rceil.} \tag{5}
$$

**証明。** $j\le1$ なら $2s-\delta\ge k-1$ で (4) は従う。$j\ge2$ なら [二本の枝の構成](EvenFans.md)から、第一の場合 $-\log_\varphi\Theta_k\le5k-1$ である。(3) と合わせて $\lceil p\rceil<5k+10$、すなわち $p\le5k+9$。第二の場合も[木を混ぜた構成](MixedFans.md)から $-\log_\varphi\Theta_k\le5k$ なので $p\le5k+10$ である。いずれも $31j-2\beta\le30k+c_k$ で、(4) を得る。

$B-Z$ の各成分がサボテンなら、そこに $Z$ の各点を孤立点として戻し、異なる成分を結ぶ辺だけを足して連結な $S$ を得る。閉路数は $B-Z$ の各成分の閉路数の和で、省いた辺は $Z$ で覆われる。特に $B-Z$ が森なら $\beta=0$ である。最小の $Z$ と $\delta\ge0$ を使えば (5) を得る。$k<11$ では (5) は自明である。$\square$

同じ選び方で、$\tau(B)\le a$ に限った最大費用の[指数](FeedbackSlope.md)は、$k-2a\ge2$ なら
$$
 D_{k,a}\ge\left\lceil\frac{31(k-2a)}6\right\rceil-4-\log_\varphi(9+9\varphi).
$$
このため $a$ を固定した場合、[木だけの上界](CactusPrice.md)と合わせ $D_{k,a}=31k/6+O_a(1)$ が従う。$a$ が幅に比例する場合の最適係数や、(5) の定数の最適性は未決である。

## 3　照合

[検算](check_spanning_price.py)は Python 3.12 の標準ライブラリを使う。入力はない。

~~~sh
python3.12 -B check_spanning_price.py
~~~

~~~text
{'phases': 7614, 'connected': 772, 'repairs': 238842, 'two moves at one vertex': 3854, 'pairs': 19755, 'holes': 98553}
integer comparisons through k=200
~~~

五点までのラベル付き連結盤について連結な全域部分グラフとの全組を取り、各初期穴からの全到達集合で (2) を、各独立集合からの跳躍で修復を確かめる。長さ一と二の道と遠端の三角形を付けた独立数、$k\le200$ での整数化の境目も照合する。この検算は極限の証明には使わず、極限費用の定理自体を再検証するものでもない。問題13からの派生結果で、AI を用いた証明である。Lean 形式化、人による査読と先行研究の照合は未了である。
