# 問題13　根の最悪比と一穴の反復問題は同じ値を持つ

2026年12月28日。[根付き盤の手数の変分式](Slope.md)を、根操作を一切使わない原問に移す。鍵は[一穴で同じ盤を繰り返す定理](RepeatedArms.md)の二つの双対変数を、外側の道の最初の二点の重みにすることである。道を十分延ばせば、価格が負の操作を含んでも、実際の手順に対する下界になる。

## 1　結論

盤は有限単純無向連結とする。$H$ の点数を $n$、独立数を $\alpha$、$\tau=n-\alpha$ とする。指定根 $y$ での手数 $m(H,y)$ は、満杯から独立な配置まで、通常の跳躍と根操作 D、U、L を一手ずつ、C を零手として数えた最小値である。$d(H,y)=m(H,y)-\tau$ とし
$$
       \rho=\sup_{H,y}\frac{d(H,y)}n=\frac1\gamma .
$$
空でない $P\subseteq V(H)$ に対して、[前稿](RepeatedArms.md)で定めた一腕の損失を $\lambda(H,P)$ とする。$G_s(H,P)$ は同じ $H$ を $s$ 個用意し、新しい一点 $x$ と各コピーの $P$ の全点を結んだ盤である。

**定理（一般証明）。**
$$
 \boxed{\displaystyle
  \rho=\sup_{H,y}\frac{\lambda(H,\{y\})-\tau}n
       =\sup_{H,P}\lim_{s\to\infty}
          \frac{\alpha(G_s(H,P))-F(G_s(H,P))}{sn+1}.}                  \tag{1}
$$
最後の式で $F$ を任意の指定穴の $F_h$ にしてもよく、接続点は一つでもよい。木に限った同じ主張も成り立つ。木では $H$ を木、$P$ を一点に限る。

従って、盤を木に限らない一般の場合について、次のいずれからも他の全てが従う。

1. $\gamma=5$、すなわち任意の盤と指定根について $5d\le n$。
2. 任意の $H,y$ で、満杯から独立な配置に至る局所手順のうち**三つ以下**を確率的に混ぜると、平均終局数 $\bar g$ と各手の平均使用回数について
   $$
      \bar g\ge\alpha-n/5,\qquad
      \bar C\le\bar D,\qquad \bar C+\bar D+2\bar L\le2\bar U
   $$
   を同時に満たせる。外部の四操作は $y$ で使う。平均は構成のための量で、対戦者の手はない。
3. 任意の $H,P$ について、一穴から $G_s(H,P)$ で残せる駒数は $s(\alpha-n/5)-O_{H,P}(1)$ 以上である。
4. 任意の $H,y$ と非負の二価格 $\eta,\theta$ に対し、第2節の費用で局所手順の最少費用が $\tau+n/5$ 以下になる。

一穴での**反復族の極限**についての同値である。各有限盤での $\alpha-F\le n/5$ や原問の半分予想 $2F\ge\alpha$ と同値とは言っていない。$\gamma\le5$ は[五点の盤](TreeCost.md)から分かるが、逆向きの一般不等式は未解決である。

## 2　価格を固定して道を作る

局所の手には次の価格を付け、その合計の最小値を $\ell(\eta,\theta)$ とする。

|通常の跳躍|C|D|U|L|
|---:|---:|---:|---:|---:|
|$1$|$\eta+\theta-1$|$1-\eta+\theta$|$2-2\theta$|$2\theta$|

[前稿第5節](RepeatedArms.md#5二つの価格と三種類が必要な例)から $\lambda=\max_{\eta,\theta\ge0}\ell(\eta,\theta)$ である。$(1/2,1/2)$ での費用は元の手数であり、
$$
                   m(H,y)\le\lambda(H,\{y\})
$$
が従う。例えば三点道の中央なら $m=1,\lambda=4/3$ で、個別には一致しない。

$\eta+\theta>0$ とする。$G_s(H,P)$ の中心 $x=v_0$ から道 $v_0,v_1,\ldots,v_t$ を出し、$v_t$ を指定根とする盤を $T_s$ と書く。次の条件の数列を作る。
$$
 \begin{gathered}
 u_0=2\theta,\quad u_1=\eta+\theta,\quad u_{t-1}=u_t=1,\\
 u_i+u_{i+1}\ge u_{i+2},\qquad
 u_{i+2}+u_{i+1}\ge u_i\qquad(0\le i\le t-2).                  \tag{2}
 \end{gathered}
$$
まず $u_2=u_1$ とする。$u_0\le2u_1$ なので両不等式が成り立つ。以後同じ数を二個ずつ書き、前の値が 1 より大きければ半分、小さければ二倍にし、1 をまたぐときは 1 にする。$u_1$ 以降で隣り合う値の比は $1/2$ から 2 までなので (2) を満たし、有限回で終わる。$t\ge2$ とし、末尾には 1 を何個追加してもよい。

## 3　手順の長さに依存しない転送

**補題。** $h_i=1-u_i$、$K=\sum_{i=0}^t\max(0,-h_i)$ とすると全ての $s\ge1$ で
$$
                   m(T_s,v_t)\ \ge\ s\ell(\eta,\theta)-K .              \tag{3}
$$

**証明。** 道の占有点の $h_i$ の和を $W$ とする。各手を腕に射影した費用は、元の手数に $W$ の増分を加えた値以下になる。$a,b$ を腕の点、$a,a'$ を接続点として場合を尽くす。

|実際の手|局所費用|手数 $+\Delta W$|
|---|---:|---:|
|腕の内部|$1$|$1$|
|$(b,a,x)$|$2-2\theta$|$1+h_0=2-2\theta$|
|$(x,a,b)$|$2\theta$|$1-h_0=2\theta$|
|$(a,x,a')$|$D+C=2\theta$|$1-h_0=2\theta$|
|$(a,x,v_1)$|$1-\eta+\theta$|$1-h_0+h_1=1-\eta+\theta$|
|$(v_1,x,a)$|$\eta+\theta-1$|$1-h_0-h_1=\eta+3\theta-1$|
|道内 $v_i,v_j,v_k$|$0$|$1-h_i-h_j+h_k=u_i+u_j-u_k\ge0$|
|指定根での操作|$0$|元の手数|

二つの腕の間の手は D と C に分ける。同じ腕の異なる接続点でも合法である。最後の行では $v_t,v_{t-1}$ の重みがともに零である。全ての局所の手順は満杯に始まり独立な終点を持つから合計は $s\ell$ 以上。道が最初満杯であるため $W$ の総増分は高々 $K$。これで (3) が従う。$\square$

**固定した腕での一致。** $\lambda>\tau$ なら最適価格は原点ではない。実際、任意の最大独立集合に到達できるから原点での最少費用は $\tau$ である。到達性は[深い点から順に空ける方法](ColorCost.md#2一般の上界)による。このとき (2) の道を固定するだけで
$$
                          m(T_s,v_t)=s\lambda+O(1)                    \tag{4}
$$
である。下界は (3)。上界は初手 D で $v_t$ だけに穴を作り、通常手だけを使えばよい。[前稿の定理](RepeatedArms.md)は固定の道を含み初期穴の指定を許すので、必要手数は全点数から $F_{v_t}$ を引いた数以下である。

## 4　変分式と有限の反例への変換

$\alpha(T_s)\ge s\alpha$、点数は $sn+t+1$ なので、(3) から
$$
       d(T_s,v_t)\ge s(\ell-\tau)-K-t-1.                              \tag{5}
$$
$s\to\infty$ とすれば $\rho\ge(\ell-\tau)/n$。価格が原点なら右辺は零でよい。最適価格を取って、逆向きは第2節の $m\le\lambda$ により従う。$\alpha(G_s)$ は $s\alpha$ または $s\alpha+1$ であり、[前稿](RepeatedArms.md)により (1) を得る。接続点が一つなら $H$ が木のとき $T_s$ も木になる。第1節の四条件は (1)、(3)、前稿の主双対の表示の帰結である。$\square$

従って一枚の $H$ で $m(H,y)$ の検査に合格していても、価格を替えて $\ell>\tau+n/5$ が出れば反例の発見になる。その場合は
$$
              s\bigl(5(\ell-\tau)-n\bigr)>5K+6(t+1)
$$
を満たす全ての $s$ で $5d(T_s,v_t)>|T_s|$。独立に $\gamma\le n/(\ell-\tau)<5$ を得る。

反例を作る場合に道を長く取る必要はない。$n\ge2$ で、最適価格では D 始まりと U 始まりの手順を半々にする[前稿の評価](RepeatedArms.md#2収支と必要性)から $\eta+\theta\le2n$。また最大独立集合まで同じ配置を二度訪れない手順は長さが $2^n-1$ 以下なので、
$$
        \ell\le\tau+2(2^n-1)(\eta+\theta).
$$
よって $\ell>\tau+n/5$ となる最適価格なら $\eta+\theta>n/(10\cdot2^n)$。初めの二個の後、高々 $n+4$ 組の半減または倍増でよい。従って $t\le2n+10$ で足りる。

## 5　検証と限界

[Lean](EdgeLoss/PriceTransfer.lean) では価格、重み、費用に有理数を使う。有限有理線形計画の最適価格も有理数で選べる。`Certificate.change` と `jump` は、腕の局所費用を証明する関数を仮定して表の全跳躍を扱う。`bound` は指定根の四操作まで含む [StrictThird.Play](EdgeLoss/StrictThird.lean) で手順全体に拡張する。仮定の `cost` には、現在の各腕の配置への最小局所費用の総和を使える。各配置に到達でき、閉路費用は非負なのでこれは有限で、手を一つ足すだけで各局所不等式を満たす。`A` は全腕の点の合併。道はその外にあり、`h` は腕で零。価格から数列を作る手続、最短路の存在、線形計画の双対性、極限は手証明である。

[検算](check_price_transfer.py)では 2〜7 点、閉路階数三以下の連結盤で各一点または全点を接続点にする。同型な接続点を含む。二つの量を配置ごとに保持する計算から価格を求め、ビットによる別の遷移生成と整数の最短路で値を照合した。小さい道付きの盤も [0–1 最短路](check_move_to_leaf.py)で直接解いた。後者には負の一手の価格が出る指定を含む三種類の価格指定も含む。

このディレクトリで Python 3.12 と固定した Lean を使う。

~~~sh
python3.12 -B check_price_transfer.py
lake --fail-level=warning build
lake env lean -DwarningAsError=true EdgeLoss.lean | diff -u axioms.log -
lake env leanchecker --verbose EdgeLoss.PriceTransfer
~~~

~~~text
arms [('all', 2307), ('gain', 1730), ('strict', 459), ('tight', 1)] longest 8 tails 58
~~~

gain は一点接続で $m<\lambda$ となる入力、strict は $\lambda>\tau$ の入力。$5(\lambda-\tau)=n$ は四角形に葉一枚を付けてその葉を選ぶ一例。反例はこの範囲ではなかった。longest は strict で作った道の最大長、tails は (3) の直接検算数である。

[Beeler–Rodriguez 第5節](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8)、[REGS](https://dwest.web.illinois.edu/regs/foolsol.html) と [グラフ上の pagoda 関数](https://www.sciencedirect.com/science/article/pii/S0166218X24003007)を参照。頂点に重みを付けて跳躍の変化を測ること自体は既知である。Fool’s solitaire、repeated graph、rooted product、linear programming でも調べた。二つの価格を道に移す方法と (1) の新規性は未確認。AI による研究と検証で、人の独立査読は未了。
