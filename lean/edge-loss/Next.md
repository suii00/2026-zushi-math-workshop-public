# 黄金比の次の項を調べる

2026年12月25日。問題13の派生問題。[第21巡の原稿](../../research-round-21/solitaire/README.md)の定理1・2と[形式証明](README.md)に続く研究ノート。非同型グラフを一様に数え、削除前後とも連結な場合を扱う。原典は Beeler–Rodriguez [§5, p.479](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8) の (i), (ii)。以下は AI による研究・検証で、初出と人による査読は未確認。

主な進展は、[一駒でも損失のある盤に限ったときの、大きな損失の頻度](#実際の最大損失まで一つの式で数える)。その後、[一駒の省略](Omit.md)により、損失を生む盤では、最悪の辺を消してもほとんど常に一駒しか減らないことが分かった。[道の先端への到達条件](Delivery.md)は別の補助問題として扱う。

## 出発点

$\varphi=(1+\sqrt5)/2$、$L=\log_\varphi n$ とする。一辺の削除で終局に残せる最大駒数が $k$ 以上減る連結盤の同型類を $\mathrm{ED}_k(n)$、全ての盤の同型類を $i(n)$ と書く。固定した正整数 $k$ に対し

$$
R_k(n)=L+\frac1n\log_2\frac{\mathrm{ED}_k(n)}{i(n)}
$$

が有界であることと、損失例の典型的な道の長さが $L+O_k(1)$ であることが既知の出発点。その後、[一駒以上での剰余の振動](Oscillation.md)を示した。固定 $k\ge2$ の収束・非収束は未解決である。第21巡の §6 にある非連結の場合、ワークショップの原問の一般下界は対象外。

## 分母の誤差を消す

[SharpCount.lean](EdgeLoss/SharpCount.lean) の `sharp_count` と [Entropy.lean](EdgeLoss/Entropy.lean) の `class_bits` は、十分大きな n に対し

$$
0\le \log_2(i(n)n!)-\binom n2 \le 10(\log_2 n)^2
$$

を与える。$d=2(\lfloor\log_2 n\rfloor+1)$ 個の頂点を区別し、残る $m=n-d$ 個は区別した点への近傍で並べる。近傍の多重集合は $\binom{2^d+m-1}{m}$ 通り。ここで $m!$ を残して評価すると、重複に伴う倍率は $(1+m/2^d)^m\le e$、区別した点の代償は $n!/m!\le n^d$ で済む。既知の非同型数の漸近同値より弱いが、この尺度には十分である。

[`remainder_lower`](EdgeLoss/SharpCount.lean) により、N 頂点の標識付きグラフの半数以上を、相異なる n 頂点の標識付き損失例に埋め込めれば、

$$
R_k(n)\ge L-(n-N)-\frac{1+10(\log_2 n)^2}{n}.
$$

最後の項は 0 に収束する。したがって構成に追加する頂点を一つ減らすと、この下界は極限で丸ごと 1 上がる。

## 奇数長の道を使う

以下で Q は N 頂点の連結盤で、$F(Q)=\alpha(Q)$ とし、どの一点を空けても駒が両端にある辺が残るとする。

[Odd.lean](EdgeLoss/Odd.lean) では両側にそれぞれ m 本の枝を付ける。遠端の盤 Q までの道の**内部頂点数** $\ell$ を正の偶数とし、辺数を奇数とする。道を一対ずつ処理すると最後の内部頂点は空で、Q は満杯になる。

Q の最適手順の最初の跳躍で使う二駒を考える。二つは隣接しているので、終局で少なくとも一方の場所が空く。そこを接続点に選び、最初の着地先を道の最後の穴に変更する。Q の中には元の手順と同じ二つの穴が生じ、以降の手順を再現できる。接続点は最後に空くため、道に一つ余分に残せる。Q には一手以上指せる最適手順が必要で、用いる密な盤では `core_first` がこれを保証する。

[SharpOdd.lean](EdgeLoss/SharpOdd.lean) は、辺を消した後の重みの見積もりも改善する。最初の穴が枝の根なら重みが 1 増えるが、そこへの最初の着地で少なくとも 2 減る。穴が道や Q にある場合も、二つの分岐点と中央と枝が全て占有されたままでは終局になれない。そこを初めて崩す手で少なくとも 1 減る。残りの穴の位置では初期値自体が少なくとも 1 小さい。このため手順全体で使える定数を 7 から 6 に下げられる。道に半数の駒が残れば隣接する二点ずつの各組に一駒残り、失う道の重みは $\varphi$ 未満。半数より少なければ、一駒の不足で道の重みの全額を補える。これで $n=N+6m+3+\ell$ のとき

$$
2m\ge 3k+2,\qquad N\varphi^{-\ell}+\varphi+3k\le 2m
$$

が損失 k 以上を保証する十分条件になる。元の構成の条件 $2m\ge3k+8$、$\ell+1\ge L+4$ を同じ盤についての必要条件と解釈してはいけない。

Lean 4.37.0-rc1 と固定版の Mathlib で、[初回の準備](README.md)の後に `lake --fail-level=warning build EdgeLoss.SharpCount EdgeLoss.SharpOdd` を実行する。各ファイル末尾の依存公理は標準の3公理の範囲。

## 道と Q をつなぐ辺にも選択の余地がある

接続点 $c$ を一つに固定する必要はない。Q で選んだ最適手順の終局を $I$ として、$c\in A\subseteq V(Q)\setminus I$ を満たす任意の $A$ に道の最後の内部頂点をつなぐ。削除前には同じ手順が使え、終局の独立性も保てる。削除後の各手は、その手に使う接続点を一つ選び直せば説明できる。ただし、Q の点から道の末端を越えて Q の別の点へ移る手は例外である。この手では出発点と着地点の重みが同じなので、飛び越した駒の分だけ重みが減る。[Free.lean](EdgeLoss/Free.lean) の `free_loss` がこの一様性を証明する。

[SmallIndep.lean](EdgeLoss/SmallIndep.lean) の `many_good` により、十分大きな $N$ では、全標識付きグラフの少なくとも 1/4 が必要な密度条件と $\alpha(Q)\le 5\log_2 N$ を満たす。[FreeCount.lean](EdgeLoss/FreeCount.lean) の `lower_free` は、ラベルを固定すれば Q と A の両方が復元できることを使う。したがって

$$
2^{\binom{N+1}2}\le 2^{\lfloor5\log_2 N\rfloor+3}\,\mathrm{ED}_k(n)n!.
$$

$\binom N2+N=\binom{N+1}2$ なので、接続の自由度だけでほぼ一頂点分を取り戻した。

## 実際の頻度に対する下界

[Phase.lean](EdgeLoss/Phase.lean) の `phase_lower` では $2m\ge3k+2$ を固定し、$\varphi^{-a}+\varphi+3k\le2m$ となる実数 a を選ぶ。$\ell=2\lceil(L+a)/2\rceil$、$\rho_a(n)=\ell-L-a$ とすると十分大きい n で

$$
R_k(n)\ge -(6m+2)-a-\rho_a(n)-\frac{1+10(\log_2 n)^2}{n}.
$$

$0\le \rho_a(n)<2$ であり、`rounding_jump` は任意の $\varepsilon>0$ に対して $\rho_a(n)\le\varepsilon$ かつ $\rho_a(n+1)\ge2-\varepsilon$ が無限回起きると示す。$n=\lfloor\varphi^{2j-a}\rfloor$ で偶数への切り上げの境目を挟むからである。

最小の $m=\lceil(3k+2)/2\rceil$ を使うと、`phase_limits` から次を得る。$C_k$ を k が偶数なら $10$、奇数なら $11-\log_\varphi(3-\varphi)$ とする。

$$
\liminf R_k\ge -9k-C_k-2,\qquad \limsup R_k\ge -9k-C_k.
$$

例えば $k=1$ なら$h=\log_\varphi(3-\varphi)\simeq0.672$ として下極限は $h-22$ 以上、上極限は $h-20$ 以上（`phase_one`）。**どちらも下界である。** これだけでは上下の極限に差があるとはいえない。異なる盤の族を合わせたときに落差が埋まる可能性が残る。

`lake --fail-level=warning build EdgeLoss.Phase` で前節を含めて検証できる。

[二つのハブを持つ一族の非同型数](Profile.md)では、道の偶奇と枝数、接続先の選択を合わせた後も約 0.348 の振動が残る。これにより全体の下界も、手証明で $\liminf R_k\ge -9k-3-\log_\varphi\sqrt5$、上極限にはさらに約 0.348 を加えた値まで改善した。

## 最大損失と、損失のある盤での典型的な上限

**一辺の削除で頂点数の約 1/9 もの駒を失う例を作れる。一方、損失のある盤の中で 35 駒以上の損失が起きうるものの割合は指数的に 0 へ行く。**

$M_n$ を n 頂点で可能な最大損失とする。全て十分大きな n で

$$
M_n\ge\left\lfloor\frac{n-2L}{9}\right\rfloor,\qquad
\frac{\mathrm{ED}_{35}(n)}{\mathrm{ED}_1(n)}\le 2^{-n/2},\qquad
\frac{\mathrm{ED}_{36}(n)}{\mathrm{ED}_1(n)}\le 2^{-3n/2}.
$$

最初の式は [UniformLower.lean](EdgeLoss/UniformLower.lean) の `maxLoss_floor`。実際、先ほどの下界は $9k+2L\le n$ を満たす全ての正整数 k で同時に成立し、分子は正である（`uniform_phase`）。二つの偶奇だけに場合分けしてから盤の大きさを選べる。従って $\liminf M_n/n\ge1/9$。以前の Lean 証明の $M_n\ge\lfloor n/100\rfloor$ を強める。

後の二式は [LossTail.lean](EdgeLoss/LossTail.lean) の `conditional_reserve`。一駒でも損失が起きうる同型類から一様に一つ選ぶ。そのうち少なくとも $1-2^{-n/2}$ の割合では、**連結性を保つどの辺を消しても**損失は 34 以下になる。削除する辺を無作為に選ぶ必要はない。この段階での Lean 単独の上限は 34 である。十分大きい n の開始点も評価していない。

## 指定した辺の損失はどこまで大きくなるか

**最大損失の下界。** [CliqueLoss.lean](EdgeLoss/CliqueLoss.lean) の `maxLoss_constant` は全ての n に対して

$$
M_n\ge \left\lfloor\frac{\max(n-19,0)}9\right\rfloor
$$

を保証する。右辺を k とする。$k>0$ なら $19\le n-9k\le27$。$m=\lfloor(3k+3)/2\rfloor$ とし、$n-9k\le20$ のとき $d=4$、他は $d=6$ と置く。k が偶数なら $\ell=d+2$、奇数なら $\ell=d$ とする。残りの $N=n-6m-3-\ell$ は $3\le N\le\varphi^d$ を満たす。Q に N 頂点の完全グラフを使えば、上記の二つの十分条件が成り立つ。偶数の場合は $\varphi^{-2}+\varphi=2$ を使う。

係数 $1/9$ 自体は[第13巡の手証明](../../research-round-13/edge-deletion-exact.md)にもある。そちらの盤は道も Q も持たず、各根の葉を2枚以上に増やせる。損失 k に必要な頂点数の上界は $9k+6$ で、定数はそちらが小さい。さらに[第15巡の左右非対称の構成](../../research-round-15/geometry/handoff-13.md)では $9k+3$ 頂点でちょうど k 駒を失う。今回の Lean 証明は、頻度の下界にも使う道付きの盤でこの係数を達成する。

**同じ盤での逆向きの評価。** [Tight.lean](EdgeLoss/Tight.lean) の `tight_hub` では、上の仮定を満たす Q と偶数 $\ell\ge2$、片側 $m=3p$ 本の枝（$p\ge1$）を取る。ある接続点 c と Q の最大独立集合 I があり、$c\in A\subseteq V(Q)\setminus I$ となる全ての A について、削除前の値は正確に $12p+\ell/2+1+\alpha(Q)$。三角形に高々一駒、各枝に高々二駒、道と Q にもそれぞれ独立数までしか残らないためである（[Cap.lean](EdgeLoss/Cap.lean)）。二つの分岐点を結ぶ辺を消すときの損失を $\Delta$ とすると

$$
\Delta\le2p-1<n/9,\qquad
N\varphi^{-\ell}+\varphi\le3\ \Longrightarrow\
\Delta=2p-1.
$$

上界は中央 d に初期穴を置いて達成する。二つの分岐点を a, b、a 側の三つの根を u, v, w、v の葉の一つを x とする。跳ぶ駒、越す駒、着地先の順に

$$
(u,a,d),\quad (x,v,a),\quad (w,a,v),\quad (b,d,a),\quad (a,v,x).
$$

これで a, b, d と三つの根だけが空く。反対側の b を使って a を補ったので、x を元に戻せた。残る枝は両側でそれぞれ $3(p-1),3p$ 本。空の分岐点 h 側で根を三つずつ取り、添字 x を葉として

$$
(u_x,u,h),\quad(v,h,u),\quad(w_x,w,h),\quad(h,u,u_x)
$$

を繰り返す。一組ごとに h を空きに戻し、葉を一枚失う。合わせて $2p-1$ 枚である（[Triple.lean](EdgeLoss/Triple.lean) の `rescue_play`）。

道では $(t_2,t_1,d)$ の後、**d の駒を動かさない**。従来の分岐点間の跳躍は省く。以後は偶数番目の点を順に埋め、最後に Q から跳び込む。d の隣の a, b, $t_1$ は全て空くので独立性は保たれる。[Continue.lean](EdgeLoss/Continue.lean) は、葉の穴を保ち、分岐点の駒を d に置き換えた手順の合法性を示す。削除後に少なくとも $10p+\ell/2+2+\alpha(Q)$ 駒残り、下界は先の十分条件に $k=2p-1$ を入れると一致する。

以前の二候補のうち $2p$ はこの構成では起こらない。道なしの等号排除を適用しようとすると、両側を処理した後で d に道から一駒入れられる点を見落とす。例えば $p=1,\ell=2,Q=K_3$ でも $3\varphi^{-2}+\varphi<3$ で、削除前15駒、削除後14駒となる。**上界はこの構成の指定辺に限る。** 全ての盤の $M_n$ の上界や $R_k(n)$ の収束は残る。

[遠端が完全グラフの場合の公式](Exact.md)では、道が短くなると指定辺の損失がいつ減るかも決まった。例えば左右各 $3p$ 本で損失が $2p-2$ 以下になるには、$P=F_{\ell+2}, P'=F_{\ell+3}$ として $N\ge3P-P'+3$ と $N+|A|\ge2P'-P+4$ が必要十分である。遠端が一般の連結盤でも、二つの必要条件が残る。

## 上界で k が効く理由

削除後の盤を H とする。前と同じく、削除前の次数が $\lfloor n/100\rfloor$ 以下の点を外側 T、残りを中心とする。深さは H での中心への距離。深さ 1 の点を u 個、深さ 2 以上の点を s 個と数える。

1. **少し諦めて浅い部分を守る。** $q=k-1$、$g=\lceil\log_\varphi k\rceil$、$d=s+1-q$ とする。$s\ge k$ なら、深さ d を超える頂点は高々 q 個。超える点があれば深さ 2 から d まで一つずつ頂点を使うからである。最大独立集合の深さ d 以下の部分 I を守れば $F(H)\ge\alpha(H)-q$ で、削除前にも $F(G)\le\alpha(H)$ だから損失 k は起こらない。
2. **空白を作る。** I に加えて深さ $d+g$ を超える全ての点 J を占めた状態を作る。駒と穴を交換して逆再生の準備をすると、J は初めから穴である。準備の跳躍は深さ 1 より先を変えず、深さ $d+g$ までを消す手順もこの穴を保つ。必要な予算は $6+5\sum_{x\in T,\,D(x)\le d+g}\varphi^{D(x)}$ で済む。ここで $D(x)$ は深さ。[Freeze.lean](EdgeLoss/Freeze.lean) の `freeze` は中心の次数と集合間の辺、空きと手数の条件を明示する。
3. **終局まで守れる。** J の初期重みは高々 $q\varphi^{-(d+g+1)}$ で、$\varphi^{-(d+1)}$ 未満である。手を進めても増えず、深さ $d+1$ にも入れない。I は独立であり、この側の駒を使う最初の一手が存在しない。[Gap.lean](EdgeLoss/Gap.lean) の `gap_weight` が、I に触れず合法手が尽きるまで続けられることを示す。
4. **深さを数える。** [Window.lean](EdgeLoss/Window.lean) の `window` は、予算中の和を $u\varphi+((q-g)_++\varphi^2)\varphi^{d+g}$ で抑える。深さを昇順に並べると第 i 項は $i+2$ 以下（0 始まり）で、さらに $d+g$ を超えない。深さ $d+g$ までの幾何級数の後に残る項数は $(q-g)_+=\max(q-g,0)$ 以下。

この議論は、二つの大集合間に辺がなくなる例外を除き、$s+u\le 2L$ のときに使う。元の全域消去の議論から $s\ge L-\log_\varphi 100000-3$ なので、$k\le L/2$ なら十分大きな n で $s\ge k$。予算を超えるためには

$$
n\le 51000((q-g)_++\varphi^2)\varphi^{s+2-k+g}
$$

が必要となる。ここで [Cost.lean](EdgeLoss/Cost.lean) の `deep_weight_tight` は、予算 $\lfloor n/10000\rfloor$ と係数 5 に由来する 50000 に、深さ 1 と丸めの費用を吸収する余裕を持たせた。$A_k=\log_\varphi 51000+\log_\varphi((q-g)_++\varphi^2)+2+g-k$ と置くと、$s\ge\lceil L-A_k\rceil$ である。$u\ge1$ も使える。

[Offset.lean](EdgeLoss/Offset.lean) の `loss_window` は、外側が多い場合も含めて $s+3u/4\ge\lceil L-A_k\rceil+3/4$ に相当する記述を得る。$|T|>2L$ なら低次数点 $\lfloor2L\rfloor$ 個を選ぶだけで足りる。[ThinCount.lean](EdgeLoss/ThinCount.lean) の `thin_explicit` は、例外も含むこの同型類の数え上げで分母との階乗の比を残す。誤差は $48(\log_2 n)^2$ ビット以内で済む。

## 丸めを含む両側評価

[Uniform.lean](EdgeLoss/Uniform.lean) の `uniform_bounds` は、十分大きい n、全ての整数 $1\le k\le L/2$ で同時に

$$
-9k-13-\frac{1+10(\log_2 n)^2}{n}\le
R_k(n)\le L-\lceil L-A_k\rceil-\frac34+\frac{48(\log_2 n)^2}{n}
$$

を与える。特に右辺は $-k+2\log_\varphi k+O(1)$ 以下（`smooth_bound`）。固定 k に対する `upper_limits` は

$$
\liminf R_k\le A_k-7/4,\qquad \limsup R_k\le A_k-3/4.
$$

下極限では $L-A_k$ が整数をわずかに超える n を選んだ。下界の偶数への丸めとこの整数への丸めは同じ L を含む。$h=\log_\varphi(3-\varphi)$、$v=2\lceil(L-h)/2\rceil$ とすると $L>v-2$。整数 $j\ge0$ に対し $A_k\le-20-j$ なら $\lceil L-A_k\rceil\ge v+19+j$ となる。一方で $k=1$ の下界は誤差を除いて $h-20-\rho_{-h}=L-v-20$。二つを引くと

$$
\log_2\frac{\mathrm{ED}_k(n)}{\mathrm{ED}_1(n)}
\le (1/4-j)n+1+58(\log_2 n)^2.
$$

$k=63,64$ では $8\le g\le9$、$(q-g)_++\varphi^2\le58$、$51000\cdot58\le\varphi^{31}$ から $A_k\le42-k$。順に $j=1,2$ を代入し、誤差を $n/4$ で吸収すれば 63 駒と 64 駒に対する上界が出る。丸めを別々に評価すると、この比較の精度は落ちる。

`lake --fail-level=warning build EdgeLoss.LossTail EdgeLoss.Tight EdgeLoss.CliqueLoss` で以上の結果をまとめて検証できる。先行研究は[第21巡の比較](../../research-round-21/solitaire/literature.md)に続き、2026年12月25日に `fool's solitaire` と `edge deletion`、`maximum loss`、`density` を組み合わせて再検索した。今回の条件付き頻度と一致する結果は照合範囲で未発見。初出の判定は保留する。

## 同じ盤で二つの終局を比べる

最初の議論は深い部分を丸ごと諦めていた。ここで、同じ最大独立集合 $M$ について二通りの終局を作る。初期穴は別でもよい。[Paired.lean](EdgeLoss/Paired.lean) の `paired_freeze` の要点は、損失を生むには深い点のうち **M に入る点と入らない点の両方** が必要になることである。

上で $k$ としていた比較用の整数を $w$ とする。$q=w-1$、$g=\lceil\log_\varphi w\rceil$、$d=s+1-q$、$U=\{D>d\}$、$J=\{D>d+g\}$ と置く。$|U|\le q$ で、深さ $d+g$ までを処理する予算があると仮定する。実際に k 駒以上失うなら $F(H)\le |M|-k$。

1. 最初は $M\setminus U$ と J の駒を残す。空白の重みで前者を守れるから $|M\cap U|\ge k$。
2. 今度は深さ $d+g$ まで M の駒を残し、それより深い点を全て占める。占有集合は $M\cup(J\setminus M)$ である。[三手以内の応答](Cover.md)から $k\le 2|J\setminus M|$。
3. 従って J は空でない。そこから中心への最短路に沿って、深さ $d+1$ から $d+g$ までの点を二点ずつ組にする。各組に少なくとも一点、M に入らない点がある。これらは上の二集合の外にある。

三種類を足すと $3k+2\lfloor g/2\rfloor\le2q$。そこで
$$
k\le w\le L/2,\qquad 2(w-1)<3k+2\lfloor g/2\rfloor
$$
なら、予算を超えなければならない。これが [Uniform.lean](EdgeLoss/Uniform.lean) の `uniform_bounds_at` で、上界の $A_k$ を $A_w$ に替えられる理由である。例えば $w=\lceil3k/2\rceil\le L/2$ の範囲で
$$
R_k(n)\le-3k/2+2\log_\varphi k+O(1).
$$
$w=63,64$ では $\lfloor g/2\rfloor\ge4$ なので、順に $k=39,40$ が使える。実際 $124<117+8$、$126<120+8$ である。これで先の丸めの比較がそのまま移る。

### 三手を必要とする場合を分ける

二番目の局面の余分な駒は $J\setminus M$ である。$g\ge1$ とすると、
$$
R=\{x:D(x)>d+g-1\}\setminus M
$$
は[長さ二の道を覆う条件](Cover.md)を満たす。実際 $i\in M$ と $b\in J\setminus M$ の共通隣点は M の外で、深さは少なくとも $D(b)-1$。よって
$$
2k\le 2|J\setminus M|+|R|\le 3|R|.
$$
最短路上の対のうち R と重ならない最初の $g-1$ 層を数えると
$$
5k+3\lfloor(g-1)/2\rfloor\le3q.
$$
$g=0$ なら $w=1,q=0$ で、最初の局面だけで正の損失を排除できる。従って $3(w-1)<5k+3\lfloor(g-1)/2\rfloor$ でも同じ比較ができる。$w=63,64$ では $g=9$。$k=35,36$ に対して $186<175+12$、$189<180+12$ となり、冒頭の上界を得る。

[Uniform.lean](EdgeLoss/Uniform.lean) の `reserve_upper` では、
$$
w=\lceil5k/3\rceil+
\left\lfloor\frac{\max(0,\lceil\log_\varphi k\rceil-1)}{2}\right\rfloor
$$
を取る。$w\le3k$ なので、十分大きい n で $1\le k\le L/6$ の全域について
$$
R_k(n)\le -\frac53 k+\frac32\log_\varphi k+
\log_\varphi 51000+\frac{45}{4}+\frac{48(\log_2 n)^2}{n}.
$$
深い部分での二通りの手順が k の係数を改善し、空白に使う層のうち約半数が対数項も改善する。

さらに[深部での森の構成](Deep.md)により、同じ範囲で線形項は $-2k$ まで改善できる。森の構成には手証明を用いる。

## 一層の空白と跳び返し

ここまでは遠くの駒が届かないように守った。損失の閾値 k が大きければ、守る駒を一部使ってもよい。この切り替えで、遠端までの距離に依存しない評価ができる。

[Parry.lean](EdgeLoss/Parry.lean) の `parry` は任意の有限盤に使える。ある初期穴から、占有点が互いに素な I と J の和集合である局面に到達したとする。I は独立で、I と J の間には辺がない。J の内部は任意でよい。このとき

$$
F(H)\ge |I|-|J|.
$$

続けられるなら、跳ぶ駒 a も越される駒 b も J にある。着地点 c が I に隣接しなければ J の二駒を一駒に置き換えればよい。隣接すれば、その隣の $i\in I$ で **c を越え、いま空いた b に跳び返す**。二手の後は $I\setminus\{i\}$ と $J\setminus\{a\}$ が残る。どちらの場合も $|I|-|J|$ は減らず、J は一つ小さくなる。

`parry_bound` での応用は $n\ge10^6$、$|T|\le\lfloor n/10^6\rfloor$ とし、削除後の連結盤 H で中心の各点に中心内の隣点が $60b$ 個以上あり、任意の b 点集合二つの間に辺がある場合。ここで $b=\lfloor n/10^4\rfloor$ で、二集合の重なりも許す。[Freeze.lean](EdgeLoss/Freeze.lean) の `reach_slice` を $d=g=1$ で使う。深さ 1 までの最大独立集合の一部を I、深さ 3 以上の全点を J とし、深さ 2 を空ける。準備の費用は $6+15|T|\le b$ で収まる。

最大独立集合から取りこぼした駒も、J の駒もそれぞれ高々 $|T|$ 個なので、$\alpha(H)-F(H)\le2|T|$。この二倍は保証のための値で、最適性は主張しない。実行は `lake --fail-level=warning build EdgeLoss.Parry`。

## 実際の最大損失まで一つの式で数える

**定理**　損失のある非同型盤から一様に選び、連結性を保つ辺の削除で失いうる最大駒数を X とする。十分大きい n について、全ての整数 $2\le k\le M_n$ で同時に

$$
2^{-(9k+39)n}\ \le\
\Pr(X\ge k)=\frac{\mathrm{ED}_k(n)}{\mathrm{ED}_1(n)}
\ \le\ 2^{-kn/10^{18}}.
$$

従って確率の逆数の二進対数は **$\Theta(kn)$** である。例えば $k=\lfloor n/10\rfloor$ は十分大きい n で最大損失の下界に収まる。この場合の指数は n の二乗の規模になる（`tenth_tail`）。係数には大きな開きがある。35 駒・36 駒に対しては先に述べた上界の方が強い。上界だけなら $k>M_n$ にも当てはまるが、その範囲の分子は 0 である。

[FullTail.lean](EdgeLoss/FullTail.lean) の `reserve_tail` では $35\le k\le M_n$ に対し、n の下限を選んだ後で k を自由に変えられる。証明の要点は、両側で異なる範囲分けを使うことにある。

- **下界。** [TailLower.lean](EdgeLoss/TailLower.lean) の `tail_lower_all_explicit` は $1\le k\le M_n$ で $2^{-(9k+39)n}$ を保証する。$9k+2L\le n$ なら構成による分子の下界を、$k=1$ の分母の上界と比較する。$A_1-3/4\le51/2$ と二つの誤差の和が $1/2$ 未満になることを使う。それ以外では十分大きな n で $n\le18k$ だから、分子が 1 以上、分母が $2^{\binom n2}$ 以下という評価で足りる。
- **上界のうち $2\le k<35$ の部分。** [木で目標を一つ省く定理](Omit.md)から、[振動の式](Oscillation.md)と同じ周期関数のまま二駒以上の損失の上界を得た。従って
  $$
  \Pr(X\ge k)\le\Pr(X\ge2)\le 2^{-2n+O(n^{3/4}(\log n)^2)}\le 2^{-n}.
  $$
  周期関数が分子と分母で消えるのが要点である。最後の不等式から全域への接続だけは [FirstTail.lean](EdgeLoss/FirstTail.lean) で確認した。入力の二駒の上界は手証明と有限計算による。$k=1$ では確率が 1 なので始点 2 は最良。さらに任意の固定した $r>0$ について $0\le\mathbb E(X^r)-1\le n^r\Pr(X\ge2)$ なので、全ての正の次数のモーメントは 1 に指数的に近付く。
- **上界のうち $35\le k\le10^{14}L$ の部分。** [MidTail.lean](EdgeLoss/MidTail.lean) で $k\le5\cdot10^{17}$ には 35 駒の評価を使う。それより大きければ $j=\lfloor k/(2\cdot10^{14})\rfloor$ は $1000\le j\le L/2$ に入る。$A_j\le-20-\lfloor j/2\rfloor$ を用い、丸めを比較した上界を j に適用する。損失が k 以上なら j 以上でもある。
- **上界のうち $k\ge10^{14}L$ の部分。** 二つの互いに素な $\lfloor n/50000\rfloor$ 点集合の間に辺がない例外を先に除く。残りは [Dense.lean](EdgeLoss/Dense.lean) と跳び返しから $k\le10^6|T|$ が必要となる。実際、$|T|\le n/10^6$ なら $k\le2|T|$、それ以外なら $k\le n$ でよい。[HighCount.lean](EdgeLoss/HighCount.lean) では低次数点を $\lfloor k/10^6\rfloor$ 個選び、その近傍の候補の少なさを使う。除いた例外にも欠けている辺が少なくとも $\lfloor n/50000\rfloor^2$ 本ある。二つを合わせた個数の二進対数の上界は $\binom n2-n\log_2 n-nL-kn/10^{12}$（個数が正の場合）。これを一駒の損失例の個数と比較する。

定数 $10^{14}$ は二つの評価が重なるように選んだ。そこで確率の挙動が変わるという意味はない。再検証は `lake --fail-level=warning build EdgeLoss.FirstTail`。原典の二つの問いに関わるが、ここでの分母は損失のある同型類だけであり、削除後も連結な場合に限る。

**残る問い**　上下の式の隔たりは大きく、固定 $k\ge2$ で $R_k(n)$ が収束するかは未解決。次は、遠端に少数の枝があるとき、道を介して一駒を送る費用と指定した終局を作る費用がどの条件で一致するかを調べたい。

[跳び返しの重み付き評価](Sublinear.md)で、$k$ が無限大に向かい $k=o(n)$ となる範囲では、上の確率の逆数の二進対数を $kn$ で割った量の下極限は 2 以上、上極限は 6 以下となる。
