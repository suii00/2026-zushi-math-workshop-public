# 黄金比の次の項を調べる

2026年12月25日。問題13の派生問題。[第21巡の原稿](../../research-round-21/solitaire/README.md)の定理1・2と[形式証明](README.md)に続く研究ノート。非同型グラフを一様に数え、削除前後とも連結な場合を扱う。原典は Beeler–Rodriguez [§5, p.479](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8) の (i), (ii)。以下は AI による研究・検証で、初出と人による査読は未確認。

## 出発点

$\varphi=(1+\sqrt5)/2$、$L=\log_\varphi n$ とする。一辺の削除で終局に残せる最大駒数が $k$ 以上減る連結盤の同型類を $\mathrm{ED}_k(n)$、全ての盤の同型類を $i(n)$ と書く。固定した正整数 $k$ に対し

$$
R_k(n)=L+\frac1n\log_2\frac{\mathrm{ED}_k(n)}{i(n)}
$$

が有界であることと、損失例の典型的な道の長さが $L+O_k(1)$ であることが既知の出発点。$R_k$ の収束・非収束は未解決である。第21巡の §6 にある非連結の場合、ワークショップの原問の一般下界は対象外。

## 分母の誤差を消す

[SharpCount.lean](EdgeLoss/SharpCount.lean) の `sharp_count` は、十分大きな n に対し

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

[Odd.lean](EdgeLoss/Odd.lean) では両側にそれぞれ m 本の枝を付ける。遠端の盤 Q までの道の**内部頂点数** $\ell$ を正の偶数とし、辺数を奇数とする。道を一対ずつ処理すると最後の内部頂点は空で、Q は満杯になる。

Q の最適手順の最初の跳躍で使う二駒を考える。二つは隣接しているので、終局で少なくとも一方の場所が空く。そこを接続点に選び、最初の着地先を道の最後の穴に変更する。Q の中には元の手順と同じ二つの穴が生じ、以降の手順を再現できる。接続点は最後に空くため、道に一つ余分に残せる。Q には一手以上指せる最適手順が必要で、用いる密な盤では `core_first` がこれを保証する。

[SharpOdd.lean](EdgeLoss/SharpOdd.lean) は、辺を消した後の重みの見積もりも改善する。最初の穴が枝の根だと初期値が大きくなるが、そこへの最初の着地で増加分を失う。道に半数の駒が残れば隣接する二点ずつの各組に一駒残り、失う道の重みは $\varphi$ 未満。半数より少なければ、一駒の不足で道の重みの全額を補える。これで $n=N+6m+3+\ell$ のとき

$$
2m\ge 3k+3,\qquad N\varphi^{-\ell}+\varphi+1+3k\le 2m
$$

が損失 k 以上を保証する十分条件になる。元の構成の条件 $2m\ge3k+8$、$\ell+1\ge L+4$ を同じ盤についての必要条件と解釈してはいけない。

Lean 4.37.0-rc1 と固定版の Mathlib で、[初回の準備](README.md)の後に `lake --fail-level=warning build EdgeLoss.SharpCount EdgeLoss.SharpOdd` を実行する。各ファイル末尾の依存公理は標準の3公理の範囲。

## 道と Q をつなぐ辺にも選択の余地がある

接続点 $c$ を一つに固定する必要はない。Q で選んだ最適手順の終局を $I$ として、$c\in A\subseteq V(Q)\setminus I$ を満たす任意の $A$ に道の最後の内部頂点をつなぐ。削除前には同じ手順が使え、終局の独立性も保てる。削除後に新たに可能になる手も、Q と道の間で実際に使う接続点を選び直すか、Q の内部として重みを評価できる。[Free.lean](EdgeLoss/Free.lean) の `free_loss` がこの一様性を証明する。

[SmallIndep.lean](EdgeLoss/SmallIndep.lean) の `many_good` により、十分大きな $N$ では、全標識付きグラフの少なくとも 1/4 が必要な密度条件と $\alpha(Q)\le 5\log_2 N$ を満たす。[FreeCount.lean](EdgeLoss/FreeCount.lean) の `lower_free` は、ラベルを固定すれば Q と A の両方が復元できることを使う。したがって

$$
2^{\binom{N+1}2}\le 2^{\lfloor5\log_2 N\rfloor+3}\,\mathrm{ED}_k(n)n!.
$$

$\binom N2+N=\binom{N+1}2$ なので、接続の自由度だけでほぼ一頂点分を取り戻した。

## 実際の頻度に対する下界

[Phase.lean](EdgeLoss/Phase.lean) の `phase_lower` では $2m\ge3k+3$ を固定し、$\varphi^{-a}+\varphi+1+3k\le2m$ となる実数 a を選ぶ。$\ell=2\lceil(L+a)/2\rceil$、$\rho_a(n)=\ell-L-a$ とすると十分大きい n で

$$
R_k(n)\ge -(6m+2)-a-\rho_a(n)-\frac{1+10(\log_2 n)^2}{n}.
$$

$0\le \rho_a(n)<2$ であり、`rounding_jump` は任意の $\varepsilon>0$ に対して $\rho_a(n)\le\varepsilon$ かつ $\rho_a(n+1)\ge2-\varepsilon$ が無限回起きると示す。$n=\lfloor\varphi^{2j-a}\rfloor$ で偶数への切り上げの境目を挟むからである。

最小の $m=\lceil(3k+3)/2\rceil$ を使うと、`phase_limits` から次を得る。$C_k$ を k が奇数なら $13$、偶数なら $14-\log_\varphi(3-\varphi)$ とする。

$$
\liminf R_k\ge -9k-C_k-2,\qquad \limsup R_k\ge -9k-C_k.
$$

例えば $k=1$ なら下極限は $-24$ 以上、上極限は $-22$ 以上（`phase_one`）。**どちらも下界である。** これだけでは上下の極限に差があるとはいえない。異なる盤の族を合わせたときに落差が埋まる可能性が残る。

`lake --fail-level=warning build EdgeLoss.Phase` で前節を含めて検証できる。
