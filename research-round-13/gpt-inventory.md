**問題13で Beeler–Rodriguez の §5(ii) に決着した。辺を1本消すと Fool’s Solitaire の最大終局駒数が減るグラフは、全ての \(n\ge4\) に存在するので答えは No。一方、同じ箇所で問われた非同型グラフ中の割合は \(0\) に収束する。**

## 1．15問の原典にある脇の問い

| 問題 | 原典で確認した問い・予想 |
|---|---|
| **01　Circular Nim** | Kadam–Dufour–Heubach §8 の Open Problems 1–3 は、必敗局面が不変ベクトルの線形結合で尽くされる条件、全1ベクトルが唯一の非零不変ベクトルとなる条件、四山ゲーム \(SN(4,\{\{a,b\},\{b,c\},\{d\}\})\) の解を問う。最後は明記された部分ゲームである。同節の Conjecture 1 は、不変ベクトルを持つ Circular Nim のパラメータも予想している。[原典 pp.28–29](https://arxiv.org/pdf/2604.02587v1#page=28) |
| **02　Gale’s Nim** | Nowakowski の A8 は、相異なる四山が全て \(2\) を超える場合を未解決とし、直後に “play with \(h\) heaps and play finishes when \(k\) of them have vanished” という一般化を挙げる。ここには特定の二山を固定した予想は書かれていない。リポジトリの \((2,4,c,d)\) の公式候補は、原典の問いと区別した。[A8, p.63](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=9) |
| **03　Global Fibonacci Nim** | Larsson–Rubinstein-Salzedo の Remark 18 に、補完値が存在するとき “determine a bound on the complementary value, when it exists” とある。山数も引数となる問いで、最大山の定数倍という特定の上界までは予想していない。Question 21 は、二山で補完値を持たない対が \((3,4)\) 以外にもあるかを問う。[Remark 18](https://arxiv.org/pdf/1509.08527#page=9)・[Question 21](https://arxiv.org/pdf/1509.08527#page=12) |
| **04　パス付き Nim** | Larsson–Manabe–Miyadera §4.1 の Conjectures 1–2 は、三つの減算量を持つ一山ゲームの逆向き mex と、周期内の必敗局面の間隔を扱う。§4.2 の Conjecture 3 は三つの具体族を挙げ、指定した閾値以後に、パス先を省いた式 (36) と逆向きの式 (37) が成立するとする。**三つの族それぞれに式 (36) の無限反例族を得た。** [原典 pp.21–22](https://arxiv.org/pdf/2605.14321v1#page=21) |
| **05　Shuffle square** | Bulteau–Jugé–Vialette §5 は四文字予想に続けて、(i) どのアルファベットサイズなら長さ \(n\) の回避語を多項式時間で生成できるか、(ii) 与えた語が無限回避語の因子になるかを判定するアルゴリズムがあるか、を明記する。**(i) の「そのようなサイズはあるか」には Yes** と答えられる。[原典 §5](https://monge.univ-eiffel.fr/~juge/papers/tcs2023.pdf#page=15) |
| **06　Mäkelä の三文字問題** | Keränen が掲げた Problem 1 は三文字で半長2以上のアーベル平方を避けられるか。隣の Problem 2 は二文字で周期2以上のアーベル立方を避けられるか。後者には Rao–Rosenfeld の Proposition 1 が既に No と答えている。また、三文字の問いで通常のアーベル同値を長さ2までの部分語の出現数の一致に強めた回避問題には、同論文の Theorem 2 が Yes を与える。[Keränen, Problems 1–2](https://algebra.fi/keranen/ias2002/NewAbelianSquare-FreeDT0L-LanguagesOver4Letters.html)・[Rao–Rosenfeld §§3–4](https://arxiv.org/pdf/1507.02581#page=3) |
| **07　二進語のアーベル平方** | Simpson の Conjecture 4 には、個数がちょうど \(\lfloor n/4\rfloor\) なら全ての平方が一種類の文字だけからなる、という等号条件がある。Conjecture 13 は、著者のいう non-boundary な語について、二文字それぞれの出現数から下界を指定する。いずれもラン数を7に固定した主張とは量化が異なる。[Conjecture 4](https://arxiv.org/pdf/2604.23188#page=1)・[Conjecture 13](https://arxiv.org/pdf/2604.23188#page=7) |
| **08　二進語の長いアーベル立方** | Rao–Rosenfeld の Question 3 は、ある周期 \(p\) 以上のアーベル立方を全て避けられるか。同論文の Question 5 は二進語で長い **2-アーベル平方**を避けられるか、Question 6 は “How many distinct 2-abelian-squares must an infinite binary word contain?” と問う。回避対象も同値関係も特定されている。[Questions 3, 5, 6](https://arxiv.org/pdf/1507.02581#page=5) |
| **09　Sun の素数円順列** | Conjecture 3.16 の同じ段落に、各隣接対で \(2ab-1\) が素数となる円、および \(2ab+1\) が素数となる円の存在予想がある。さらに 3.5(i) は有限体の全要素を隣接和が全て原始元となるよう一周させられるか、3.10(i) は非零実数の有限集合で隣接和と隣接積をそれぞれ相異なるようにできるかを、明示した例外を除いて問う。[Sun §3](https://arxiv.org/pdf/1309.1679v9#page=10)・[Conjecture 3.16](https://arxiv.org/pdf/1309.1679v9#page=14) |
| **11　Stanley 数列** | \(S(0,4)\) を扱う Sothanaphan の主要参考文献 Rolnick–Venkataramana には、隣接差が無限大に収束する Stanley 数列が一つでもあるか、独立 Stanley 数列の repeat factor にならない整数はどれか、全ての Stanley 数列に \(a_n=\Omega(n^{1+\varepsilon})\) となる \(\varepsilon>0\) があるか、という別々の問いがある。最後の \(\varepsilon\) は数列ごとに選ぶ。[Sothanaphan §2](https://arxiv.org/html/2512.11983v1#S2)・[Rolnick–Venkataramana §§1, 4](https://arxiv.org/pdf/1408.4710#page=10) |
| **12　Van Eck 数列** | Sloane §8.3 は全整数出現と並べて “\(\limsup a(n)/n\approx1\)” と記し、両方を conjectures と呼ぶ。原文の記号は \(\approx\)。同節の Theorem 8.2 は零の無限出現を証明する。第12巡の「零間隔の上限がない」はこれとは別にノートで立てた候補である。[原典 p.231](https://ami.uni-eszterhazy.hu/uploads/papers/finalpdf/AMI_41_from219to234.pdf#page=13) |
| **13　Fool’s Solitaire** | REGS の Question 1 は \(F(G)=\alpha(G)\) となるグラフなどの特徴付け、Question 3 は辺削除の効果を問う。Beeler–Rodriguez §5 はさらに、辺削除でどれだけ \(F\) が下がるか、そのような \(n\) 頂点グラフが十分大きい \(n\) で消えるか、全非同型グラフ中の割合の極限は何か、と分けている。**最後の二問を解いた。** [REGS](https://dwest.web.illinois.edu/regs/foolsol.html)・[原論文 §5, p.479](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8) |
| **14　Good edge-labeling** | Araújo らの Problems 31–33 は、使用ラベル数を固定した判定、平面グラフでの判定、\(C_3,K_{2,3}\) を含まない悪い平面グラフの存在を問う。Conjectures 35–36 は極小の悪いグラフの平均次数、Problem 37 は良い \(n\) 頂点グラフの最大辺数を扱う。31 の固定ラベル数版は全ての \(k\ge2\) で NP 完全、35 には既刊の反例がある。[原典 §7](https://www-sop.inria.fr/members/Frederic.Giroire/publis/2012-DAM-good-edge-labeling.pdf#page=11)・[固定ラベル数の結果](https://arxiv.org/abs/2408.15181)・[予想35への反例](https://arxiv.org/pdf/1109.1125#page=2) |
| **15　平衡直線** | Pinchasi の Conjecture 7.1 は \(f(k,k)\le 2k+C\) を問う。ここで \(f(k,k)\) は、両開半平面に少なくとも \(k\) 点ずつを置く決定直線を持たない非共線点集合の最大サイズ。直線上の点が多くなり得るため、Green の Problem 75 の左右差とは異なる量である。[Pinchasi §7](https://link.springer.com/content/pdf/10.1007/s00454-003-2826-8.pdf#page=20)・[Green, Problem 75](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=36) |
| **16　立方体と正四面体** | 白川・堀山・上原は観察1に「筆者らは観察1が成立することを予想している」と明記する。有理パラメータの連分数係数が境界の方形波・三角波とピーク数を決めるという具体的な予想である。Chung らは別に、二つの凸多面体でも2段階が必要な例があると予想する。[観察1](https://origami.jp/osmejpapers/v004-n001-Shirawaka.pdf#page=8)・[Chung ら §1](https://www.jstage.jst.go.jp/article/ipsjjip/33/0/33_981/_pdf/-char/en#page=2) |

## 2．上位3件

1. **問題13、辺削除の例外の個数と密度。** 原典が数える対象も分母も指定している。存在側は、最後に残したい独立集合を先に決め、その補集合から駒を一つにする手順を作ればよい。密度側は、頂点連結度が独立数に比べて大きければ、どの一辺を消した後も最大独立集合を終局にできることから従う。両方の証明を次節に示す。[Beeler–Rodriguez §5(ii)](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8)

2. **問題04、Conjecture 3 の指定閾値。三つの項とも記載どおりには No。** \(h_S(x)\) をパスありの Grundy 値とする。式 (36) は \(h_S(x)=\operatorname{mex}\{h_S(x-s):s\in S\}\) と主張する。下表では全ての \(a\ge1\) で右辺が \(0\)、左辺が正になる。全ての減算量と山を \(a\) 倍すると、そこから到達する山は全て \(a\) の倍数で、\(a\) で割る写像がパスの有無も含めてゲーム木の同型を与える。したがって倍率1の有限再帰が各行の無限族を証明する。[原典 §4.2、式 (36) と予想の量化](https://arxiv.org/pdf/2605.14321v1#page=21)

   | 予想の項 | \(n\) | 減算集合 \(S\) | 原典が要求する範囲 | 反例 \(x\) | \(h_S(x)\) |
   |---|---:|---|---|---:|---:|
   | (a) | 2 | \(a\{1,4,5\}\) | \(x\ge16a+1\) | \(18a\) | 4 |
   | (b) | 1 | \(a\{1,3,5\}\) | \(x\ge5a+1\) | \(6a\) | 1 |
   | (iii) | 2 | \(a\{1,5,9\}\) | \(x\ge9a+1\) | \(10a\) | 1 |

   原著の主定理は \(n\ge3\) を仮定する一方、末尾の Conjecture 3 は各項で \(a,n\in\mathbb N\) と書いている。反証したのはこの明示された量化と開始点である。固定したゲームで任意に遅くまで式が破れるという主張はしていない。[原著の主定理の適用範囲](https://arxiv.org/abs/2605.14321)

3. **問題05、多項式時間生成が可能な固定アルファベットは存在するか。Yes。** \(\varepsilon=1/3\) とする。Cheng らの Theorem 4.14 により、ある固定有限アルファベット上の無限 \(\varepsilon\)-同期文字列の先頭 \(n\) 文字を決定的多項式時間で生成できる。同期文字列の各因子 \(u\) では、異なる位置同士を順序を保って同じ文字と対応させた組数は \(\varepsilon |u|\) 以下である。ところが、非空の shuffled square なら、二つのコピーの第 \(j\) 文字同士を結ぶことでちょうど \(|u|/2\) 組を得る。矛盾。したがってある定数 \(q_0\) が存在し、全ての \(q\ge q_0\) と全ての \(n\) で生成できる。原典 (i) の存在部分は既知定理からのこの短い帰結で、可能な最小の \(q\) の決定は残る。[原典 §5(i)](https://monge.univ-eiffel.fr/~juge/papers/tcs2023.pdf#page=15)・[決定的構成 Theorem 4.14](https://arxiv.org/pdf/1803.03530#page=21)・[全因子の自己マッチング上界 Theorem 11](https://drops.dagstuhl.de/storage/00lipics/lipics-vol107-icalp2018/LIPIcs.ICALP.2018.76/LIPIcs.ICALP.2018.76.pdf#page=7)

## 3．第1位の完全な議論

Beeler–Rodriguez は “If \(n\) is large enough, does \(ED(n)=0\)?” と尋ね、続いて \(ED(n)/i(n)\) の極限を問う。\(ED(n)\) は、ある一辺 \(e\) を消すと \(F(G-e)<F(G)\) となる非同型な \(n\) 頂点グラフの数、\(i(n)\) は非同型な \(n\) 頂点グラフの総数である。以下の存在証明では削除後も連結である。[原典 §5(ii), p.479](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8)

**定理。** \(n\ge4\)、\(s=\lfloor n/2\rfloor\)、\(t=\lceil n/2\rceil\) とすると
\[
ED(n)\ \ge\ \max\!\left\{1,\frac{2^{s(t-2)}}{n!}\right\}.
\qquad\text{また}\qquad
\lim_{n\to\infty}\frac{ED(n)}{i(n)}=0.
\]

### 駒と穴を交換する

一手は、長さ2の道上の占有状態を \(110\to001\) と変える。時刻を逆にして駒と穴を交換すると再び合法手になる。従って、独立集合 \(I\) を一穴初期配置から終局として実現するには、**補集合 \(V\setminus I\) に駒を置いて、そこから一駒にすればよい**。また、連結グラフの一穴から到達した終局は独立集合である。実際、隣接する駒が残れば、それらを含む占有連結成分と穴との境界で跳べる。よって \(F(G)\le\alpha(G)\)。[原典 Corollary 1.2・Theorem 2.1](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=3)

### 全ての頂点数での存在と個数の下界

最短の例は \(K_{2,n-2}\) の二頂点側に一辺を加えたグラフである。大きい側に穴を一つ置き、新しい辺の二駒を使ってその穴へ跳べば、大きい側の \(n-2\) 頂点全てに駒が残る。辺を消した \(K_{2,n-2}\) では \(F=n-3\) である。この **存在だけ** は、Beeler–Rodriguez の完全二部グラフ公式と Loeb–Wise の後続の結合グラフ定理からも直ちに従う。[完全二部グラフの Theorem 3.3](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=5)・[結合グラフの Theorem 2.2](https://arxiv.org/pdf/1402.7105#page=3)

個数を得るため、二部 \(B=\{b_1,\ldots,b_s\}\)、\(A=\{a_1,\ldots,a_t\}\) を固定し、次の交互道を置く。
\[
 b_1,a_1,b_2,a_2,\ldots,b_s,a_s .
\]
偶数 \(n\) なら辺 \(a_sb_1\) で閉じる。奇数 \(n\) なら左端に \(a_{s+1}\) を付ける。こうして偶数では全域偶サイクル、奇数では全域奇数頂点道を得る。さらに \(A,B\) 間の任意の辺を加えたグラフを \(H\) とし、\(G=H+b_1b_s\) とする。

\(H\) の独立数は \(t\)。偶サイクルの最大独立集合は二つの交互色類だけで、奇数頂点道の最大独立集合は両端を含む交互色類だけである。辺追加後も \(A\) は独立なので、\(H\) のどの最大独立集合も色類であり、その補集合も独立のままである。補集合には少なくとも二駒あり、最初の一手を打てない。双対性から \(F(H)<t\) が従う。

一方 \(G\) では、補集合 \(B\) に駒を置き、まず \(b_s\) から新辺を使って \(b_1\) 越しに \(a_1\) へ跳ぶ。次に \(j=2,\ldots,s-1\) の順に \(a_{j-1}\) から \(b_j\) 越しに \(a_j\) へ跳ぶ。各手で未使用の \(b_j\) を一つ消し、最後に一駒だけが残る。従って \(F(G)=t\)。この手順は追加した二部間の辺の選び方に依存しない。

固定した二部間の辺はちょうど \(2s\) 本で、自由な辺は \(st-2s=s(t-2)\) 本ある。得られるラベル付きグラフは \(2^{s(t-2)}\) 個。一つの同型類が持つラベル付けは高々 \(n!\) 通りだから、定理の下界が従う。

### 密度が零になる理由

**補題。** 頂点連結度を \(\kappa(X)\) とする。有限単純グラフ \(X\) が
\[
\kappa(X)\ge 2\alpha(X)+2
\]
を満たせば、\(F(X)=\alpha(X)\) である。

**証明。** 最大独立集合 \(I\) から \(z\in I\) を一つ選ぶ。補集合に駒を置き、\(I\setminus\{z\}\) を盤面から外す。残ったグラフ \(Y\) は穴が \(z\) 一つの配置である。

\(Y\) が偶数頂点なら、そのまま \(Y\) を使う。奇数頂点なら、\(Y\) 内で道 \(u,v,z\) を取り、\(u\) から \(v\) 越しに \(z\) へ跳んで、空いた \(u\) を盤面から外す。残ったグラフは偶数頂点で、穴は \(v\) 一つとなる。この道は、頂点を \(|I|-1\) 個消した時点でも連結度が少なくとも \(\kappa(X)-(|I|-1)\ge3\) あるので選べる。

どちらの場合も最後のグラフ \(Y'\) は \(X\) から高々 \(\alpha(X)\) 頂点を除いたものなので、
\[
\kappa(Y')\ge\kappa(X)-\alpha(X)\ge\alpha(X)+2>\alpha(Y').
\]
Chvátal–Erdős の定理により \(Y'\) はハミルトンサイクルを持つ。偶数サイクルは任意の一穴から一駒にできるので、そのサイクルの辺だけで補集合のプレイを完了できる。双対性により \(I\) が終局として実現し、補題が従う。 [Chvátal–Erdős, Theorem 1](https://www.renyi.hu/~p_erdos/1972-02.pdf#page=1)・[偶数位数のハミルトングラフの一穴可解性、Theorem 3.0.17(i)](https://faculty.etsu.edu/beelerr/hid_files/hoilman-thesis.pdf#page=27)

次にラベル付き一様ランダムグラフ \(G\sim G(n,1/2)\) を取る。確率 \(1-o(1)\) で次の二つが同時に成立する。

- \(\alpha(G)<k=\lceil3\log_2 n\rceil\)。独立な \(k\) 点集合の期待個数は \(\binom nk2^{-\binom k2}=o(1)\) である。
- 全ての頂点対が少なくとも \(n/8\) 個の共通隣接点を持つ。固定対の共通隣接点数は \(\mathrm{Bin}(n-2,1/4)\) に従う。Chernoff の不等式による下側確率は \(\exp(-\Omega(n))\) であり、全ての対について足しても \(o(1)\) である。

ここで**全ての辺削除を同時に**扱える。一辺 \(e\) を消しても、各対の共通隣接点数は高々1しか減らず、独立数は高々1しか増えない。全ての対に \(d\) 個以上の共通隣接点があれば、\(d\) 未満の頂点を消した後も残る任意の二頂点が長さ2以下の道でつながる。従って十分大きい \(n\) では、全ての \(e\in E(G)\) について
\[
\kappa(G-e)\ge\lfloor n/8\rfloor-1
   \ge 2\alpha(G-e)+2.
\]
補題によって
\[
F(G-e)=\alpha(G-e)\ \ge\ \alpha(G)\ \ge\ F(G).
\]
従ってラベル付きグラフが \(ED\) の条件を満たす確率は \(o(1)\) である。

最後に、原典の分母は**非同型**グラフ数なので、ラベルを外す段階を証明する。\(N=\binom n2\) とする。頂点を \(r\ge2\) 個動かす置換 \(\pi\) が固定する頂点対は、高々 \(\binom{n-r}{2}+r/2\) 個である。従って少なくとも \(r(n-2)/2\) 個の対が動く。動く対の軌道は長さ2以上なので、\(\pi\) で固定されるラベル付きグラフの数は
\[
 2^{\,N-r(n-2)/4}
\]
以下である。台の大きさ \(r\) の置換は高々 \(n^r\) 個だから、非恒等置換の固定グラフ数の総和を \(2^N\) で割った値は
\[
 \sum_{r=2}^n \bigl(n\,2^{-(n-2)/4}\bigr)^r=o(1).
\]
Burnside の補題を \(ED\) 条件を満たすグラフに適用すると、恒等置換の寄与は先ほどの確率評価から \(o(2^N)\)、残りの寄与も上式から \(o(2^N)\)。ゆえに \(ED(n)=o(2^N/n!)\) である。一方 \(i(n)\ge 2^N/n!\) なので、求める極限は \(0\)。これで証明が完了する。

### 問題04の有限部分の再現

第1位の証明は計算に依存しない。第2位で使った倍率1の三つの値は、この環境で次のコマンドを実行して確認した。`g` はパスなし、`h` はパスありの Grundy 値で、出力の末尾二列が式 (36) の右辺と左辺である。

```sh
/Library/Developer/CommandLineTools/usr/bin/python3 -B -c '
def mex(v): return next(j for j in range(6) if j not in v)
for S,x in [((1,3,5),6),((1,5,9),10),((1,4,5),18)]:
    g,h=[],[]
    for k in range(x+1):
        pred=[k-s for s in S if s<=k]
        g.append(mex({g[y] for y in pred}))
        h.append(mex({h[y] for y in pred} | ({g[k]} if k else set())))
    v=[h[x-s] for s in S]
    print(S,x,g[x],v,mex(v),h[x])
'
```

```text
(1, 3, 5) 6 0 [2, 2, 2] 0 1
(1, 5, 9) 10 0 [2, 2, 2] 0 1
(1, 4, 5) 18 0 [2, 3, 1] 0 4
```

## 4．未確認の点と残る範囲

- **問題13の初出は未確認。** \(ED(n)>0\) は上記の既刊二定理から直接導ける。今回照合した原典・後続文献では、\(ED(n)/i(n)\to0\)、連結度による十分条件、または上記の非同型例の個数下界を記載した先行箇所は確認できなかった。新規性の中心として検討すべきなのは密度の定理である。
- **問題13の §5(i)** が問う、一辺削除で生じ得る減少量の最大値は未決着である。今回数えたのは、一辺でも厳密な減少が起きるグラフである。
- **問題04** の同じ反例族の既報性は未確認。三つの反例族は \(n=1,2\) を使うため、予想を \(n\ge3\) に修正したときの真偽はここでは決めていない。
- **問題02** では A8 の刊行 PDF を確認できたが、四山問題自体より弱い独立の番号付き予想は同項から確認できなかった。**問題05** では固定アルファベット上の生成アルゴリズムの存在までで、四文字での生成と最小サイズは未確認である。