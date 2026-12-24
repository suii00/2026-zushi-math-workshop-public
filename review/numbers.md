# 09〜12　素数円・GPF-Tribonacci・Stanley・Van Eck の再評価

2026-12-24。公開版 `05f4401` までを対象にした AI による再読と再計算。人による査読・初出調査は未完了である。編集評は S を独立発表を強く推すもの、A を共有したい結果、B を研究ノート、C を探索記録、D を訂正が必要な記述とする。確かさと既報性を別に記す。**この4原問に対する全範囲の解答は確認できなかった。** 各巡を順に並べる代わりに、一つの問いに対する改良とその限界をまとめた。

| 推す順 | 結果 | 判断の理由 |
|---|---|---|
| A（暫定）　09 | 3種類の式それぞれで平方自由な $P_3$ の円と、その個数・辺を共有しない族 | 積の合同条件を任意の部分集合について扱う。各行の候補を数えるところから、全頂点を一周させるところへ進んだ。 |
| A　10 | 商の剰余列の回帰と周期性の同値、整数商の有限反復での周期確定 | 無限の回帰条件を正確に述べ、さらに有限回の反復で十分な量を与える。固定パターンの解析にも転用できる。 |
| A　09・10 | 小素数の同時回避、奇素数への還元と素数和の最長連続回数 | 明示的な構成や短い合同式で、例外と適用範囲が分かる。 |
| B　11・12 | 倍増時の被覆度、零の間隔と上極限、最小未出値の期限 | 予想へ届くために必要な一様性、有限統計が失う情報を示す。 |
| D　11・12 | 第15巡の集計および前周期の表記 | modular set の合計は170。法1で出力の最小前周期は0。 |

## 09　隣り合う二数の積から1を引く

[Sun, Conjecture 3.16・Remark 3.16, pp.14–15](https://arxiv.org/pdf/1309.1679v9#page=14) の第一の問いは $n>5,\ n\ne13$ で $ab-1$ を全辺で素数にできるか。他の二式はそれぞれ別の円でよい。[OEIS A229232](https://oeis.org/A229232) には $n=13$ で13の相手が8しかないことが既に載る。

### A（暫定）　概素数の円を作り、その個数と辺の共有を制御する

**分野別審査では独立発表候補。解析部分の紙上の照合では破綻は見つからなかった。線形篩の外部入力と一様性の独立確認を残す。既報性は未確認。** [第17巡の定理1と補題2〜4](../research-round-17/09-prime-circle/prime-circle.tex)・[草稿PDF](../output/pdf/prime-circle.pdf)・[第18巡の系](../research-round-18/games/handoff-09.md)。任意の固定 $0<\varepsilon<1/2$ と十分大きい全整数 $n$ に対し、$ab-1,2ab-1,2ab+1$ の各式で、各辺の値を相異なる1〜3個の素数の積にできる。全素因数を $n^{1/2-\varepsilon}$ より大きくでき、円の個数の対数は $n\log n$ に漸近する。さらに任意の固定 $0<\gamma<1$ に対し、辺を共有せず $\lfloor n^{1-\gamma}\rfloor$ 円取れる。**奇数長の $ab-1$ に限り、辺 $\{1,3\}$ の値2は素因数下限と共有禁止の例外**である。

最大の長所は、素数候補の局所次数から直ちに連結性を推測する飛躍を避けた点にある。平方自由な法の各素数座標で逆数写像に $0\mapsto0$ を補い、合同条件を置換のグラフで覆う。各座標で平均ゼロの部分空間を置換が保つので、既約周波数の二乗和に通常の加法的大篩を使える。この仕組みは他の座標別置換にも転用できる。大きな部分集合どうしの空白を排除するために、一点対区間より強いこの一様性が要る。

再読して特に次の4点を確認した。

1. **補題3の小さい法。** $L=\log n,\ \ell=\log L,\ U=\sqrt{|A||B|}$ とすると $U\ge h\ge N\sqrt\ell/L$ の場合、$N/(wU)\le1/(\eta\sqrt\ell)$ は0に行く。$C_{kd}-C_k/d$ の差で $q\mid k$ が消え、残る $q$ は $Y=L^{10}$ より大きい。$k,d$ の素因数の範囲が分かれているため $kd$ の分解を重複計上しない。$KD/N=n^{-\eta+o(1)}$ で、誤差を $X$ で割った $L(N/Y+KD)/U$ は $O(L^{-8})$。片側一点の場合は区間内の剰余個数の誤差1を使う。
2. **補題4の線形篩。** 上側では $z\le p<y$、$d$ の素因数はすべて $z$ 未満なので $pd$ から $p$ が一意に戻る。水準を $D/p$ まで下げても $\beta<1-\alpha$ から $s>1$。小素数に仮想の独立剰余を付ける補正は $(\log Y)^2$ 倍で足りる。外部入力は [Friedlander–Iwaniec, *Opera de Cribro*, Thm. 11.12](https://www.ams.org/books/coll/057/) の線形篩。専門書の全証明は再検証していない。[Tao, Supplement 5, Thm. 2, (10)–(13)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/) では式を照合した。記事末尾に著者自身が証明の不備を指摘しており、[草稿の説明](../research-round-17/README.md)どおり根拠を分ける必要がある。
3. **重みと平方因子。** $b=1-\alpha$ における積分は $(1-\alpha/b)\log(b/\alpha)$。差の符号は $(2+8\eta)(1-2\eta)-2=4\eta(1-4\eta)>0$ であり、少し小さい固定 $\beta$ を選べる。大きな平方因子 $p^2$ について $cab+\sigma=kp^2$ とすれば $k$ は $ca$ と互いに素で、単元の平方根の個数から各行 $O(n^{1/2+o(1)})$。小さい平方因子側の $O(n/z+n^{3/4})$ と合わせても必要数を食い尽くさない。
4. **円の完成。** 余りの挿入で減らす頂点は合計 $O(M)=o(h)$。個数下界では、接頭部の各選択で残候補への次数が小さい頂点は $h$ 未満、取り置き部分が最後の指定端点までの道を保証する。円の総数だけから辺を共有しない族の大きさは出ない。第18巡では、既選択 $s$ 円の除去で失う次数が高々 $2s$ であることと、式(5)の任意二集合間の辺数下界を併用している。

[第17巡の Lean](../lean/round17/README.md) で再検査できるのは有限展開・置換不変性、正の重みからの算術的結論、剰余類の接合である。余り $t$ 対を $3t+2$ 対で処理する短縮の最適性にもモデル制限がある。解析評価から円の存在までの形式証明はない。公表時は第18巡を同じ論文の系に含め、重み付き篩に詳しい査読者に式(2)〜(4)の確認を依頼したい。$P_2$ への置換では現在の重みの正値性が失われる。素数版にはさらに隔たりがある。

**近い研究との比較。** [She, Thm. 1.1 と §2](https://arxiv.org/pdf/2609.19114#page=2) は隣接**和**が素数の円を完全マッチングと拡大性から作る。その次数は素数定理で制御できるが、$ab-1$ では相手を一つ固定すると法も変わる。[原始元を使う有限体版](https://arxiv.org/abs/2612.16111) も整数の素因数の問題とは区別する。Sun の番号・A229232・隣接積・概素数・ハミルトン閉路を組み合わせて arXiv、Hexagon と公開ウェブを検索した範囲で、三式について同じ一様な $P_3$ 結果は確認できなかった。手法の初出や最強性は未確定。

### 補足　指定両端の道を今回の余裕だけで再確認する

[Favaron–Mago–Ordaz, *Discrete Math.* 121, pp.55–63](https://doi.org/10.1016/0012-365X(93)90537-4) は抄録までの照合にとどまった。以下は今回の再評価用に補った独立の論証である。定数を最適化せず、草稿の結論に必要な場合を直接示す。

平衡二部グラフで、左右から $h$ 点ずつ選べば必ず間に辺があり、最小次数が $8h$ 以上とする。左右一つずつの指定端 $s,t$ を結ぶ全域路がある。

反例に辺を足し、極大反例を取る。完全二部グラフでは明らかなので欠辺 $xy$ があり、これを足して得た全域路を $s$ から読み、欠辺で $A=(s,\ldots,x)$ と $B=(y,\ldots,t)$ に分ける。各端 $x,y$ について元のグラフの近傍が $4h$ 点以上ある側を一つ選ぶ。

- $x$ は $A$、$y$ は $B$ を選んだ場合。$A$ 上で $x$ の隣に移れる点 $u$ まで進み、$u$ から $x$ に飛んで残りを逆に進むと、$u$ の直後の点を新しい終点にできる。$B$ も逆向きに同じ操作を行う。新しい両端にはそれぞれ $h$ 通り以上あり、その間に辺が取れる。
- $x$ は $B$、$y$ は $A$ を選んだ場合。$A$ の $u\sim y$、$B$ の $v\sim x$（$v\ne t$）を選び、直後の点 $u^+,v^+$ が隣接するようにできる。$s$ から $u$、$y$ から $v$、$x$ から逆に $u^+$、$v^+$ から $t$ の順に通ればよい。
- 同じ側なら必要に応じ全体を反転し、両方とも $B=(v_1=y,\ldots,v_b=t)$ とする。$I=\{i<b:x\sim v_i\}$、$J=\{j<b:y\sim v_j\}$ は各 $4h-1$ 個以上。$I$ の小さい方から $h$ 個が $J$ の大きい方から $h$ 個より全て前なら、$v_{i-1}\sim v_{j+1}$ となる対を選ぶ。$xy$ は欠辺なので $i>1$。$A$ に続いて添字を $i,\ldots,j$、$1,\ldots,i-1$、$j+1,\ldots,b$ の順に通る。
- 残る場合、$J$ の先頭 $3h$ 個は $I$ の第 $h$ 番目より前にある。両集合は偶奇が異なる。$J$ の先頭 $2h$ 個を $r$ の候補、次の $h$ 個を $j$ の候補、これより後の $I$ の $h$ 個を $i$ の候補とする。$v_r$ からどの $v_{j+1}$ にも辺がない $r$ は $h$ 個未満。$v_{r-1}$ からどの $v_{i+1}$ にも辺がない $r$ も $h$ 個未満。よって両方の辺を取れる。$A$ に続いて $i$ から逆に $j+1$、$r$ から $j$、$1$ から $r-1$、$i+1$ から $b$ と進む。各区間は重ならず全点を尽くす。

いずれも元の辺だけで全域路が得られ矛盾する。第17巡では通常部も取り置き部分も最小次数と $h$ の比が発散する。第18巡の**必要個数**に限れば、同巡の証明中の $m$ を $\lceil d_0/10\rceil$ と置き直し、禁止次数を $2n^{1-\gamma}=o(\lambda d_0)$ とすればよい。左右 $m$ 点間には辺が残り、頂点の取り置き後も最小次数は $8m$ を超える。この照合では一般の禁止次数に対する同巡の定数までは主張しない。

### A　小素数を同時に避ける初等構成

**確かさは高い。既報性は未確認。** [基本構成](../problems/09-sun-prime-circle/notes.md) は避ける奇素数の積を $M$ として $n\ge\max(6,4M)$ を保証する。剰余類の基礎閉路を温存したまま、多重辺の交換で各類を必要回数だけ訪れる。余りの対の差が $\pm1$ になるため、複数の素数について同じ交換が効く。オイラー閉路に実際の整数を割り当てる最後の処理まで明示的で、漸近定理の導入や教材に向く。

[第2巡](../research-round-2/games-sequences/report.md) は $M>3$ の各素因数で5が平方非剰余なら $n\ge2M$ に改善。一般の平方自由な奇数 $M>3$ でも $2M,2M+1$ は扱える。[第3巡](../research-round-3/games/09/proof.md) は $5\mid M$ で直接挿入が詰まる一対を別々に置き、$2kM+3$ を解いた。一般の $2M$ 台を全て扱う証明はない。

### B　素数だけの有限証人と交換の限界

**有限範囲の確かさは高い。到達長の優先権は未確認。** [第1巡](../research-round-1/04-09-11-12/prime_flow.md) の奇数250例は整数流を閉路交換で一周にした。[第4巡](../research-round-4/games/README.md) の $75,77,79$ は初期円の素数辺を全て保つ制約で詰まる。頂点73の使える相手が不足するが、ラベル交換で回避でき、原予想への反例にはならない。[第6〜9巡の延長](../research-round-9/games/README.md) は二辺を切って弧を反転し、奇偶別の列で旧辺損失の最小値も決定。連続する $101\le n\le2001$ を今回再生できた。[第10巡のブロック別条件](../research-round-10/games/README.md) は両方の新辺を許す切断位置の共通部分を数える十分条件で、全長での分布は未証明。

**C　2因子・三円の共通辺。** [第12巡の候補](../research-round-12/candidates-06-11.md)・[第14巡](../research-round-14/README.md)・[第15巡](../research-round-15/games/README.md) の2因子は、交互閉路に沿う交換で個別の辺の自由度まで調べた。偶数 $18\le n\le400$ で各辺を含めることも外すこともできるが、2因子は複数の閉路でもよい。[第19巡の法3による上界](../research-round-19/games/README.md) と [第20巡の最適化](../research-round-20/games/README.md) は三式の証人がどこまで重なるかを問う。共通辺は3の倍数を端に持つため高々 $2\lfloor n/3\rfloor$ 本。$18\le n\le24$ の最大値7は再現した。原問は共通辺を要求しない。いずれも有限結果は確かで、個々の記録の初出は未確認。

### 周辺問題と Open Math OS

[第11巡の証明集](../research-round-11/os-results/side-questions-number-theory/proof.md) の番号で整理する。

- **B・正しい・既報。** §§1〜2のうち [Sun 3.3(ii), p.9](https://arxiv.org/pdf/1309.1679v9#page=9) は奇数位数 $N$ の群で $N-2$ 個の差の総和が0にならない。[3.8, pp.11–12](https://arxiv.org/pdf/1309.1679v9#page=11) は $(q,a_0)=(11,2)$ で2と9の近傍がともに $\{3,8\}$ に限られ、4閉路が強制される。[3.10(ii), pp.12–13](https://arxiv.org/pdf/1309.1679v9#page=12) は $\{2,3,4,6\}$ の積12を重複させないと差が重複する。各々に [同じ族の先行記録](https://github.com/aliromman/math/pull/18)、[同じ有限体例](https://evidencepress.org/releases/sun-circular-primitive-permutation/)、[同じ四点を含む分類](https://github.com/aliromman/math/pull/19) がある。再発見として簡潔な教材になる。
- **B・正しい・存在は既報。** [第15巡の五種類の和による構成](../research-round-15/nt/p09_sun39_even_5sum.py) は偶数 $n\ge6$ で [Sun 3.9, p.12](https://arxiv.org/pdf/1309.1679v9#page=12) の $n\pm1$ との互いに素性を実現する。$n\ge10$ で和は $1,n-3,n,n+2,n+3$ またはその $2n$ に関する補数。$n\equiv4\bmod6$ のときだけ反転して因子3を避ける。存在について [ProofXiv の解決記録](https://proofxiv.org/problems/sun-s-conjecture-on-coprime-adjacent-sums-oeis-a228886-and-its-2n-1-2n-1-companion) があり、五種類という制限の初出は未確認。§2.3 の $n=2$ は [A228886 コメント](https://oeis.org/A228886) の $2n\pm1$・例外なし版を退ける。Sun 本文は2と4を除外する。
- **B・導出を確認・標準評価の応用。** §3.4 では [Vaughan, §1, p.5](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=5) から $C>2A+13$ のとき、$N$ 以下の $O_{A,C}(N/\log^A N)$ 個を除く各 $n$ に $b\le n(\log n)^C$ で $nb-1$ が素数となる候補が少なくとも二つある。誤差の対数指数 $6-(C-1)/2<-A$ と素数冪の除去は整合する。$b<n$、全ての $n$、全頂点の接続という三つの課題が残る。
- **C・初等的な系。** §3.3 は素数和グラフで最大頂点の相手を $(2n,4n)$ の各素数から選び、残りの偶数長区間を帰納的に埋める。完全マッチングの個数下界は得るが、辺を共有しない保証はない。§2.5 の隣接和の末尾交換、§4 の最大頂点からの素数無限性の条件付き帰結、端点の合同条件と奇偶制約も原典の整理に向く。これらの簡単な派生式の個別の初出は調べ切れていない。

## 10　GPF-Tribonacci

[Back–Caragiu, §3, (7), Conjecture 1, pp.360–361](https://www.fq.math.ca/Papers1/48-4/Back_Caragiu.pdf#page=3) は任意の初期素数三つ組で最終周期に入るかを問う。[Hora, Thm. 1.3・Cor. 1.4・Ex. 1.5, p.2](https://hexagonmath.org/pdf/2611.00579v1#page=2) は初期最大値 $M$ の定数倍という一律の上界を排除する。以下の結果はいずれも、この上界の不存在と両立する。

### A　商から元の素数列へ戻る

**形式化部分の確かさは高い。関連文献で同じ判定は見つけていない。** [Open Math OS での検討と追加証明](../output/open-math-os/problem10/README.md) の中心は、$q_i=(a_i+a_{i+1}+a_{i+2})/a_{i+3}$ の剰余列についての [回帰条件](../output/open-math-os/problem10/RecurrentPrefix.lean) である。開始位置 $N$ での三項の積を法とし、そこからの商のどの有限接頭部も同じ剰余で後に再現することが、$N$ からの周期性と同値となる。各長さで異なるずれを許すところが強い。

$a_i=q_i a_{i+3}-a_{i+1}-a_{i+2}$ は、法と商が互いに素でなくても後退できる。接頭部を長くすると再出現時の三項の剰余集合が安定し、固定した後退写像でその集合が自分を覆う。有限性から置換になり、初期剰余も戻る。各初期素数が対応する素数を割るため項自体が戻る。この最後の推論には法の選択が必要である。[整数商が同じとき](../output/open-math-os/problem10/ExactPeriod.lean) は、ずらした項どうしの比が正の加重平均になることから、開始点も周期長も保存する。剰余の一致だけでは同じ周期長を主張しない。

**有限反復も A。** [射影方向の数え上げ](../output/open-math-os/problem10/ProjectivePeriod.lean) は各初期素数 $p$ で零と方向の計 $p^2+p+2$ 状態に圧縮する。さらに [任意の整数商ブロックの紙上証明](../output/open-math-os/problem10/arbitrary-blocks.md) は、初期最小素数を $p$ として長さ $d$ の反復回数が $\max\{2p+1,2+\log_2(6\cdot3^{3d}M^3)\}$ を超えると $d$ 周期を確定する。逆行列を軌道が張る有理部分空間に制限し、行列式の絶対値が2以上なら同じ座標の非零小行列式が反復ごとに割れる。単数で次元2なら正行列の最大固有値から二階漸化式を得る。法 $p$ の射影直線の回帰で同じ素数が三度現れ、狭義凸性または増加性と矛盾する。[商が $(1,u,v)$ の場合](../output/open-math-os/problem10/fixed-blocks.md) の例外 $uv=1,3$ の処理も含め論証は通ると判断した。**この二つの改善は未形式化**。一般の商列が長い反復や再帰的な接頭部を必ず持つ証明が残る。

### A　2の消滅と素数和の最長区間

**確かさは高い。部分的に既報。** [奇素数への還元](../research-round-11/gpf-tribonacci/parity.md) は二つの2の配置を追跡し、$p\mapsto\operatorname{gpf}(p+4)$ の $3,7,11,5$ 周期へ帰着する。2が再生成される配置の遷移も [Lean で確認](../lean/problem10-gpf-tribonacci/Parity.lean) した。初期最大値から $O(\log M)$ ステップという見積もりは紙上での付加結果。奇素数だけにしても商1による成長は残る。

[和が素数となる連続回数](../research-round-11/gpf-tribonacci/prime-sum-runs.md) は最大6。法3で $(p,3,3)$ に絞り、法5で $p=5$ を強制する。7回目の和は363。全初期素数が3より大きいときの上限3は [Hora, Remark 4.2, p.8](https://hexagonmath.org/pdf/2611.00579v1#page=8) の範囲。6とその一意性は短報向きである。GPF-Tribonacci、商、偶奇、素数和の連続を検索し原典・Hora と比較したが、Caragiu の2017年単著第3章の全内容は未照合である。

### B　十分条件に対する反例と軌道証書

**確かさは高い。周期の長さ自体は既報。** [加重和](../output/open-math-os/problem10/Balance.lean) の差 $(3-q_i)a_{i+3}$ を使った頻度条件は有効だが、[周期6](../output/open-math-os/problem10/SixCycle.lean) では一周の上界倍率 $3(13/15)^3>1$、[例1.5の周期212](../output/open-math-os/problem10/Example15.lean) では整数版の差が一周で502増える。反証されたのは十分条件が全軌道を扱えるという期待である。6と212はいずれも Back–Caragiu の実験で報告済み。特定初期値 $(149,4549,883)$ の最小前周期76、最小周期212の証書は [Python と Lean の相互検証](../lean/workshop-api/README.md) の適用範囲が分かる良い実例になる。

## 11　Stanley 数列 $S(0,4)$

### B　倍増時の被覆度と、古い対が実際に塞ぐ穴

**有限計算は再現した。統計量の初出は未確認。** [Sothanaphan, Conjecture 1, §§1, 3–4](https://arxiv.org/html/2512.11983v1#S1) は $O(k^2/\log k)$ の上界を予想し、対応する下界には疑問を呈する。ここでは $a_0=0,\ a_1=4$。$H_k=a_k-k-3$ を初期の1〜3を除く $a_k$ 未満の穴の数、$P_k$ をそれらの $2a_j-a_i$（$0\le i<j<k$）での表現総数、$\mu_k=P_k/H_k$ とする。

[第2巡](../research-round-2/games-sequences/report.md) の全対数への置換では $k=140$ で増分が負になる。対を実際の被覆位置で切ると、[第10巡の計算](../research-round-10-nov29/games/README.md) では全 $16\le k\le65536$ で $\mu_{2k}-\mu_k\ge607/9990$。この**正の増分を全ての十分大きい二冪で保証できれば**、和を取るだけで $\mu_k\gg\log k$ が二冪で成り立ち、$P_k\le\binom{k}{2}$ と $a_k$ の単調性から全添字の上界が従う。したがって数表の中で原問へ最も直接つながる指標である。[端点法の誤差 $w(k-1)$](../research-round-10/games/README.md) は単調な境界の総変動から出る一般補題。第3〜9巡の両座標を区切る計算法と区別したい。

**C　旧対の区間集計。** [第15巡](../research-round-15/games/README.md) の $D_k/H_{2k}\ge29/185$ は $16\le k\le32768$ で、次の倍区間に入る旧対を**重複込み**で数える。[第18巡](../research-round-18/games/README.md) の長方形だけでも $k^2/40$ 対が入り、幅を $k/5$ から $k/4$ に広げると $k=9108$ で破れる。[第19巡](../research-round-19/games/README.md)・[第20巡](../research-round-20/games/README.md) は**異なる穴**を数えた。$k=8192$ では長方形で654,935、全旧対で2,581,000、区間の穴は10,244,910。全 $16\le k\le8192$ で全旧対の被覆率の最小は $24/131$。多重度を捨てた情報から $\mu$ の増分は直接出ない。次に要るのは、遅れて入る対と既に重なっていた表現数を同時に抑える不等式である。

### D　modular set の合計と、別予想のその後

[第15巡の表](../research-round-15/README.md)・[再開記録の旧記載](../NOTES.md) の169個は **170個** に訂正した（`79116aa`）。[元ログ](../research-round-15/nt/p11_modular_n36.log) と、[Moy–Rolnick, Defs. 2.1–2.2, Thm. 2.4, Prop. 2.7, Conj. 7.1](https://webpages.leeu.edu/rmoy/files/2018/08/novelstructure.pdf) の定義から独立に数え直した値が一致した。法の範囲と $N<s_{|A|}$ を満たす例がないという結論は保たれる。該当例は予想7.1の肯定に使う証人である。

| $N$ | 3 | 9 | 10 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 個数 | 2 | 7 | 1 | 119 | 2 | 12 | 15 | 7 | 3 | 1 | 1 |

独立計数では $A=\{0\}$ から昇順に $j$ を追加した。既存の異なる二元の $2b-a\bmod N$ に $j$ が現れる場合、または新しい $2j-a,2a-j$ の剰余が追加後の集合に入る場合は枝を捨てる。残った各集合で $a<b$ の $2b-a$ が補集合を覆う時だけ数える。これで $3\le N\le36$ の表外は0だった。

**B　判定法は有用。既に公開構成がある。** [第11巡 §5.2](../research-round-11/os-results/side-questions-number-theory/proof.md) は、$s_j$ を二進の $j$ を三進として読んだ値とし、$m=|A|$ として $N<s_m$ なら最終的に $S(A)$ の各項が $S(0)$ を下回ると指摘した。$s_{mq+r}\ge s_m s_q+s_r$ と $S(A)$ の項 $Ns_q+a_r$ を比較すればよい。逆に $N\ge s_m$ なら $m2^j$ 番目で失敗する。

[2026年12月2日の公開証明](https://gist.github.com/siddsg7/033b322edab566ad1112cf0831534d47) は法111・20元の具体例の10乗を使う。掲載集合で異なる二元の全380順序対の禁止条件と、増加する190対による補集合91剰余の被覆を確認した。さらにこの判定なら直積の**7乗**で $111^7=207616015289871<s_{20^7}=216091315698894$ となる。第11巡で残した構成の課題はこの公開例で足りる。公開証明は査読済み論文としては扱っていない。これは初期集合を選べる問いで、固定した $S(0,4)$ の増大度は決まらない。

**B　一般の等差数列排除。** [第11巡 §3.2・§5.1](../research-round-11/os-results/side-questions-number-theory/proof.md) の、禁止された $r$ 項等差数列の初めの二項から末項を復元する単射は正しい。$\sqrt2-o(1)$ 倍の平方根下界は古典的な対の計数の延長で、$r\ge4$ の指数 $(r-2)/(r-1)$ に届かない。旧稿の指数の取り違えは既に撤回済み。[Saengrungkongka, arXiv:2609.02041v2, Prop. 2・Thm. 4, pp.1–2](https://arxiv.org/pdf/2609.02041v2#page=2) は一般の被覆集合に対する Kiss–Sándor–Yang 予想1(ii)の反証を報告する。定理文と定義差の脚注を確認した。反例構成の全証明は再検査していない。

## 12　Van Eck 数列

[Sloane, §8.3, pp.231–232, Thm. 8.2](https://ami.uni-eszterhazy.hu/uploads/papers/finalpdf/AMI_41_from219to234.pdf#page=13) の全非負整数出現と零の無限出現は別の命題である。後者は既知。[OEIS A181391](https://oeis.org/A181391) に Chaffin の $10^{12}$ 項計算があるため、ここでは特に初出の理由をどこまで短く記録できるかを評価した。

### B　上極限の係数と局所条件

**確かさは高い。係数の初出は未確認。** [第1巡の $\limsup a_n/\sqrt n\ge\sqrt2$](../research-round-1/04-09-11-12/van-eck-limsup-idea.md) は短く、単なる数値観察より価値がある。零位置 $z_j$ の差が次の項になるため、最終的な上界 $C\sqrt n$ から $\limsup\sqrt{z_j}/j\le C/2$。零の直前には互いに異なる初出値が並び $\liminf\sqrt{z_j}/j\ge1/C$。ゆえに $C^2\ge2$。OEIS の係数1を同じ材料で強めるが、Chen の補足資料2点は未照合。線形尺度の上極限も全値出現も残る。

[第11巡 §§3.5–3.6](../research-round-11/os-results/side-questions-number-theory/proof.md) の単一初期値への拡張と、1始まりで $a(n)+a(n+1)\ge n-C$ となる $n\ge2$ が高々 $3C-2$ 個という評価は、出現の直前位置が一意なことの応用である。有限初期語全般への拡張は $(0,1,1)$ で破れる。[第4巡の反復ブロック](../research-round-4/games/README.md) は、一度だけ現れる文字が二度目のブロックで距離を強制し、初出ならその文字は末尾に限るという正しい局所補題。[三項だけでは次項が決まらない例](../lean/workshop-api/VanEckWindow.lean) とともに、履歴のどの部分が必要かを明確にする。

### B　初出期限の反例と最良の有限係数　C　圧縮した統計での認証

**記録範囲は確か。係数は標本依存。** ここから0始まりとする。$m(N)$ は先頭 $N$ 項の最小未出値。[第6・7巡](../research-round-7/games/README.md) の2倍期限は $N=670$ で既に破れ、53の初出添字は1485。[第19巡](../research-round-19/games/README.md) の最良係数は添字でなく必要な**項数**から $1486/670=743/335$。[第20巡](../research-round-20/games/README.md) の $100\le N\le50000000$ でもこの係数が通る。$m(N)$ が一定の62区間では各先頭だけを確認すればよい。このような期限を全 $N$ に示せれば最小未出値が必ず増え、原問は肯定される。現状はその一様な仕組みがない。

[第2巡](../research-round-2/nim-van-eck/report.md)・[第3巡](../research-round-3/words-sequences/README.md) の5000万項では、零直後の初出は1、2、5のみ。零の最大間隔は27。[第12巡の候補](../research-round-12/candidates-12-16.md) の $t(d)\le d^2$ も $13\le d\le5000$ の検査である。文字ごとの等値対の内側に同じ文字が $s$ 個あれば $1-s$ を加える方法は、和が正なら $s=0$ の対があるという十分条件に基づく。[第10巡](../research-round-10/games/README.md) で距離161・1673に対し三次までのモーメントが同じでも零のない多重集合が存在した点は、集計の限界を実証する。時間分割を加えても第20巡の2分割・法256で2区間、4分割・法128で11区間の認証に失敗した。実際の出現は直接再生で確認できる。次は表の解像度を上げるより、再帰に特有の遮蔽対の並びを制限したい。

### B　法を固定した版の周期性　D　前周期の区別

[Sigrist, OEIS A352641, 2022年3月の原記録](https://github.com/oeis/oeisdata/blob/main/seq/A352/A352641.seq) は全ての法で最終周期になるかを問う。**この派生問への肯定証明は正しい。** [第11巡 §3.1](../research-round-11/os-results/side-questions-number-theory/proof.md) では現在値・時刻の剰余と各文字の最終出現時刻の剰余を記録し、未出現と剰余0を区別する。状態数は高々 $n^2(n+1)^n$。証明は初等的で、確認した同記録には一般証明がない。法ごとに履歴が変わるため標準列への移行はできない。

[第15巡の計算](../research-round-15/README.md) の $n\le300$ で $1,3,4$ 以外は定数1になるという観察は、原記録の $n\le10000$ に含まれる。[周期検査](../research-round-15/nt/p12_cycles_py.py) の前周期は**状態**のもの。法1では初回のみ未出現印があり前周期1、**出力は最初から0で前周期0**。法3、4の出力は前周期6、42、最小周期はいずれも7。内部状態の周期21、28と混同しない。全ての法 $n\ge5$ で定数1に至るかは、有限状態性だけでは決まらない。

### B　Gijswijt 関連の反例

[Chaffin ほか, Thm. 23・§6 Q12](https://cs.uwaterloo.ca/journals/JIS/VOL16/Sloane/CNC.pdf#page=23) が扱うのは curling number の規則である。[第11巡 §2.4](../research-round-11/os-results/side-questions-number-theory/proof.md) の初期語 $12$ で継続は $1211212\cdots$、予想の連結は $1211211\cdots$。第7項の相違は正しく、[同例の公開記録](https://www.trureturing.org/research/chaffin-sloane-gijswijt-merge-refutation/) も見つかった。反証しているのは初期語条件を緩めたときの厳密な連結等式。curling number 予想自体の否定や、後で合流する可能性の排除には使えない。

## 今回の追試範囲

Python 3.12.16（`-B`）、Apple clang 21（C++17、`-O3`）、Lean 4.36.0 を使用。次のリンク先の手順・実装を実行し、出力を照合した。古い全探索やクラウドの全履歴を一括再実行したという意味ではない。

- **09**　[基本構成](../problems/09-sun-prime-circle/verify_circle.py) 733円、[第2巡](../research-round-2/games-sequences/sieve_circles.py) の条件付き888円、[第3巡](../research-round-3/games/sieve_splice.py) 369円、[第1巡](../research-round-1/04-09-11-12/prime_flow.py) 188,000辺。[第8巡の記録](../research-round-8/games/README.md) を第6巡の101、102から再生し全辺を篩で検査。続く [延長器](../research-round-10-nov29/games/prime_circles10.cpp) は入出力先を作業用に変え、各段で検証を追加した。乱数器が二列で共通なので **1001、1000の順**に二行を渡すと保存された2001、2000の円にそれぞれ一致する。逆順では別の正しい円を得た。[第15巡の全辺分類](../research-round-15/games/prime_flex.py) 754,993件、[合同式](../research-round-17/09-prime-circle/check_congruences.py) 192件と接合33,777件、[第18巡](../research-round-18/games/rough_packing.py) 12条件各6円、[第19巡](../research-round-19/games/circle_overlap.py)・[第20巡](../research-round-20/games/max_common.py) の共通辺を再検査。[第17巡](../lean/round17/Audit.lean) は Kernel・Sieve・Splice の3ファイルに対応する公理検査7件。派生問では [有限体のDFS](../research-round-11/os-results/side-questions-number-theory/checks/2-recompute.py) 78呼出しで0円、[五種類の和](../research-round-15/nt/p09_sun39_even_5sum.py) は偶数2,498件。
- **10**　[verify.sh](../output/open-math-os/problem10/verify.sh) の全15ファイルを再ビルドし、表示された依存公理は標準の範囲。[偶奇検査](../research-round-11/gpf-tribonacci/check_parity.py) は三成分が1000以下で2を含む84,169件、最長11回。別の例で13回。[例1.5の独立計算](../output/open-math-os/problem10/example.py) の周期と商の個数も一致した。別環境の Mathlib 依存版は再ビルドしていない。
- **11**　[第10巡の倍増差](../research-round-10-nov29/games/stanley11.cpp) 全65,521点、$a_{131072}=549072914$。[第12巡の列生成](../research-round-12/stanley_terms_06_11.cpp) の出力を [第15巡](../research-round-15/games/delayed_endpoints.py) と [第18巡](../research-round-18/games/stanley_rectangle.py) に入力。[第19巡](../research-round-19/games/distinct_holes.cpp)・[第20巡](../research-round-20/games/old_holes.cpp) の異なる穴の集計、[modular set](../research-round-15/nt/p11_modular_n36.cpp) の全範囲と [Python 版](../research-round-15/nt/p11_py_crosscheck.py) の $N\le15$ も確認した。
- **12**　[零間隔](../research-round-2/nim-van-eck/zero_gaps.py) と [初出順位](../research-round-3/words-sequences/discovery_gaps.py) 各5000万項、[モーメント](../research-round-10/games/van_moments.py)、[第12巡](../research-round-12/check12.py) の2000万項、[第19巡](../research-round-19/games/sharp_deadline.cpp) の41区間、[第20巡の直接・圧縮検査](../research-round-20/games/README.md) の62区間を再生。[法300までの検査](../research-round-15/nt/p12_a352641_n300.cpp) と法30までの Python 版、[第4巡の局所定理](../research-round-4/games/VanEckReturn.lean) と [三項の反例](../lean/workshop-api/VanEckWindow.lean) の Lean 検査も通過した。
