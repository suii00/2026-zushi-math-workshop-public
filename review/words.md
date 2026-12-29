# 05〜08　語の回避と数え上げを再評価する

2026-12-24。編集評は成果の使い道を示す。S は独立発表を強く推すもの、A は研究者と共有したいもの、B は有用なノート、C は探索記録、D は今回訂正の対象にした旧記述。確かさと既報性は別に示す。以下の検算と文献照合は AI によるもので、人による査読や初出の認定は含まない。

**最初に読みたいのは07のブロック列の定理。** 文字数だけをそろえ、順序を自由にしても、長い語にはその長さのほぼ半分の種類の平方がある。少ない種類の窓しかないなら今度は普通の周期が生まれる、という証明がよい。下に二次の誤差が本当に必要となる例も付けた。05の同時回避、07の単峰語、08の閉路による不可避性も、それぞれ別の手法として共有を勧める。**08の存在問題には12月17日付の外部肯定解の報告がある。** 以前の「未解決」は各巡で調べた範囲を表す。

平方・立方の周期は等分した一つのブロックの長さ。アーベル冪では各ブロックの文字ごとの個数が一致する。07の $\theta(w)$ は現れる非空のアーベル平方を**文字列で**区別して数える。同じ平方の複数の出現は一つ、文字数が同じでも語順が違えば別々に数える。

## 05　四文字で同じ二語を混ぜた因子を避ける

[Bulteau–Jugé–Vialette §5、著者版 p.15](https://igm.univ-mlv.fr/~juge/papers/tcs2023.pdf#page=15) の予想は全半長の回避。五文字については [Davies の報告](https://hexagonmath.org/2612.01822v1) を [MathWorld の紹介](https://mathworld.wolfram.com/SquarefreeWord.html) と [Amarilli の問題表](https://a3nm.net/work/research/questions/) で確認した。原稿本文・証明コードを直接確認できず、四文字への適用可能性は保留した。

### A　通常平方との同時回避　｜　証明と数値を確認、同条件の先行例は未確認

[第20巡](../research-round-20/words/shuffle.md) では半長2以上の通常平方と半長437以上の shuffle square を同時に除く。長さ $m$ の有限許容語数は定数倍の $3.717^m$ 以上。通常平方の禁止を、**許容語に現れ得る shuffle square の種類を減らすためにも使う**のが面白い。[Bukh–Zhou 補題18・19、p.9](https://arxiv.org/pdf/1307.0088#page=9) の正規形を使い、二つの部分列への割当てを Dyck 道で読む。谷の直前の文字を残すと次の上昇列の選択肢が減る。谷をまたぐ $abab$ まで禁じた母関数と、[第19巡の有限グラフ](../research-round-19/words/shuffle.md) の成長率との差が証明の余裕になる。

初回以外の上昇列の個数 $f_j$ は $f_0=1,f_1=3,f_2=12$、以後 $f_{j+1}=3f_j+3f_{j-1}$。初回だけ先頭の同字列を長さ1〜3で別扱いする点も必要である。グラフは接尾辞を直接調べる方法でも作り直した。半長2〜7の通常平方を終端とし、各接尾辞のうち禁止語の真の接頭辞でもある最長のものへ移ると92,929状態。10字延長数を重みとする最小成長比は $259323/69686$、最大重みと最小重みの比は $655776/148547$。有理数の尾の検査で437の余裕は約 $2.30\times10^{-5}$。底を3.719に固定した比較では内部値12,000から478へ下がる。437は十分条件であり、**同じ文字の連続すら全面禁止していない**。次は半長1を除いたときの許容語の成長率と、その言語内での禁止語数を同じ重みで比較したい。

**B　長い因子だけの回避。** [第11巡の局所補題](../research-round-11/os-results/side-questions-games-words/proof.md) と[半長46の有理数化](../research-round-15/words/p05_rational_lll_N46.py) を経て、[第18巡](../research-round-18/words/shuffle.md) は半長14以上、または特定の隣接対 $00$ も禁じて半長88以上を保証する。両条件を追試した。既知の [He–Post 定理5.1、p.20](https://arxiv.org/pdf/2512.12077#page=20) の指数上界と [Bui–Rosenfeld §2、p.4](https://arxiv.org/pdf/2410.19654#page=4) の禁止接尾辞を消す議論から、十分長い場合の存在は自然に出る。数値化と局所条件への移植が読みどころ。14と437は短い因子に課した条件が異なる。

### A　固定点の全因子に対する幅の証書　｜　全層を再生、比較元の直接照合は保留

同一語の一方の文字を先にキューへ入れ、もう一方で順に取り出す。キューの最大長が幅である。[第1固定点の幅33](../research-round-9/words/handoff.md) と[第2固定点の幅35](../research-round-15/words/handoff-05.md) で、空に戻る非空経路がない。幅を固定すれば因子の長さは無制限で、特に同じ半長までの全因子を排除できる。[先読みの期限と分岐点の証書](../research-round-6/shuffle/certificate.md) は他の置換語にも転用できる。成功し得る経路を過大に含むグラフで閉包を示すので、グラフ上に経路が残った場合には実際の反例か再確認が要る。

第1は1,378,942,744状態、第2は702,645,321状態を C++ で再生し、ともに完了0。Lean による幅33・35での検査は初期辺・低層に限られる。[短報定理1](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/shuffle-bounded-width.pdf) の幅30は今回外部取得できず、比較は保存された記録による。[位相が決まる最短長10](../research-round-2/words/README.md) と[飛ばし読み](../research-round-3/words-sequences/README.md) は B の補助観察。**幅制限の固定点と長因子回避の存在証明は別々の語**であり、二つを足して全長にできない。

### B・D　認識問題と典型的な削除距離

- **B、原典の帰着の読み直し。** [原典定理2、p.9](https://igm.univ-mlv.fr/~juge/papers/tcs2023.pdf#page=9) と [p.15 の帰着の向き](https://igm.univ-mlv.fr/~juge/papers/tcs2023.pdf#page=15) を照合した。可変アルファベットで、充足可能と対応するのは「含む」側。両端と所属を証人にできるからこちらが NP 完全で、補言語「含まない」は coNP 完全。後者の NP 完全性を無条件に否定したことにはならない。帰着内部の全ガジェットまでは再証明していない。
- **D、旧版の定数を訂正。** [第11巡の距離の証明](../research-round-11/os-results/side-questions-games-words/proof.md#L491) で一様な正の偶数長の二進語の両文字数が奇数となる確率は **常に $1/2$**。一ビット反転が偶偶と奇奇を一対一に対応させる。旧版の $1/4$ を直しても結論は保たれる。奇数長で1削除、偶数長で高々2削除で済む確率が1に近づくことは [He–Post 系1.3、p.2](https://arxiv.org/pdf/2512.12077#page=2) に接頭辞を使う証明まである。

## 06　三文字で半長2以上のアーベル平方を避ける

[Mäkelä §8、Problem 1](https://algebra.fi/keranen/ias2002/NewAbelianSquare-FreeDT0L-LanguagesOver4Letters.html) は [Rao–Rosenfeld の Question 2、p.2](https://arxiv.org/pdf/1507.02581#page=2) に対応する。[同著者の別稿の定理10、p.16](https://arxiv.org/pdf/1511.05875#page=16) は周期 **5より大きい** ものを避ける無限語を与える。こちらの局所制約や有限語から周期2〜5まで同時に避ける無限語の有無は決まらない。

- **B　各文字に必要な偏り。** 同じ長さの二因子で指定文字の個数差が高々1なら「平衡」と呼ぶ。[二文字に平衡を課すと最大長15](../research-round-18/words/cuts.md)、[一文字なら37](../research-round-19/words/balance.md)、[一文字について長さ3の因子だけに課しても45](../research-round-20/words/README.md)。全て追試した。最後の条件で長さ45の語が24個、46では0。従って長さ46のどの窓でも各文字ごとに、わずか3文字の因子同士で個数差2以上が要る。計算を探索時の局所判定に変えられる点がよい。異なる文字で同じ因子対を使えるとは限らない。15は偶数位置で二文字の偶奇を追う短い証明があり、37・45は有限列挙に依存する。三つの定数の既報性は未確認。
- **B　Keränen の85文字種語からの符号化。** [文字ごとの一様長1〜10](../research-round-15/words/README.md) と[隣接対ごとに独立な長さ1〜3](../research-round-9/words/README.md) を再検査した。後者は先頭34辺を通す符号があり、35辺で全滅する。[別の開始位置の34辺](../research-round-14/README.md) と区別したい。特に[長さ2の対符号](../research-round-15/words/p06_keranen_parikh_obstruction.py) はブロック境界の文字数比較で色名を除き7候補に絞り、112通りの語順を内部の切れ目で全て排除する。整列だけの検査が不十分な実例として残したい。既報性は未確認で、任意長や任意の元語に及ばない。
- **C　延長と接合。** [Keränen の公表語](https://algebra.fi/keranen/StructuresGraphicsMusic.html) の長さ25,379は著者の成果。[編集](../research-round-1/05-08/README.md)・[切断と接合](../research-round-4/words/README.md)・[符号長4を許す近傍](../research-round-10/words/README.md) は次の探索で同じ範囲を省く資料。全接合は今回再生していない。候補数には同じ語を生む複数の操作を含む。
- **B　加法平方の既報再現、C　加法立方の有限例。** [第11巡の六整数の構成](../research-round-11/os-results/side-questions-games-words/proof.md) は Shallit の旧版に帰属し、当時の Lean 一式は収録されていない。[Gabrić–Shallit v3、p.1](https://arxiv.org/pdf/2611.24441#page=1) には五整数と四整数の予告、[Liu–Liu 定理1.1、p.1](https://hexagonmath.org/pdf/2612.04047v1#page=1) には四整数による具体的な構成の報告がある。外部証明は未再検証。第15巡で二つの三元集合について再生した長さ600の加法立方回避も有限例。いずれも和の一致を扱い、Mäkelä の三文字での問いに直接答えない。

## 07　二進語の相異なるアーベル平方数

[Fazekas ほか v1、予想1、p.1](https://arxiv.org/pdf/2604.23188#page=1) は任意の長さ $n$ の二進語で $\theta(w)\ge\lfloor n/4\rfloor$ を問う。[Schubr 第2版の要旨](https://research.luminaryoddities.org/LO-2026-0267/v/2) は少数文字の個数4〜8と、高々8ランの場合の型数の下界を報告する。文字数ベクトルでまとめる型数は文字列の種類数以下なので、後者は同じ範囲の通常の下界にも効く。以下の無制限のラン数、加法定数、正確な個数は個別に比べる必要がある。

### A　01 と 10 の連結語の全因子で最小語を分類　｜　全長で Lean 証明、初出は未確認

[最小語と例外](../lean/problem07-balanced-blocks/README.md)。長さ $n\ge1$ で $\theta$ の最小値は $\lfloor n/4\rfloor+\lfloor(n-1)/4\rfloor$。長さ5では10語が最小値を取るのに、長さ6以降は交互語だけに絞れる。完全な $k\ge4$ ブロックが非定数なら、4ブロックの初期検査、遅い切替で生じる平方、その後の偶数個のブロックからなる接尾辞から $k+1$ 種類以上が得られる。内部が交互語でも端で交互性が崩れれば長さ2と6が加わる。この余裕が両端の切り方によらず等号を排除する。

[Lean の主定理](../lean/problem07-balanced-blocks/BalancedBlocks.lean)は同じ長さの全候補との比較から、例外を含む最小語の集合を両向きに決める。[独立検算](../lean/problem07-balanced-blocks/check.py)は長さ24まで。以下の一般評価のうち 01 と 10 の場合を鋭くした。全二進語では 000100 の平方は 00 だけで、同じ最小値の式は使えない。

### A　同じ文字数のブロックを連結する定理　｜　証明を確認、周期抽出は既報、結合した評価の初出は未確認

[第19巡](../research-round-19/words/abelian-period.md) から[第20巡](../research-round-20/words/period.md) にかけて、長さ $p$ の同じ文字数ベクトルをもつブロックの列の任意の長さ $n$ の因子で

$$
\theta(w)\ge (n-p^2-3p+2)/2
$$

を得た。文字の種類数に依存せず、係数 $1/2$ は単色語で鋭く、$p=2$ の交互語でも改善できない。二進語の予想は $n\ge2p^2+6p-7$ なら従う。任意の二進語にこの大きさの $p$ を保証する議論はない。

ブロックを一文字とみなし、偶数個の連続ブロックを数える。窓数が少なければ両端を少し切ると周期的になり、今度はブロックの途中から始まる普通の平方を数えられる。前半の既報範囲は明確で、[Khrystik 定理4.2、p.6](https://arxiv.org/pdf/2605.00141#page=6) に全長を $m$、窓長を $k$、窓数を $D<\min(k,m-k+1)$ として適用すれば、両端の損失と中央の周期の和は $D$ 以下になる。独立に伝えたい箇所は、元の語に戻すと最小周期が縮む場合を分け、縮まない場合は整列した長さの一部を位相の異なる普通の平方で**置き換え**、重複を防ぐ部分である。第20巡の検算で位相の算術333,060組および二進ブロック列353,952組を再確認した。

#### 評価のための追加例　任意のアルファベットなら二次の損失は必要

ここからは今回の検討で得た例で、初出は未確認。偶数 $p=2s\ge6$ ごとに、相異なる $p$ 文字を一度ずつ含む $p$ 個のブロックを連結し、$n=p^2$ で **$\theta=n/4$** とできる。従って $n/2$ から一様に引くべき量は少なくとも $p^2/4$。文字の種類数も増やすので、二進語での必要性は残る。

文字を二組に分け、各組を一度ずつ並べた長さ $s$ の語を $A,B$ とする。下添字で左巡回量を表す。第 $i$ ブロック（$0\le i<2s$）は

$$
A_i B_{i+\lfloor i/s\rfloor}
$$

の中央で隣り合う二文字を交換したものとする。巡回量は $s$ を法とする。交換を戻せば両方の巡回量が読めるので全ブロックが異なる。

任意の切れ目までの文字数ベクトルは $q\mathbf1+V$ と書ける。$q$ は完了ブロック数、$V$ は次のブロックの長さ $0$ 以上 $p$ 未満の接頭辞の文字集合を表す0–1ベクトルで、語末では $V=0$。平方の左端・中点・右端では文字数ベクトルが等差だから、$V_0+V_2-2V_1$ の全座標が等しい。定数が偶数なら、$V$ が全1になることはないので定数は0、三つの集合は一致する。奇数なら両端が補集合となる。だが長い方の接頭辞が $s$ より長ければ $A$ の文字を全て含み、短い方にも $A$ の文字がある。両方が長さ $s$ ならそれぞれ $A$ の文字を $s-1$ 個含み、やはり交わる。

空でない同じ接頭辞集合は高々二つのブロックにしか現れない。長さが $s$ 以下なら $A$ の非空の真の巡回区間から $A$ の巡回量が、$s$ より大きければ同様に $B$ の巡回量が読める。各巡回量は二度ずつしか使わない。従って平方の三切点は全てブロック境界である。逆に連続する $2j$ ブロックは全て平方で、最初のブロックまたは長さが異なれば別の語になる。よって

$$
\theta=\sum_{j=1}^s(2s-2j+1)=s^2.
$$

$s=3,\ldots,14$ で全ての開始点と半長を照合した。[検算](block_squares.py) はルートで `python3.12 -B review/block_squares.py` と実行する。追試では第 $i$ ブロックの生成後に各文字 $x\in\{0,\ldots,p-1\}$ を $(2n+1)^x$ に置き換え、接頭和 $F$ に対し $F(a)+F(a+2h)=2F(a+h)$ を満たす全 $a\ge0,h\ge1,a+2h\le n$ を列挙すればよい。桁上がりはなく、該当するのは $a,h$ ともに $p$ の倍数の組だけである。

### A　各文字のラン長が弱単峰な語　｜　本文の証明と有限検算を確認、初出は未確認

[第17巡の草稿](../research-round-17/07-abelian/unimodal.md) は、同じ文字の連続区間の長さが各文字ごとに広義増加してから広義減少する場合に、ラン数も山頂間の距離も制限せず原予想の下界を証明する。$0^{2r+1}1\,0^{2r+1}$ で等号。意外なのは左右・中央の三領域で同じ長さの組が重複しても、**三領域全てで数え得る組は高々一つ**に絞れること。特に組が $(1,1)$ なら交互部分の平方を三重に数えかねない。山をまたぐ新しい長さの平方を、累積文字数差が中央の値に達する位置から作る工夫が効く。交互部分が短いときは長いラン自身の余裕で補う。この二段の補償が草稿の中心である。

長さ16までの30,427語と離れた山を持つ1,250例を再生し、山をまたぐ追加分の保証が正の例は334件。[Lean の範囲](../lean/round17/README.md) は山をまたぐ構成と加算など。全ての型別評価まで検証したとは読めない。発表前には、三重に現れる型と $(D,1)$ の数え分けを一つの具体例で図示し、各集合が交わらない理由を図に対応させたい。

### A・B　挿入で失う平方とランの数え分け

- **A　挿入で線形個減る。** [対称な7ラン](../research-round-10/words/defect-proof.md) から[非対称な奇数中央](../research-round-12/verification-07.md)・[偶数中央](../research-round-15/words/even-ends.md) への拡張。$01\,0^a1^d0^b\,10$ で偶数 $d\ge4$ を1増やした増減は $2-\min(a,b)-\max(0,2-|a-b|)$。例えば $a=b$ なら一字挿入で $a$ 種類も減る。挿入に伴う損失を定数で抑える方針への反例となる。中央以外の単独の1の使用数で分類する証明を確認し、11,700組と偶数中央4,032組を再生。7ランの一般下界だけからは得られない。挿入感度自体の文献上の優先権は未確認。
- **B　周期語の一か所の欠陥。** [両端が自由な反復](../research-round-9/words/README.md) と [一つの1ランを一字伸ばす場合](../research-round-15/words/central-defect.md)。後者は1ランが4本以上なら任意位置で $\lfloor n/4\rfloor+1$。無傷の片側から取る普通の平方に、欠陥をまたぐものと偶数ランを囲むものを足す。中央付近を含む65,664組を追試。端の0ランは任意であり、単峰語の定理だけでは全範囲や加法定数を回収できない。
- **B　任意の7ランと平衡語。** [第4巡](../research-round-4/words/README.md) は任意の7ランで同じ加法定数1を狙う強い計算候補。算術式の充足不能と実際の因子集合への接続には別の検証が要る。三ソルバーを今回は再実行していない。[平衡二進語の同一始点版](../research-round-18/words/cuts.md) は [Fici–Mignosi–Shallit 補題13、pp.11–12](https://arxiv.org/pdf/1701.00948#page=11) の偶奇判定と鳩の巣原理で直ちに出る。9,178語で追試した。短い解説に向く。

### B　原稿の等号条件と最小化語の訂正　｜　具体例は原典にも載っている

[第11巡の反例](../research-round-11/os-results/side-questions-games-words/proof.md) のうち、`abab` の平方はそれ自身だけ。2026年版の予想4の等号条件を破るが、[同稿の表1、p.2](https://arxiv.org/pdf/2604.23188#page=2) に既載で、[2014年の予想4、§3.4](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume04/Issue03/DagRep.4.3/DagRep.4.3.pdf#page=36) は長さ4を除外する。[長さ5〜19の検査](../research-round-15/words/p07_asm19.cpp) は後者に関する有限の証拠にとどまる。

[定理8(b) と表2、p.4](https://arxiv.org/pdf/2604.23188#page=4) を並べると、ちょうど三つの a を含む最小化語のうち、定理の列挙から漏れる長さ6の4語と長さ7の `bababab` は**全て同じ頁の表にある**。長さ4では `aaba` と `abaa` も該当。予想1や定理8(a) の下界は破らない。

**D　旧版の形式化範囲の説明。** [Lean の最終命題](../research-round-15/lean/Problem07_ThreeAMinimizers.lean) は長さ8以上の非連続の場合に計数式 `total3aClean` が目標を超えるという算術で、文字列の個数との対応を含まない。この部分は手で補える。二つの a を含む平方 $b^u a b^g a b^v$ の条件は $|u-v|\le g$ と $u-v\equiv g\pmod2$。偶数なら差 $0,\pm2$、奇数なら $\pm1,\pm3$ の使える部分を取り、同じ内部間隔 $g$ を二か所で使うときは各対角線で長い方までを数える。各対角線の始点は固定なので重複が消える。[Python 検査](../research-round-15/words/p07_3a_verify.py) も、逐語的な一致は長さ11まで、算術下界との比較は18まで、式による分類は25まで。旧冒頭コメントの30までには達していない。

## 08　アーベル立方が有限種類の二進無限語

**外部更新。** [Rao–Rosenfeld §3、Question 3、p.5](https://arxiv.org/pdf/1507.02581#page=5) と [Fici–Puzynina、Problem 21、p.14](https://arxiv.org/pdf/2207.09937#page=14) の問いは同値である。有限アルファベットなので、現れる立方が有限種類であることは周期に一様な上界があることと同じ。[Uyar の原稿、2026-12-17、定理1・2、pp.1–2](https://www.aliuyar.dev/papers/math/binary-abelian-cubes.pdf?v=747e9268#page=1) は、四文字の CCSS 固定点を接頭辞の偶奇を記憶して読み、周期10,000以上を全て避ける二進無限語を報告した。一方で同じ固定点への通常の非自明な射では周期が非有界になるという。[著者の公開状況](https://aliuyar.dev/math/binary-abelian-cubes/) は人の査読待ち。今回外部 Lean は再生していない。存在の報告と、周期3以上まで下げられるかは区別する。

### A　三文字の Dekking 固定点の短い二進像　｜　証書を全て再生、同じ元語と範囲の既報は未確認

[一様長8以下](../research-round-19/words/codes.md) と[各文字独立に長さ1〜3](../research-round-20/words/codes.md) のどちらでも、像に任意に大きな周期の立方が現れる。有限個の射を調べた結果だが、各射に対する結論は無限の周期に及ぶ。四文字の CCSS と三文字の Dekking の混同に注意したい。

[第18巡の閉路補題](../research-round-18/words/handoff-08.md) の鍵は四つの切れ目の近傍と隣接ブロックの文字数ベクトル差を状態にすること。文字数行列 $P$ の核に二つの差が入れば、像での長さと文字数が同時にそろう。長さの異なる三ブロックも使える。補正半径 $R$、局所半径 $K=\lceil R/2\rceil$ なら $3K\ge K+R$。同じ状態への復帰後も局所情報が足り、長さ $h>R$ は少なくとも $3h-2R>h$ まで増える。この帰納が、[有限世代の持ち上げ](../research-round-10/words/README.md) と決定的に違う。一様の全66方向と、非一様を含む108閉路・729行列・2,744射の被覆を再生した。

[Rao–Rosenfeld 命題9、p.12](https://arxiv.org/pdf/1511.05875#page=12) は拡大部分空間と核との交わりが零という条件を使う。ここでは元の置換行列の全固有値の絶対値が1を超え、二進像への $2\times3$ 行列には核が残る。そのまま既知の判定法を適用できない点に価値がある。次は長さを延ばすたびに列挙し直す代わりに、任意の整数方向で復帰が強制されるかを問いたい。

**D　旧版の符号の訂正。** [第15巡のずれの式](../research-round-15/words/p08_dekking_spectral_drift.py) の $\Delta\pi'=\alpha(d^2-de+e^2)$ は正しいが、非零方向で常に正なのは括弧内である。実際に再生した $(8,3)$ の二つの差は $49,0$。後続の閉路検証は符号を含めた差を照合しており、この誤記に依存しない。

### B　有限例　｜　与えた語を確認、最長性は未確認

[長さ3,749の語](../research-round-1/05-08/README.md) は周期3〜1,249の全2,334,384組で違反0。上記の原典 p.5 の長さ2,500の例より1,249文字長く、閾値3の比較として意味がある。**C** の[局所延長](../research-round-15/words/README.md) も、連続 $r$ 文字を $r+1$ 文字に置き換える $0\le r\le12$ の全61,252,272操作を再生し、生存0、最初の違反周期の最大281を確認した。別の語や二か所の変更には適用しない。

## 再検算の手順と調査範囲

リポジトリ直下、Python 3.12.16、C++17、Lean 4.36.0 で検査した。主な再生手順を示す。幅の証書は展開先に空きが必要で、再探索は不要。歴代の中間値、過去ログの全件、外部プログラムの全てを再実行したわけではない。

```sh
set -e
work=$(mktemp -d)
for f in 15/words/p05_rational_lll_N46 18/words/shuffle_growth 20/words/shuffle 18/words/cuts_check \
  19/words/check_balance 20/words/triples 15/words/p06_keranen_parikh_obstruction \
  12/verify07_unequal 15/words/even_ends 15/words/check_central_defect \
  15/words/p07_3a_verify 17/07-abelian/check_unimodal 20/words/period \
  15/words/p08_dekking_spectral_drift 20/words/check_codes
do
  python3.12 -B "research-round-$f.py"
done
python3.12 -B research-round-7/words/replay_width.py 33a
python3.12 -B research-round-15/words/replay.py
python3.12 -B research-round-18/words/verify_cycles.py research-round-19/words/combined.jsonl
seed=research-round-1/05-08/08-word-3749.txt
python3.12 -B research-round-1/05-08/verify_08.py "$seed"
c++ -std=c++17 -O3 research-round-9/words/check_obstruction.cpp -o "$work/check"
"$work/check"
for f in uniform p07_asm19 splice_cube
do
  c++ -std=c++17 -O3 "research-round-15/words/$f.cpp" -o "$work/$f"
done
for l in 1 2 3 4 5 6 7 8 9 10; do "$work/uniform" "$l" 0 85; done
"$work/p07_asm19"
for r in 0 1 2 3 4 5 6 7 8 9 10 11 12; do "$work/splice_cube" "$seed" "$r" "$work/edit"; done
python3.12 -B research-round-15/words/check_splice.py
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
mod=Problem07_ThreeAMinimizers
lean -o "$work/$mod.olean" "research-round-15/lean/$mod.lean"
(cd "$work" && LEAN_PATH=. leanchecker "$mod")
```

文献は著者名・題名に加え、shuffle-square-free と four letters、Mäkelä と aa2f、few abelian squares と runs・abelian period・finite Morse–Hedlund、binary abelian cubes と period・Dekking を組み合わせ、原論文・著者サイト・公開草稿を照合した。日付や版が重要な主張は上記の参照先に限る。検索で同じ結論が見つからないことだけで新規性を認定していない。
