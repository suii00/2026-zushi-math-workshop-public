# 問題01〜04　ゲームの証明と反例を読み直す

2026-12-24。公開版 `05f4401` の初期ノート、第1〜20巡、問題02・04の集中研究を対象にした AI による評価。**S** は独立した発表を強く推すもの、**A** は共有、**B** は研究ノート、**C** は探索、**D** は要訂正。等級には問いの重要性、意外性、他の局面にも使える方法かを反映した。「確かさ」は記載した範囲の数学的な判断で、人による査読も初出の保証も含まない。P を手番側の必敗局面、N を必勝局面とする。

**最も短く伝わるのは、01の六頂点で山を倍にすると勝敗が逆転する例。最も発展性があるのは、03の等山6と04の固定山27。** 03では等しい二山の影響を無視できなくなる最初の高さを決め、04では一つの勝敗に剰余計算を埋め込んだ。01の周期96には公表予想への直接の反証と、なぜ予想の3倍になるかという説明がそろう。分野別の一次審査ではこの4件を独立発表候補とした。今回は、期間を左右する一般法則、未分類の等山への拡張、計算量の既報との差がそれぞれ次の課題となる後三者を A とした。いずれもワークショップの四つの一般分類は残す。

## 01　六山 Circular Nim と周辺の三つの問い

[出題元の参考文献 Kadam–Dufour–Heubach §8、p.29](https://arxiv.org/pdf/2604.02587#page=29) の Open Problem 3 は隣り合う三山と孤立した一山。孤立山を除いた三山の Grundy 値と孤立山が等しいことがこの四山の P 条件になる。六山全体、三山の値、不変ベクトル、一般の単体複体の問いを分けて読む。

### S　倍加の逆を崩す六頂点

**確かさは高い。原文が残した方向に対する反例。** [Ehrenborg–Steingrímsson、Question 9.1、p.30](https://www.ms.uky.edu/~jrge/papers/Simplicial_Nim.pdf#page=30) の問いのうち、[Horrocks、Question 29、p.12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r84/pdf/#page=12) が五頂点で反証したのは P から倍の P への含意で、同じ頁で逆を未決としている。今回の検索ではその逆の解決を別稿に見つけていない。

頂点 $0,\ldots,5$、辺 $03,13,04,14,24,05,15,35$ を極大面とする。三角形があっても三頂点を一緒には動かせない。全山1は頂点4を空にして P へ行ける。一方、**全山2は P**。どの後続局面も $\{0,1,2\}^6$ 内だから729局面の帰納だけで普遍命題を否定できる。全山の高さすら同じ例で、倍加後にだけ可能になる応手の効果を示す。[第11巡の発見](../research-round-11/os-results/side-questions-games-words/proof.md)にある旧証書は未同梱だが、[第15巡の Lean 証明](../research-round-15/lean/Problem01_DoublingConverse.lean)が通常の合法手から結論まで通る。

石数順に、各局面から既知の P に移れるかを座標ごとの大小と変更した頂点の集合で独立に判定した。P は70局面で、上の三つの判定も一致。[全グラフ検査](../research-round-15/games/p01_minimality_all6.py)では六頂点八辺でちょうど二同型類。**この最小性は単純グラフの複体で倍加前の座標を0か1に限る。** 任意の高さや高次元の面を許す最小性には使えない。短報ではこの限定を定理に入れ、両例で葉が果たす役割を次の問いにしたい。

### A　Auxiliary Nim での周期32の反証

**確かさは高い。既報の一般定理より具体的に踏み込んでいる。** [Boros–Gurvich–Ho–Makino、予想5と表、pp.17–18](https://arxiv.org/pdf/1504.06926#page=17) の中央1、端24では欠損 $\delta=1+24+c-G(1,24,c)$ が十分先で32周期となるはずだった。表の最初の相違は $c=458$ で記載2、実際16。決定打は任意の $t\ge0$ に対し $c=508+96t$ と $540+96t$ でそれぞれ2、6となることで、開始点を遅らせても直せない。一般の偶数性の主張は別に残る。

[計算と周期証明](../research-round-1/01-proof/README.md)は最小周期96と最早開始410まで与える。[短報の第3節](../problems/01-circular-nim/period-96-short-note.md)では同じ入力が32列ごとに戻っても未使用値の一つが $17\to21\to19\to17$ と巡る。これが数表の訂正を論文にする理由になる。[Askgaard、定義2・定理1、pp.2–3](https://math.colgate.edu/~integers/vg3/vg3.pdf#page=2) の加法周期性はこの数値を指定しない。[Beideman–Bowen–Müyesser、定理4・補題13、pp.15–18](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=15) の奇数端と偶数端の議論でも端24の反証は確認できなかった。照合した予想は arXiv 版。出版社版の当該ページと正誤表は未照合。

**B　上位の行で不要になる手。** [第18巡](../research-round-18/games/README.md)の $25\le b\le120$ では24行の3位相で値が変わる着手先はその場所の mex に影響しない。他の候補を固定して一つ足すとき、元の mex と同値の候補だけが結果を変えられるからである。[第19巡](../research-round-19/games/README.md)の2冪端の末尾は既知定理の応用、[第20巡](../research-round-20/games/README.md)の偶数端120以下の分類は右端について無限範囲を扱う。検算は強い。特定の局面だけで手を外すことと、全局面の手を変更して再帰し直すことは異なる。例外12、48が続く条件は未確定。

### A　六山で奇数総数が出る仕組み

**確かさは高い。原問への直接の部分解。** [第2巡](../research-round-2/nim-van-eck/report.md)の総数19で48例、[第3巡](../research-round-3/games/01/proof.md)の四無限族から、六辺での着手先を長方形で覚える方法が生まれた。[第6巡](../research-round-6/games/README.md)で壊れた幅と周期を拡張し、[第10巡](../research-round-10/games/README.md)では周期8の入力から16が生じる仕組みを追った。[第15巡](../research-round-15/games/README.md)では $(a,b,c,u,e,v)$、$a,c\le1,\ e\le3$ で勝敗の最小対角周期64が初めて現れるのは $b=12$。$(1,12,1,151,1,143)$ は N、$u,v$ をともに32増やすと P。この差が64歩おきに再現するので32以下の2冪周期を排除できる。境界表の有限検査を全域に拡張する部分には帰納を使う。この方法からさらに導ける結論を末尾に分けた。

### B　SetNim 予想2の読みと反例

[予想2・脚注6、p.29](https://arxiv.org/html/2604.02587v1#S8) の不変ベクトルを著者が使う非零の方向と読む。[第5巡](../research-round-5/setnim-conjecture2/AUDIT.md)の $K_{2,3}$ は一方の二山が等しく、他方の三山の XOR が0のときに限り P。等しい二山をともに消すと、非零不変方向を持たない通常の三山 Nim が残る。零ベクトルを存在の証人に認める読みなら命題は自明に真。非零の読みで反例の確かさは高いが、親の勝敗式は [Ehrenborg–Steingrímsson、系6.3、p.18](https://www.ms.uky.edu/~jrge/papers/Simplicial_Nim.pdf#page=18) の直接の適用。縮約の定義を明確にする短い指摘として有用である。

## 02　Gale’s Nim の分類と機械の能力

[Nowakowski、A8、印刷p.63、PDF p.9](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=9) の未決範囲は、全四山が相異なり、どれも2より大きい場合。正の山が一山だけ残れば終局。この条件で見ると、最大の数値と原問に近い成果が分かれる。

**A　固定差を覆う周期と MOD3。確かさは高い。** [第18巡の対合](../research-round-18/gale/README.md)では固定二山 $2\le a<b$ の補完値が周期の剰余類を固定点なしに対にする。このため周期は偶数になる。[第19巡](../research-round-19/gale/README.md)から[第20巡](../research-round-20/nim/README.md)の発展がよい。$(a,b,c,c+k)$ を P にする $b$ を求めるには、各 $b$ が差 $k$ を作る剰余類を数える。補完の一意性で重複がないため、密度の和が1なら共通周期の全点を覆う。これが $2\le a\le7,\ 1\le k\le6$ の全36組で成立し、最良の共通最終上限が36。例えば $(4,36,c,c+6)$ は $c\ge24518$ で $c\equiv3013\bmod3072$ のときだけ P。$c=24517$ で同じ剰余にもかかわらず36を超えるので、長い過渡部を無視できない。一般の固定差での有界性が次の問い。

[頭 $(6,7)$ の還元](../research-round-16/gale/GameCounting.lean)では $z=6$ から入力桁 $x$ ごとに $z\gets4z+x$ とする。$(6,7,8z+2,8z+7)$ は1の個数が3の倍数のときだけ P。こちらは全入力が A8 の難しい範囲に入る。後述の Smolensky の定理から、素数 $p\ne3$ で $\mathrm{AC}^0[p]$ の判定を排除する。二つの応用について同じ定式化の既報は未確認。

**B　固定二山の分類。確かさは高いが重複がある。** [頭が0〜7の全64組の Lean 証明](../research-round-16/gale/README.md)は尾二山が無制限である点が強い。下位行と既出値の有限幅の窓を保存する方法は前記 Askgaard 定理1でも説明できる。加えて [Schubr、公開第2版、2026-12-21、要旨](https://research.luminaryoddities.org/LO-2026-0672/v/2) が固定二山の周期性をより広い設定で扱い、具体例も同じ $(3,4)$。要旨にある正の順序対12例と欠ける高さ一つは、対称な順序を除き $5\le c<d$ に限った本稿の例外4対とは数え方が違う。本文の全対と証明手順、Brouwer・Guy の部分解析は未照合。巡回記録の日付と初公開の先後も区別した。頭 $(2,3),(2,4),(2,5)$ は A8 の未決範囲外で、[二山の式と三山境界](../research-round-11/os-results/side-questions-games-words/proof.md)、[三山の Grundy 補題](../research-round-15/lean/Problem02_Gale3Grundy.lean)も後の証明の土台として読む。

**A　102,425,721状態。計算の確かさは高い。** [第16巡の再現手順](../research-round-16/gale/affine-periods.md)を全て実行。正で広義昇順の四山を二進**下位桁から**読む。低位語の幅を変えると、27周期の二値語を回転だけでなく歩幅 $2^s$ でも読める。これで101,446,073種類、共通高位語54個の前半と後半が違う短い幅から979,648種類。同じ接尾辞を使えるため和が取れる。注目点は異なる幅の接頭辞を一緒に区別する工夫である。頭が $(2,b)$ なので、**相異なる四山すべてが3以上という制限だけにこの下界を引用できない**。[旧計算](../research-round-4/gale/numerical-replay.md)の2,718,472も含め、表の整合性、代表の相異性、全代表の勝敗差にはそれぞれ別の検証が必要。最大値を一貫して Lean で検証したとの主張はできない。

## 03　Global Fibonacci Nim

**A　等山6と全28行。確かさは高い。** [Larsson–Rubinstein-Salzedo、定理17・19と表1、pp.9–10](https://arxiv.org/pdf/1509.08527#page=9)には既に二山の補完値の一意性、$(3,4)$ の不存在、対象28行の補完値がある。[第17巡の定理1・2](../research-round-17/03-global-fibonacci/manuscript.md)の進歩は、同じ二山に対する**任意の第三山と初手上限**を分類し、同じ高さの二山を加えた効果が激変する最小サイズを6と特定したことにある。

一山で $369$ 個なら最小勝利手は13個。6個の山を二つ加えると369個全取りだけが勝つ。377個なら逆に377個から1個になる。この現象は $F_j-8,F_j$ の対で $j\ge14$ の全てに続き、倍率は両方向で非有界。証明は大きな閾値の位置を Zeckendorf 表示の最小項で結び、位置のずれを許しても勝ち手が保存される不等式で、遠い遷移を表の検査から切り離した。ここが次の固定山へ移せる技法。[Lean の範囲](../lean/round17/README.md)にゲームからの分類・最小性・全取り限定点を含む。任意の固定正上限に対する等山6の密度の無理性は通常の証明で、上限1では $5-2\sqrt5$。自然密度が存在すれば整数基数の有限機械では有理数になるため、Zeckendorf 表示での正則性との違いが出る。[加算の既知手法、表1・定理3](https://cs.uwaterloo.ca/~shallit/Papers/part1e.pdf#page=4)を利用。今回の検索では同じ三山分類は未確認。

**A　同時に勝つ取り数と鋭い境界11。** [補遺](../lean/round17/README.md)の同じ山からの勝利手 $d<e$ に必要な $3d<e$ は、小さい手の後で差を取れるなら相手により厳しい上限で同じ局面を渡せることから従う。等山6では等号直後の $e=3d+1$ を無限に実現し、勝てる取り数の種類も任意個にできる。[第18巡の密度](../research-round-18/games/handoff-03.md)・[第19巡の偶奇](../research-round-19/games/handoff-03.md)・[第20巡の共通境界](../research-round-20/games/handoff-03.md)は一つの補遺として推す。第三山 $n$ で $e$ が勝ち、$11\le d<e,\ n-e\ge\max(602,2e+64)$ なら26行では差 $e-d$ の最小 Zeckendorf 項が $2d$ を超えるかだけで $d$ も勝つか決まる。$(3,4)$ では前提が成立せず、$(4,6)$ だけは添字の偶奇で分岐。$(6,6)$ の $d=10,e=31$ で同じ差でも結果が分かれる。定理の確かさは高いが追加の34,160欄の照合は Python。[Allen–Ponomarenko、一山の議論、p.817](https://msp.org/involve/2014/7-6/involve-v7-n6-p08-p.pdf#page=13)との詳しい対応は未検討。

**B　原論文の証明の修復。** [原稿p.11](https://arxiv.org/pdf/1509.08527#page=11)の $BB-3$ の補助主張は $z=2$ で破れる。$(0,1,2;6)$ から $(0,1,1;2)$ に移って勝てるためである。[第11巡の指摘](../research-round-11/os-results/side-questions-games-words/proof.md)・[第15巡の有限照合](../research-round-15/games/p03_verify_6family_dp.py)を経て、第17巡の系5が $(3,4)$ の最小勝利手を1、2、3に完全分類する。元の定理19の結論は正しい。修復には [Lean の三値公式](../lean/round17/Workshop17/Zeckendorf34.lean)を使える。刊行版の修正状況は未確認。

**C　補完値の大規模探索。** [二山320以下](../research-round-7/games/README.md)までの既知例以外の全対や、[第15巡](../research-round-15/games/README.md)の $5\le b\le1024$ で $(5,b)$ の補完値が $6b$ 以下という検査は証人を残した点がよい。$b=839$ では等号。これを全 $b$ に広げる論拠はない。[Question 21、p.12](https://arxiv.org/pdf/1509.08527#page=12) は他にも補完値を持たない対があるかを問い、Remark 18 は補完値の上界を問う。いずれにも全域では答えていない。

## 04　パス付き三山 Nim と一山減算の区別

[Nowakowski、A13、PDF p.11](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=11) のパスは両者共有で一度、終局では使えない。[Hirsch、定理3.1、p.5](https://arxiv.org/pdf/2010.10643#page=5) の帰着から $(a,b,c)$ が P となる唯一の $c=F_a(b)$ を調べる。以下の三山の結果はパス未使用。後半の一山は引ける個数まで異なる。

### A　山を27に固定すると剰余計算ができる

**確かさは高い。回路の範囲は明示したい。** [第16巡の構成](../research-round-16/pass/circuits/README.md)を $Y=50$ から $Y\gets16Y+x$ と入力桁 $x$ ごとに更新する形で書くと、$(27,128Y+5,128Y+18)$ が P であることと、1の個数が15の倍数であることが同値になる。補完値のずれが4849以後 $1920=128\cdot15$ 周期となり、15剰余のうち $Y\equiv5$ だけでずれ13が出る。長い周期の発見を、全入力長の障害に変えている。

[Smolensky、STOC 1987、主定理](https://people.cs.umass.edu/~immerman/cs601/Smolensky.pdf)を適用すれば、どの素数 $p$ に対しても非一様 $\mathrm{AC}^0[p]$ では判定できない。15の素因子3、5の片方は必ず $p$ と異なるためである。有限機械は剰余を数えられるので、これで非正則性は決まらない。最小山の上限が8以下、9〜26、27で回路の能力が切り替わる。[ゲームからの還元](../research-round-16/pass/circuits/GameCounting.lean)が Lean の範囲。回路下界は外部の定理で、今回の検索ではこのゲームへの同じ適用を確認できなかった。

**A　何問の勝敗を尋ねればよいか。** 有限個の固定行、入力桁かその否定または定数だけの配線、非適応問合せ、最後に任意のブール関数という規約を保つ。[定数問で計算できる法](../research-round-16/pass/circuits/literal-spectrum.md)は各行の最小最終周期の奇数部の最小公倍数 $Q$ の約数に尽き、[それ以外は線形個必要](../research-round-16/pass/circuits/linear-queries.md)。一問ごとに定数個の入力を固定して山の差と桁上がりを処理すると、残る情報は奇数位数の群上の一次式に限られる。指標の積で相関が指数減衰するため線形下界になる。この議論は有界なずれを持つ他の周期表にも使え、数学的に強い。任意の前処理や適応的な質問への拡張は別途証明を要する。

**B　有限長と配線密度。** [行1の奇偶にちょうど $\lceil n/3\rceil$ 問](../research-round-16/pass/circuits/row-one-finite.md)、[行9の MOD5 は6入力から二問](../research-round-16/pass/circuits/six-input-row9.md)、[行37の MOD225](../research-round-16/pass/circuits/packing-attainment225.md)は条件を明示した計算証明として残したい。後者は共通高位語の符号付き配線で各入力の係数が同じ単元という条件下で、$60T$ 桁に $53T/2$ 入力を収められるのが $30\mid T$ のときに限る。重みと合同条件で上界の等号を制約し、1,800桁795入力で初めて達成する。構成と上界の証拠が別々にある。一般の回路の最小サイズには読めない。

### A　群による表示の境界と、桁を読む機械の限界

**群表示は特に短報向き。** [初期ノート](../problems/04-nim-with-a-pass/notes.md)では $a\le b\le c$、十分大きな $b$ に対する $A(a)B(b)=C(c)$ を問う。$a\le2$ は XOR、$a\le3$ はクラインの壺の基本群で可能だが可換群では不可能、$a\le4$ では任意の群で不可能。左上・右上・左下がそれぞれ一致する二つの乗積表で右下が一致するという消去だけで、七つの P の正答から一つの N の誤答を引き出す。単射性も不要。山を並べた順序が重要で、残り二山の大小を外せば境界が動く。証明と検算への信頼は高い。ワークショップ短報との仮定の差は下記の留保を伴う。

**状態下界は二段階で読む。** 二進上位桁から三山を固定順に同期し、余分な先頭零も許す。[旧証書](../research-round-4/pass/README.md)の137,116から [2,216,447](../research-round-16/pass/widearms/State2216447.lean) までの形式検証は強い。[144,252,265](../research-round-16/pass/expanded/README.md) は計算証明。短い接尾辞で分けた各群の中で、長い接尾辞による細分と周期行からの下界の大きい方を使う。二つを丸ごと足すと重複する。計数の方法と合算は確認したが、最大表の再生成は今回の検算外。数値の大小を02と比較して難易度を論じると、語の向きも入力規約も異なる点を見落とす。

**B　固定行の周期と集中研究。** [Low–Chan、§4、pp.6–7](https://math.colgate.edu/~integers/pg2/pg2.pdf#page=7) は行2〜9を列挙済み。[集中研究](../sprint-p04-p02/sprint_report.md)の行9は帰納の形式化と状態下界への接続に価値がある。[第16巡の必要条件](../research-round-16/pass/fixed-rows/README.md)は一つの有限機械が全行を処理できれば、開始位置が $O(a+1)$ で、周期は $a$ を超える最小の2冪の定数倍を割るというもの。[低位ビットを変えた反例](../research-round-16/pass/fixed-rows/criterion-obstacle.md)が対称性とこの条件だけでは不十分と示すのも有用。**C** とするのは、特定の直線上の突出や行77付近の奇数因子からの予測。有限窓での反復だけでは任意の大きな山に通じる増大則は得られない。

### 一山の減算規則をめぐる三予想

**B　予想3の反例。A　終局規約ごとの修正。** [Larsson–Manabe–Miyadera、§4.2、pp.21–22、式(35)〜(37)](https://arxiv.org/pdf/2605.14321#page=21) の量化では、倍率1で $\{1,4,5\},\{1,3,5\},\{1,5,9\}$ の高さ18、6、10がそれぞれ式(36)を破る。[McBee、定理4.1〜4.4、pp.9–12](https://hexagonmath.org/pdf/2612.01257v1#page=9) には同じ三反例と倍率による拡張、正の山でパス可能とする主要な場合の解析がある。日付から優先権は判定しなかった。

差が出るのは [任意の有限の奇数手集合で最小手1を含む場合](../research-round-15/pass/README.md) と [偶数手を含む族の小例外までの最小閾値](../research-round-16/subtraction/README.md)。$a\{1,2n,2n+1\}$ では $n=1,2,\ge3$ の順に $K=4,19,6n+4$ とすると、式(36)と(37)が両方成立し続ける最小高さが「減算できるときだけパス」なら $a(K+1)$、「正ならパス」なら $aK+1$。例えば $a=1,n=2$ では20。この境界と値の周期開始は区別する。証明の確かさは高い。

**B　予想1全山高版の否定と予想2の肯定。** [McBee、定理2.4・3.1、pp.6–8](https://hexagonmath.org/pdf/2612.01257v1#page=6) と結論が重なる。[第18巡](../research-round-18/pass/README.md)の強みは、最大手について最小の $\{2,4,7\}$、非自明な無限族 $\{1,4,5k\}$、前周期の最後での逆 mex 違反、加法型の短い偶奇証明にある。[第19巡](../research-round-19/pass/README.md)の反例族は、両向きの mex を満たす循環語が実際の初期値から得られるとは限らないことを示す。

**A　純周期の場合の違反箇所。** [第20巡](../research-round-20/nim/pass.md)は最小手 $a$、残り $b,c$ として、条件(a)に違反する零 $w$ と逆 mex が破れる場所 $w-a$ を一対一に対応させる。核は零の周期が $b+c$ を割る場合で、零の間で1の後に2と3が交代するため、長さ4以上の偶数間隔の最後にだけ $3\to2$ のずれが生じる。違反の型は [McBee、定理2.2–2.3、pp.3–6](https://hexagonmath.org/pdf/2612.01257v1#page=3) と重なる。逆向きの対応と全枝への接続を評価する。[Manabe、定理54](https://arxiv.org/html/2609.05358v3#S8) の原始・非加法型・最小手2以上という仮定に注意。他の枝は [Zhang、例2.4・命題2.5・3.1](https://zhangshenxing.github.io/publications/Zhang2024tcs%20On%20the%20linearity%20of%20the%20periods%20of%20subtraction%20games.pdf#page=3) 等を使う。局所論証と数値照合は強い。外部定理の証明全体は再査読していない。正の前周期を持つ全到達周期で必要性が成り立つかは残る。

## どこまで再現したか

**文献の限界。** 上記一次資料と公開稿に加え、各ゲーム名、問題番号、倍加の逆、周期32・96、固定二山、補完値、有限オートマトン、逆 mex を組み合わせて検索した。全被引用文献や学位論文、非公開の解析は網羅していない。[Gale 短報](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/gale-finite-machines.pdf#page=2)と[パス短報](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)は今回のウェブ取得では本文が読めず、比較元の1,048,576・14,172は[当時の照合記録](../RESEARCH_HISTORY.md)に依存する。以下の計算下界自体はこの二値を仮定しない。

公開版のルートで Python 3.12.16、最適化なしの `python3.12 -B`、C++17・20、Lean 4.36.0 を使用。主な再現先を示す。旧版の全ログと大規模な全 Lean ビルドを再現したわけではない。

| 問題 | 今回再実行した主な根拠 |
|---|---|
| 01 | [表の再計算](../research-round-1/01-proof/check_source_table.py)・[96周期](../problems/01-circular-nim/verify_period96.py)・[奇数総数](../research-round-2/nim-van-eck/odd_total.py)・[境界19,200件](../research-round-3/games/odd_ray_check.py)・[SetNim](../research-round-5/setnim-conjecture2/verify_setnim_conj2.py)・[周期64](../research-round-15/games/strips.py)（引数 `12 14 256`）。第15巡の倍加の逆は Lean で `propext` と `Quot.sound`。第18〜20巡の端120までの周期・手の省略も再検査。 |
| 02 | [頭2の全行再生成](../research-round-16/gale/affine-periods.md)で記載の SHA-256 と一致。通常 mex の再生、二つの計数、短い幅を全て再現。[小さい二例](../research-round-16/gale/review_rows.py)9,506組、第15巡の三山 Lean、第18〜20巡のマッチングと36断面も再検査。 |
| 03 | [等山の直接検査](../problems/03-global-fibonacci-nim/verify_cancellation.py)、[第17巡](../research-round-17/03-global-fibonacci/verify_tiling.py)の `--compare 30000` で840,028欄。[第18](../research-round-18/games/fixed_take.py)・[19](../research-round-19/games/joint_takes.py)・[20巡](../research-round-20/games/short_takes.py)も実行し、最後の同時判定は35,943,885件。 |
| 04 | [群表示](../problems/04-nim-with-a-pass/verify_group_boundary.py)・[集中研究の Lean](../sprint-p04-p02/lean/lakefile.toml) 全22ジョブ。[旧証書](../research-round-10-nov29/pass/README.md)1,833,381と[追加383,066](../research-round-16/pass/widearms/README.md)の独立計算を再実行。[最大表の方法](../research-round-16/pass/expanded/README.md)は幅1,024・4,096で追試し、幅32,768は[記録](../research-round-16/pass/expanded/splice.log)と749鍵の TSV から増分39,512,217を再集計。 |
| 04 続き | [周期表](../research-round-16/pass/fixed-rows/README.md)の生成引数を `37 1500000` と出力先に変更し、全38行を別実装で検算。[桁の還元](../research-round-16/pass/circuits/check_projection.py)・1,800桁の配線・第15〜16巡の閾値も再検査。第18〜20巡の Python 検査では最大手100以下161,700組、別に60以下の純周期22,895組中3,003組で逆 mex 違反。第18巡の加法型と最小反例、第19巡の局所補題も Lean で通過。 |

## 評価時の補足　六山の必敗局面で可能な奇数総数

以下は評価中に[第12巡の候補01-B・01-C](../research-round-12/candidates-01-05.md)を検討して得た追加の論証で、既存の成果の採点から分けた。初出は未確認。第3巡の長方形の再帰を使う。

**結論。** 任意の固定四山に対し、残る二山を同時に増やす方向で勝敗は最終的に周期的である。開始点と周期は残る二山の差によらない。さらに、CN(6,2) に奇数総数 $N$ の P が存在する必要十分条件は **$N\ge19$**。六山全てが正でも同じである。

**幅の上界。** どの P でも一山の高さは他の五山の和以下になる。総石数の強帰納法を使う。仮にある山が他の和より大きい P があれば、その山を1減らした局面は N なので P への手がある。この手で同じ山も減らせば元の局面から一手でその P に行ける。その山を減らさなければ、減ったのは他の山だけだから、再び一山が他の和を超える、石数の小さい P となって帰納に反する。

四山をそれぞれ固定値以下で動かし、四つの上限の和を $S$ とする。残る二山を $u,v$、$h=\min(u,v)$ とする。各辺について両端を現在値以下にした閉長方形に P があるかを1ビットずつ、現在が P かをもう1ビットに記録する。$u>v+S$ のとき、$u$ に接しない辺の長方形に P はない。接する辺でも P の候補には $u'\le v+S$ が必要だから、$u$ を $v+S+1$ に切り詰めても全ビットが変わらない。逆も同様で差は $S+1$ までで足りる。

**対角線の更新。** $h$ ごとに全固定山の組と符号付き差 $-(S+1),\ldots,S+1$ の全ラベルを並べる。合法手で P に行ける辺は、正の山を一つ1減らした各先で、その山に接する二辺の長方形ビットを集めれば分かる。一つもなければ自分が P なので全7ビットが立つ。一つでもあればその辺集合だけが立つ。$h>0$ で固定四山の総和、次いで差の絶対値の昇順で更新すると、固定山を減らす項と大きい山を減らす項は同じ対角線で既に計算済み。最小の山を減らす項は一つ前の対角線にある。二山が等しければどちらを減らしても一つ前になる。よって有限個の状態上の同じ写像を反復する。これで最終周期性が従う。

**総数を全て覆う。** 円周順を $(a,b,c,u,e,v)$ とし、固定四山の上限を $(1,3,2,1)$ と取る。$S=7$ だから48断面の符号付き差17個、合計816欄で足りる。下の検査で $h=15,23$ の全欄が一致する。また
$$
(1,3,2,t,1,t+4)
$$
は $11\le t\le22$ で P。従って全ての $t\ge11$ で P となる。総数 $2t+11$ は33以上の奇数を尽くす。19から31の奇数には次の七例があり、17以下で存在しないことは第2巡の全列挙で再確認した。

次のコードをリポジトリのルートから Python 3.12 で実行すると `49152 816 OK` を返す。表の全局面を元の合法手による `is_p` と照合した。別に六辺の全ての減らし方を直接走査しても816欄の一致と上の12局面を確認した。

```python
import sys
from itertools import product
sys.path.insert(0, "problems/01-circular-nim")
from cn62 import is_p

small = [(1,3,1,6,1,7), (1,4,1,6,1,8), (1,3,1,8,2,8),
         (1,4,2,6,2,10), (1,4,1,9,1,11), (1,4,1,10,1,12),
         (1,3,1,11,1,14)]
assert [sum(x) for x in small] == list(range(19, 32, 2))
assert all(min(x) > 0 and is_p(x) for x in small)
L = {}
for x in product(*(range(v+1) for v in (1,3,2,31,1,31))):
    mask = 0
    for i, n in enumerate(x):
        if n:
            y = x[:i] + (n-1,) + x[i+1:]
            mask |= L[y] & ((1 << i) | (1 << ((i-1) % 6)))
    L[x] = mask or 127
assert all((m == 127) == is_p(x) for x, m in L.items())

def diagonal(h):
    return [L[a,b,c,h+max(d,0),e,h+max(-d,0)]
            for a,b,c,e,d in product(range(2),range(4),range(3),range(2),range(-8,9))]

assert diagonal(15) == diagonal(23)
assert all(L[1,3,2,t,1,t+4] == 127 for t in range(11,23))
print(len(L), len(diagonal(15)), "OK")
```
