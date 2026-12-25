# 問題13　辺削除で最大終局駒数が減る頻度の先行研究

2026年12月24日（日本時間）に照合した。**全ての $n\ge4$ での存在は既刊の定理から従う。減少幅の非有界性、非同型グラフ中の割合の極限、この割合の対数の主項を述べた外部の先行結果は今回の調査では確認できなかった。** [第13巡の減少幅](../../research-round-13/edge-deletion-exact.md)と[極限が0となる証明](../../research-round-13/density.md)を踏まえ、今回の比較の焦点は割合の減衰速度に置く。

[12月25日の補足](../../lean/edge-loss/PriorSolitaire.md)で、線グラフ、終局残数の集合、駒の到達に関する既報との関係を整理した。

## 問いと既刊の定理から分かる範囲

Beeler–Rodriguez（2012）は[§1、pp.473–474](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=3)で有限単純無向連結グラフを仮定し、初期穴一つと手順を選び、合法手が尽きた時点で残せる最大駒数を $F$ とする。系1.2が駒と穴の反転、定理2.1が $F\le\alpha$ を与える。[§5、p.479](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8) の (i) は一辺の削除による減少幅、(ii) はそのような辺がある非同型グラフ数 $ED(n)$ がやがて0になるかと、非同型グラフ数 $i(n)$ に対する割合の極限を問う。§5 の分母には連結の限定が再掲されず、橋の削除後の規則も明記されていない。[REGS 2013 の Question 3](https://dwest.web.illinois.edu/regs/foolsol.html) は増減を含む変化幅を問う。

$2\le s\le\lfloor n/2\rfloor$ とし、$K_{s,n-s}$ の $s$ 頂点側に一辺を足す。[Loeb–Wise（2015）の定理2.2（公開原稿 p.3）](https://arxiv.org/pdf/1402.7105v1#page=3) は、各部が2頂点以上で少なくとも一方に辺がある結合に適用でき、$F=\alpha=n-s$ を与える。その辺を消すと[原論文の定理3.3、p.476](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=5) により $F=n-s-1$。辺数 $s(n-s)+1$ はこの範囲で狭義増加だから、$ED(n)\ge\lfloor n/2\rfloor-1$。これは両定理からの導出である。原論文の図3は6頂点の3例を載せるが、4頂点でも $C_4$ に対角線を一本加えた盤からその対角線を消すと $F$ は2から1に下がる。

## 近い結果との違い

- de Wiljes–Kreh の[総説](https://doi.org/10.1142/S1793557123500596)は2021年12月までを対象とし、[§7.1、収録原稿 p.40](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=122) で既知の減少幅を1として両問を再掲した。[直径4の木の定理4.1](https://ajc.maths.uq.edu.au/pdf/63/ajc_v63_p321.pdf#page=9)や[バナナ木の定理4.5](https://www.the-ica.org/Volumes/90/Reprints/BICA2019-23-Reprint.pdf#page=22) が与える非有界な差は、同一盤上の $\alpha-F$ である。
- [Beeler–Gray（2022）の要旨](https://doi.org/10.1007/978-3-031-05375-7_12) は最大駒数にも触れるが、辺に関する臨界性は一辺の**追加**で一駒にできるかが変わることを指す。[Graham（2026）の未査読原稿、定理1](https://doi.org/10.5281/zenodo.25068753) も、各因子が2頂点以上の連結グラフの直積上で、任意の初期穴から一駒にできるという主張である。
- 黄金比 $\varphi$ による距離重み $\varphi^{-d}$ の単調性は [Helleloid ほか、補題2.1](https://arxiv.org/pdf/0804.1095#page=3) にある。[Vito、定理2.1](https://arxiv.org/pdf/2109.11128v4#page=3) は無限グラフでの目標点への到達性を扱う。[総説 §2.1、収録原稿 pp.18–19](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=100) はフィボナッチ数の重みも挙げる。[Kreh（2024）の定義1・定理1、pp.185–186](https://doi.org/10.1016/j.dam.2024.07.008) は頂点ごとの重みの和で最小終局駒数を下から抑える。今回の下界構成では距離重みに枝ごとの駒配置で決まる量を組み合わせる。

## 検索範囲と限界

原論文（DOI `10.2140/involve.2012.5.473`）について、[OpenAlex](https://api.openalex.org/works?filter=cites:W2037687530&per_page=100) 21件、Semantic Scholar 22件、OpenCitations 10件の被引用レコードを照合した。件数は重複・誤収録を含み得る。zbMATH Open、Crossref、DataCite で `fool's solitaire`、`peg solitaire` を検索した。arXiv では後者を使い、ウェブでは `edge deletion`、`ED(n)`、`random graphs`、`pagoda` も組み合わせた。[Gray の修士論文](https://dc.etsu.edu/etd/2274/)、[Wise の博士論文](https://www.ideals.illinois.edu/items/95116) と上記 Beeler–Gray の章は要旨、[Beeler–Gray（2016）](https://zbmath.org/6692110) は書評までの再確認にとどまる。未索引資料を含む優先権の確定には至っていない。
