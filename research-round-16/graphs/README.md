# 問題14　9頂点14辺の3候補はどの辺ラベルでも不適

一般の極値上界と等号・丸め込みを与える構成に加え、$2^k+2$ 頂点の全ての極値（$k\ge4$）と $17,21,23,27$ 頂点での値を確定した。[一般の上界と整数での達成](balanced-gossip.md)・[半整数](half-integral-gossip.md)・[4分の1刻み](quarter-gossip.md)・[中央の通話による無限族](central-call.md)・[小さい奇数](size-extrema.md)

最大辺数の一般結果では、二分木から得る上界 $U(n)$ が整数または半整数の全頂点数で厳密値を決めた。全頂点数についての誤差は $O(\sqrt n)$、2の冪の間で相対位置が端から離れる範囲では $O((\log n)^2)$ である。[一般上界と整数等号](balanced-gossip.md)・[半整数の構成](half-integral-gossip.md)・[中間範囲の構成](interior-gossip.md)・[上界の Lean 検証](dyadic-lean.md)

13頂点の全3,509候補について短い閉路から得た矛盾証明書を再生し、$f(13)=22$、$f(14)=25$ を得た。West の1982年の伝言構成と MMP の貪欲上界からは $f(11)=18$、$f(12)=21$ が従う。2026年12月3日公開の Klein の論文は $f(10)=16>b(10)$ を明示している。[13・14頂点の証明と16頂点までの表](thirteen.md)・[伝言構成と先行研究](small-extrema.md)

9頂点14辺で三角形と $K_{2,3}$ を含まない3候補のそれぞれについて、任意の全順序集合に値を取る辺ラベルの下で、同じ始点・終点をもつ相異なる単純な非減少道が2本あることをLeanで証明した。実数ラベルの同点も許す。Mehrabian・Mitsche・Prałat が使う良い辺ラベルの定義と条件が一致する。第15巡のPython・C++による不可能性を、道そのものから独立に形式検証した。[原著](https://arxiv.org/abs/1211.2641)・[3候補の元の辺リスト](../../research-round-15/graphs_geo/p14_n9_and_f11_verify.log)

## 道と比較の証明

`NineVertices.Good` は、グラフの実在する無向辺をたどり、頂点に重複のない非減少道について、順序付き端点を固定したときの頂点列が一意であることをいう。証人には始点と各ステップの辺番号・行先を記録する。Leanは両道の辺と端点、単純性、頂点列の相違を計算で検査する。[定義](GoodPaths14.lean)

各グラフの短い閉路から二つの同端点道を選び、ラベルの比較を有限回だけ分岐する。枝は $w_i\le w_j$ または $w_j\le w_i$ の両方を覆う。葉では既に選んだ比較を推移律でつないで、両方の道でラベルが非減少であることを示す。生成器の探索結果は、それぞれの枝・葉を明示したLeanの証明項として再検査される。有限個の具体的ラベルへの置き換えも、SATソルバーへの依存もない。[証明の生成と再生](verify_bad14.py)

| 第15巡の番号 | 分岐木の節数（葉込み） | 深さ | 用いた相異なる終端の道対 |
|---:|---:|---:|---:|
| 0 | 259 | 18 | 70 |
| 1 | 235 | 19 | 78 |
| 2 | 159 | 21 | 47 |

Lean 4.37.0-rc1と対応するMathlibで `Bad9Graph0`、`Bad9Graph1`、`Bad9Graph2` をビルドした。最終定理 `NineVertices.Graph{i}.no_good_labeling` の依存公理はいずれも `propext, Classical.choice, Quot.sound`。[ビルドログ](bad14-lean.log)

## 全同型類との照合

nauty 2.9.3 の `geng -t 9 14:14` で、9頂点14辺の三角形を含まないグラフを連結性・次数の指定なしで生成した。118同型類のうち115個に、共通隣接点が3個以上ある2頂点（従って $K_{2,3}$）が見つかった。残り3件で与えた頂点置換が、上の候補それぞれの全14辺を対応するnauty出力へ写すことを検査した。全同型類の生成を担うのはnauty、3候補のラベル不可能性を担うのはLeanである。これは第15巡の $f(9)=13$ の計算による上界の追加検証である。[照合コード](check_nauty14.py)・[graph6文字列と頂点置換](geng14.log)・[nauty公式配布と文献](https://pallini.di.uniroma1.it/)

Mathlibプロジェクトから、`WORKSHOP` にこのリポジトリの絶対パス、`GENG` にnautyの実行ファイルへのパスを入れて再生できる。

```sh
lake env python3 -B "$WORKSHOP/research-round-16/graphs/verify_bad14.py" /tmp/zushi-bad14
python3 -B "$WORKSHOP/research-round-16/graphs/check_nauty14.py" "$GENG"
```

公式ソース配布物 `nauty2_9_3.tar.gz` のSHA-256は `9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b`。展開先の `./configure` と `make geng` で検査に用いた実行ファイルを作成した。
