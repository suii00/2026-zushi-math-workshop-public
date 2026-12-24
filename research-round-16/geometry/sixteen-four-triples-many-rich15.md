# 問題15　新3点担当線4本のうち多点旧線が2本または3本の場合

付録C・表3から16点を残して8新点を加える。新4点担当線 $L$ は元の旧点を1個または2個通すとする。元の旧点を3個以上通す線を多点旧線と呼ぶ。選んだ新3点担当線4本のうち多点旧線が2本または3本の場合も、全決定直線の左右差を3以上にはできない。4本がすべて多点旧線の場合には、非多点旧線がただ1本の場合の証明が適用できる。旧2点線が3本または4本の場合は別に排除した。[非多点旧線が1本の場合](sixteen-four-one-short15.md)・[旧2点線が3本の場合](sixteen-four-triples-one-rich15.md)・[旧2点線が4本の場合の一型](sixteen-four-cycle-distinct15.md)

外側3点が共線の場合、三角形と付加辺で軸上交点が重なる場合、巡回4辺で対辺交点を2個共有する場合には、4本の旧点数を問わない証明が適用できる。以下では残る3つの型を扱う。担当容量の検査では、原点の有無を含む全13,566の削除回転軌道について、選んだ新3点担当線4本のうち多点旧線が2本なら延べ10入射、3本なら12入射以上必要だった。[外側3点が共線](sixteen-four-collinear-outside15.md)・[三角形と付加辺の共有交点](sixteen-four-paw-hit15.md)・[巡回4辺の共有交点2個](sixteen-four-cycle-double15.md)

## 巡回4辺の軸上交点が全て異なる場合

外側の4新点は4辺の対の交点なので固定される。多点旧線2本のとき、外側4点の入射は高々7回である。多点旧線が対辺なら、2本の旧2点線の各々で外点2個に入射する多点旧線は合計3本以下で、総入射は6回以下である。多点旧線が隣り合うなら、その交点には高々3入射あり、残り3外点の入射は高々4回である。旧2点線どうしの交点が多点旧線に入射する場合、その2線は多点旧線どうしの別の外部交点を含まないので、この上限を超えない。多点旧線3本のときは、旧2点線の両端の入射が合計3回以下、多点旧線どうしの2外点の入射が合計5回以下で、外側の総入射は8回以下である。

従って、選ばれた多点旧線が軸上で各1回入射するだけでは全必要入射に達しない。追加の入射を持つ軸上新点は、選択辺と多点旧線の有限外部交点である。その交点と元の旧点から $L$ を列挙する。多点旧線2本の場合は926,622の外側候補から105件の削除・固定配置、多点旧線3本の場合は41,856の外側候補から11,064件の削除・固定配置が残った。全件に左右差2以下の決定直線があった。[整数検査](sixteen_four_cycle_many_rich_distinct15.py)・[多点旧線2本の結果](sixteen-four-cycle-two-rich-distinct.log)・[多点旧線3本の結果](sixteen-four-cycle-three-rich-distinct.log)

## 巡回4辺で対辺交点を1個共有する場合

共有新点と旧点で $L$ を定め、新点7個を固定した。残る第4内点の多点旧線入射は、原点を載せないとき2回、原点にある可能性があるとき3回まで許す。必要入射数と選択線の左右差を課し、残存旧点対の決定直線を全て調べた。削除・固定配置は多点旧線2本で11,790件、3本で199,329件となった。残存旧点と新点、または新点同士が定める固定直線まで含めると、全件に左右差1以下の直線が存在し、第4内点を任意に置いても左右差2以下となる。[整数検査](sixteen_four_cycle_single15.py)・[多点旧線2本の結果](sixteen-four-cycle-two-rich-single.log)・[多点旧線3本の結果](sixteen-four-cycle-three-rich-single.log)

## 三角形と付加辺の軸上交点が全て異なる場合

外側三角形は選択線の交点として固定される。未確定の第4外点の入射を最大限認めても、5本の選択線の回転条件を満たす外側候補では、選んだ多点旧線の各1入射に加えて軸上で少なくとも1入射を必要とした。その追加の入射から $L$ を有限に列挙する。5本の回転に必要な左右差を通る固定配置は多点旧線2本で162件、3本で15件だった。全件で、残存旧点の点対が定める固定直線に左右差1以下のものが存在した。[整数検査](sixteen_four_paw_distinct15.py)・[多点旧線2本の結果](sixteen-four-paw-two-rich-distinct.log)・[多点旧線3本の結果](sixteen-four-paw-three-rich-distinct.log)

```sh
python3 -B research-round-16/geometry/sixteen_four_cycle_many_rich_distinct15.py 2
python3 -B research-round-16/geometry/sixteen_four_cycle_many_rich_distinct15.py 3
python3 -B research-round-16/geometry/sixteen_four_cycle_single15.py --rich-arms 2
python3 -B research-round-16/geometry/sixteen_four_cycle_single15.py --rich-arms 3
python3 -B research-round-16/geometry/sixteen_four_paw_distinct15.py --rich-arms 2
python3 -B research-round-16/geometry/sixteen_four_paw_distinct15.py --rich-arms 3
```
