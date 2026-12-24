# 公表21点を全て残すとき、21〜27点での最適値

平面上の相異なる $n$ 点が表3の21点集合 $A$ を全て含むとする。2点以上を通る各直線で、左右の開半平面にある点数の差の絶対値を測る。その最小値を、追加点の全ての選び方について最大化する。

| 全点数 $n$ | 21 | 22 | 23 | 24 | 25 | 26 | 27 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 最小差の最大値 | 2 | 1 | 2 | 1 | 2 | 1 | 2 |

上界の計算の核心は、任意の5点を加える26点の場合である。第10巡の上界は2だった。[従来の上界](../../research-round-10/geometry/README.md)・[元の座標](https://arxiv.org/html/2506.00224v1#A3)

## 26点の上界

差が全直線で2以上と仮定する。26は偶数なので各点を通る直線の半回転で符号が反転し、回転を担当する直線は少なくとも4点を通る。新点のない線での担当を許せない旧点は15個あり、新5点と合わせて少なくとも20点を担当する必要がある。旧点の載る順序と線外にある新点の符号を全て許した担当容量は下表の通り。旧点数は公表座標上の元の線ごとに数える。

| 1本の旧線に載せる新点数 | 旧2点線 | 旧3点線 | 旧5点線 |
|---:|---:|---:|---:|
| 1 | 0 | 2 | 2 |
| 2 | 2 | 2 | 3 |
| 3 | 2 | 4 | 4 |
| 4 | 4 | 4 | 5 |

したがって[19点を残す証明](sharp-nineteen.md)の入射による場合分けをそのまま使用できる。そこでは少なくとも18点の担当を要求し、新3点を載せる旧5点線には最大5を許していた。候補となる入射の型はそのときの集合に含まれる。幾何の座標判定では元の21点全てを入れて符号と挿入順位を計算し直す。19点の結論から点の追加によって上界を推論してはいない。

| 新5点の型 | 21旧点を使った検査 |
|---|---|
| 多点線同士の76交点、または多点線1本と2点線2本以上の45交点から3点以上を使用 | 固定3点がそれぞれ70,300組、217,680組。残り2点を実数で自由に動かす検査を通る配置は0件。[固定3点からの還元](nineteen-three-anchors.md) |
| 最大共線数3以下で、旧線には高々2新点、旧線以外の担当線なし | 偶発的な共線も含む22,487組。動点を残す前の回転条件で全て排除。[型の生成](nineteen-general.md) |
| 最大共線数3で、新3点線を記録する場合 | 固定点の多い型の248,076組、1本の疎な担当線と固定点の少ない型の10,893組を検査。疎な担当線2本で固定点が少ない型では、20点担当を満たし得る8型が座標または旧点マスクで排除される。[型の完全性](sharp-nineteen.md)・[疎な2本の実座標判定](nineteen-two-sparse-triples.md) |
| 最大共線数4 | 旧点線上の軸とそれ以外、外点を通る旧線の種類で分ける。原点を通る軸で18個の配置を精査した。外点を通る多点線が高々1本の場合の7,935配置は担当条件を満たさない。[全場合の導出](nineteen-collinear15.md) |
| 最大共線数5 | 軸は旧点対の線か、必要な多点線の交点で固定される。担当容量を満たし得る軸は153本。どの軸上でも5点挿入の厳密検査は解を持たない。[列挙](collinear_nineteen15.py) |

いずれのケースでも実座標を動かす場合には開区間と境界を含む。特に76交点の組で残る1自由点の6件は、許される直線の全域を検査した。[26点の検査記録](all-original26.log)

## 他の点数と達成例

22点で差2以上を保つには、元の差が2の各直線について新点が点の多い側の閉半平面にある必要がある。そのうち3閉半平面の共通部分は空であることが整数係数の正結合から分かる。24点の上界1は前節とは独立の全3点検査による。23・25・27点では新点を1個除いて偶数の場合を適用すればよい。得られた直線は追加する1点で差が高々1しか変わらない。[3閉半平面と24点の証明](sharp-three.md)

以下は有理同次座標で $P=(-4,4,1), Q=(4,4,1), R=(0,-8,1), U=(-961,-961,158), V=(0,2,1), W=(1,-1,1)$ と置く。21〜27点の順に、$A$ にそれぞれ $\varnothing$, $P$, $PW$, $PQR$, $PQUW$, $PQRUV$, $PQRUVW$ を加えると表の値を達成する。点数・重複・旧点との共通部分・全点対に関する差と最小値の達成を Lean カーネルで照合した。[7配置の証明](SharpWitness20.lean)・[公理の出力](witness19-20-lean.log)

## 再現

Python 3.10以上、C++20を用いる。上界検査は一時ディレクトリに大きな中間ファイルを置く。

```sh
D=research-round-16/geometry
c++ -O3 -std=c++20 -ftrapv "$D/three_anchor_scan15.cpp" -o /tmp/zushi-three-anchors
for mode in hubs high incidental many one-sparse; do
    dir="/tmp/zushi-all-original-$mode"
    case "$mode" in
        many|one-sparse) generator=nineteen_triple_anchors15.py ;;
        *) generator=nineteen_anchor_inputs15.py ;;
    esac
    python3 -B "$D/$generator" "$mode" "$dir" --all-original
    /tmp/zushi-three-anchors "$dir/points" "$dir/triples" "$dir/deletions" "$dir/candidates"
    python3 -B "$D/check_three_anchors15.py" "$dir/points" "$dir/candidates"
done
python3 -B "$D/collinear_nineteen15.py" --all-original
python3 -B "$D/nineteen_four_collinear15.py" --all-original
python3 -B "$D/nineteen_four_collinear15.py" --all-original --hub-exterior-original-axis
python3 -B "$D/nineteen_four_collinear15.py" --all-original --hub-exterior-sparse-axis
python3 -B "$D/nineteen_four_low_exterior15.py" --all-original
python3 -B "$D/nineteen_two_sparse_triples15.py" --all-original
```
