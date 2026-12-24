# 第6巡　問題06・07・08

## 06　隣接対の像を一種類だけ長くする場合

Keränenの85文字ブロックの84個の隣接対を順に符号化した。12種類の異なる有向対のうち一つの像を長さ3、残り11種類を長さ2の三元語とする。長い対の12通りそれぞれにつき、全27×9¹¹＝847,288,609,443通りが半長2以上のアーベル平方を生じた。全体で10,167,463,313,316割当を4,434,864個の棄却接頭辞で覆う。最初の違反が最も遅い場合でも出力48文字目。従ってこの族では同じ符号を次の反復で調べる必要がない。複数の対を同時に長くしたときは未検査である。[原典 §8 Problem 1](https://algebra.fi/keranen/ias2002/NewAbelianSquare-FreeDT0L-LanguagesOver4Letters.html)・[割当別のログ](mixed-pair-check.log)

未出現の対には像を割り当てず、初出時に長さに応じて9または27通りをすべて試す。平方を初めて作った接頭辞に合致する全補完を一括棄却する。各棄却の半語はソートして照合し、全棄却・生存の重みの和が総割当数になることを検査した。全長2の場合を対照として同じ実装で再現し、前巡の233,169棄却接頭辞、最遅30文字目と一致した。[前巡の比較計算](../../research-round-4/words/pair_blocks06.cpp)

## 07　端のランを延ばす場合と記述子の単射

任意の正整数a,bと非負整数x,yについて、x+y<bなら、ラン長列 (x+a,b,a,b,a,b,a+y) の語には、文字列として相異なるアーベル平方が ⌊n/4⌋+1 個以上ある。等長の同色ランの前巡の定理から両端を独立に延ばした。中心の語 (a,b,a,b,a,b,a) にあるa+b個の平方は両端を延ばしても残る。n=4a+3b+x+y<4(a+b) だから結論が従う。Lean 4.35.0で連続因子の個数の単調性とこの全域の主張を証明した。これは既存の部分定理からの短い帰結である。[形式証明](PaddedRuns.lean)・[ビルド記録](lean-check.log)・[公開短報 定理1](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/six-runs-abelian-squares.pdf)

さらに、先頭文字と正のラン長の非空列を対にした記述子の展開が単射であること、任意個の窓から得た重複のない記述子のリストについて、各要素に連続する非空アナグラム半語対の証人を与えれば、そのリスト長が実際の相異なる平方数の下界となることを形式化した。全7ランへの次の一手は、整数式の窓ごとの添字からこれらの記述子を明示的に作って衝突を排除すること。[記述子での個数評価](DescriptorCount.lean)

## 08　第9反復で親証人を選び直す

Dekkingの置換 0→0012、1→112、2→022 を0から反復する。等長三つの入力区間で、0と1をそれぞれ重みd,e、2を重み0で数え、値の一致を調べた。各方向の第9反復の周期4,096〜4,108の親証人すべてを許すと、以前に失敗した36方向のうち32方向で、第10反復の4端点をそれぞれ本来の像位置から128文字以内に動かして立方が成立する。元の31方向と合わせて63/67方向。残った (1,−7)、(7,2)、(7,3)、(8,3) は同じ周期帯にそれぞれ15、3、1、8個の親があり、そのどれにも半径128の持ち上げはない。これは指定した2世代・周期帯・半径での否定的結論。[全方向の切断位置](alternate-parents.tsv)・[独立検証](alternate-check.log)・[原問 §3](https://arxiv.org/pdf/1507.02581#page=5)

第9世代の切断点tの像位置は3t＋tより前の0の個数である。C++版は子の各周期に対して立方となる全始点を索引化し、親の4端点が許す始点区間と照合する。別のPython検査は63個の正の証人について実際の部分語6個を切り出して直接数える。失敗4方向では、親を最初から全列挙し、可能な子の周期・始点を各親ごとに全数検査した。63方向で選んだ子を固定して第11反復へ同じ半径128でもう一度持ち上げると14方向で成功し、最終周期は44,950〜45,222だった。残る49方向ではこの子を選ぶ制約を外す余地があり、最初の4方向では半径を広げる余地がある。[3世代の証人](third-lift.tsv)

## 再現

リポジトリ直下で実行する。Leanは4.35.0を使用する。

```sh
c++ -std=c++17 -O2 research-round-6/words/mixed_pair_codes.cpp -o /tmp/zushi6-pairs
/tmp/zushi6-pairs
c++ -std=c++17 -O3 research-round-6/words/alternate_parents.cpp -o /tmp/zushi6-parents
/tmp/zushi6-parents research-round-2/words/08-directions.tsv > /tmp/zushi6-parents.tsv
cmp /tmp/zushi6-parents.tsv research-round-6/words/alternate-parents.tsv
python3 -B research-round-6/words/check_parents.py
python3 -B research-round-6/words/third_lift.py > /tmp/zushi6-third.tsv
cmp /tmp/zushi6-third.tsv research-round-6/words/third-lift.tsv
builddir=$(mktemp -d)
export LEAN_PATH="$builddir"
for m in Midpoint RunFactors LiteralSquares CountFactors RepeatedRuns; do
  lean -o "$builddir/$m.olean" "research-round-4/words/$m.lean" || exit 1
done
lean research-round-6/words/DescriptorCount.lean
lean research-round-6/words/PaddedRuns.lean
```
