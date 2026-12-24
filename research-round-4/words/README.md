# 第4巡　問題05・06・07

ローカルのCodexで実行した。Open Math OS公式カタログの `siege-workflow` と `lean-workflow` を読んで使用した。このディレクトリのビルド結果はローカルLean 4.35.0によるもの。以下のコマンドはリポジトリのルートから実行できる。[公式カタログ](https://skills.openmathmodel.org/index.json)

## 07　任意の7ランに対する強い下界の候補

**ちょうど7ランの任意の二進語は、長さを $n$ とすると、文字列として相異なるアーベル平方を少なくとも `floor(n/4)+1` 個含む**という候補を得た。ラン長には上限・単調性・相異性を課していない。7文字の `abababa` の平方は `abab` と `baba` の2個で、加法定数1はこれ以上大きくできない。公開短報の定理1と合わせると、原予想の範囲をラン数6以下から7以下に拡張する候補となる。全ラン数に対する原予想は未解決。これをBに数えるかは「適用範囲の拡張」と「数値記録の更新」の判定、および形式検証の完了に依存する。[公開短報の定理1](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/six-runs-abelian-squares.pdf)・[原予想1](https://arxiv.org/html/2604.23188v1#S1)・[原提案 §3.4](https://doi.org/10.4230/DagRep.4.3.28)

先頭文字を0とする。語の反転は平方数を保存するので、最初と最後のラン長に $a\leq g$ を課せる。平方を、ラン数、先頭文字、端を省いた内部ラン長列、および両端の正の長さ $u,v$ で識別する。これらが一致するときに限り文字列が一致する。単一の窓の内部のラン長は固定されている。

1. 1ランの平方数は文字ごとの最長ラン長を2で割って切り捨てたものの和。3〜5ランでは[前回の平方族](../../research-round-2/words/run_families.py)を使う。5ランの左右側の内部ラン長が等しい場合、端の差 $v-u\in[-2,2]$ の族に絞る。内部ラン長と先頭文字が同じ複数の窓からは、族の最大件数を与える窓を1個だけ採る。これで窓をまたぐ重複なしに下界 $S_5$ が得られる。
2. 6ランは二つの窓の先頭文字が異なり、7ランは窓が一つ。窓の端を $1\leq u\leq A,1\leq v\leq E$ とする。中央で左右を分ける位置を内部のラン $m$（0始まり）の左端から $t$ 文字目とし、$0\leq t<c$ とする。$c$ はそのラン長。ある平方を等長に割る場所は一つだから、この半開区間の規約で異なる $m$ からの重複もない。両端のラン内で切れるものを数えなくても下界となる。
3. 端2個と $m$ を除いた完全な内部ランで、中心と異なる色の「右の総長－左の総長」を $d$、中心と同じ色の「右の総長－左の総長」に $c$ を加えたものを $B$ とする。次表の条件は、左右半語の両色の文字数が一致する条件である。

| 窓のラン数 | $m$ の偶奇 | 端の条件 | 中点の条件 |
|---|---|---|---|
| 6 | 偶数 | $v=-d$ | $2t=B-u$ |
| 6 | 奇数 | $u=d$ | $2t=B+v$ |
| 7 | 奇数 | $v-u=-d$ | $2t=B$ |
| 7 | 偶数 | $d=0$ | $2t=B+v-u$ |

最後の行では $k=v-u$ を $[-B,2c-2-B]$ のうち $B$ と同じ偶奇の値から選ぶ。この区間に $B\bmod 2$ を切り詰めた値を中心に、差 $0,\pm2,\pm4$ のうち区間に入るものだけ数える。区間の端も同じ偶奇なので全て合法。各対角線の格子点数は $\max(0,\min(A,E-k)-\max(0,-k))$。全ての和を $S$ とすると、$S$ は実在する相異なる平方数の下界で、固定除数の整数除算・加減算・条件分岐のみで記述できる。[整数式と全因子の直接計数](seven_runs.py)

正の7整数について $S\leq\lfloor n/4\rfloor$ を問い合わせ、Z3 5.4.1、SRI Yices 2.8.0、cvc5 1.4.2が同じ強い算術否定で `unsat` を返した。cvc5は `produce-proofs` と `check-proofs` を有効にして内部証明を検査した。[3ソルバーが検査したSMT-LIB](seven_runs.smt2)・[Yices公式](https://yices.csl.sri.com/)。ラン長1〜4の全16,384通りでも、平方を部分文字列として直接数え、$S$ が真の値を超えないことを窓の種別ごとにも調べた。長さ列 `(25,3,31,1,2,2,28)` では5ラン以下の平方は全部合わせても21個だった。原予想の下界は23個、今回の強い下界は24個。同じ語で今回の $S=167$、実数398。この例では6・7ランを加えることに実質的な意味がある。

Lean 4.35.0で上表の4行を、実際の二進文字列の左右半語が並べ替えで一致する条件と同値であることまで確認した。対角線と偶奇区間は、式で計算した件数の `Fin` の元で過不足なく番号付けでき、番号が異なれば端も異なる。また、正のラン長列と先頭文字が実際の語を一意に決めること、両端を切り詰めて得た語が元の窓に連続して出現することを証明した。[中点と平方](Midpoint.lean)・[4場合と件数](WindowCounts.lean)・[語・因子の一意性](RunFactors.lean)

個々の語では、正の半長をもつ全因子を生成して `List.Perm` で平方を選び、同一文字列を除いたリストの長さを取る。ラン長が全て1または2の128語では、この定義で強い下界をLeanカーネルで全数証明した。さらに全ラン長が $a,b,a,b,a,b,a$ という無限の2変数族について、周期 $a+b$ の二重反復を始点をずらして $a+b$ 個の相異なる平方として構成し、同じ下界をLeanだけで証明した。[因子の個数への接続](CountFactors.lean)・[無限部分族の定理](RepeatedRuns.lean)。全正整数への拡張には、これらの補題を使って窓をまたぐ族の和集合を数え、その濃度が整数式 $S$ 以上であることを結び、整数式全体の不等式をカーネルで再生する作業が残る。[因子の定義と128語の定理](LiteralSquares.lean)・[実行記録](results.txt)

同じ文字のラン長列が各々広義単調な場合は、反転対称性から偶数位置の長さを非減少に取り、奇数位置の順序を2方向、各隣接長で等号または狭義の2通りを選んだ。全 $2\cdot 2^5=64$ 分岐に対し、単色と3・4ランの平方族だけから下界を選べる。等しい長さは一つの群にまとめ、各色の増加列の最初と隣接差について、偶奇で許される最小の正の増加量1または2を取る。各接頭部で長さの和が「最小増加量の和と余分な偶数の和」に分かれることを `prefix_decomposition` で形式化した。余分な長さはその群以後の全位置への2ずつの加算で再現できる。方向の重複を含む1,944の最小代表全てで下界が成り立ち、どの許容増分でも「選んだ個数の4倍から語長を引いた値」が減らないことをLeanカーネルで確認した。Lean定理 `all_generated` の対象は、列挙した根と増分から生成される全ベクトル。別の記号検査で64分岐の被覆と、各分岐で選んだ式が1・3・4ラン族の個数以下であることを検算した。[増分の一般定理](StepBounds.lean)・[64分岐の算術証明書](PatternBounds.lean)・[式と被覆の照合](audit_patterns.py)

2026年11月26日、“seven runs” / “7 runs” / “six runs” + “abelian squares”、および “Binary Words Containing Few Abelian Squares” + “seven runs” で類似結果を検索した。確認した範囲で7ラン全体の下界を示す先行稿は見つからなかった。Fazekasほかの予想4の等号条件には `abab` が反例だが、同論文Table 1がまさにこの語と平方数1を掲載し、trureturingにも同じ反例の形式化がある。[予想4・Table 1](https://arxiv.org/html/2604.23188v1#S1)・[公開済みの等号条件反例](https://www.trureturing.org/research/fazekas-abelian-square-equality-refutation/)

```sh
python3 research-round-4/words/seven_runs.py check --grid 4
# 記録に用いた版は z3-solver==5.4.1.0
python3 research-round-4/words/seven_runs.py prove --smt2 /tmp/zushi-seven.smt2
builddir=$(mktemp -d)
export LEAN_PATH="$builddir"
yices-smt2 research-round-4/words/seven_runs.smt2
# cvc5==1.4.2 のPythonバインディングを使用
python3 research-round-4/words/check_smt.py research-round-4/words/seven_runs.smt2
python3 research-round-4/words/audit_patterns.py
for module in Midpoint RunFactors WindowCounts LiteralSquares CountFactors RepeatedRuns StepBounds PatternBounds; do
  lean -o "$builddir/$module.olean" "research-round-4/words/$module.lean"
done
```

## 06　25,379文字を超える接合と対符号

原著者の長さ25,379の語を $W$ とする。$W[0:i]$ と、文字の置換6通り・前後反転の有無の像 $V$ の $V[j:]$ を $i>j$ の条件で接合し、必ず元より長くした。左右内部は元から半長2以上の平方を含まないので、境界をまたぐ全候補を短い半長から調べた。50万試行が全て棄却され、各棄却では得られた左右ブロックそのものの3文字の個数を再確認した。最初の衝突の半長が128を超えたのは6試行で、最大は183。記録を超える語は得られていない。[原著者の語](https://www.algebra.fi/keranen/research/web110117/aa2f15796_aa2f25379_aa2fr1928%2BMore.html)・[接合探索](join06.cpp)

同じ探索を全切断位置に拡張し、無挿入の **3,864,714,120組**、間に `a`、`b`、`c` のいずれか1文字を挿入した **11,595,056,040組** の全てで違反を見つけた。合計 **15,459,770,160組** は異なる「切断2か所・変換・挿入」の数で、できあがる語の重複を含む。いずれも接合後の長さは25,379より大きい。無挿入は $i>j$、1文字挿入は $i\geq j$ であり、空の左右片も許した。

半長 $h$ 以下の違反が境界に出るかは、左片末尾と右片先頭のそれぞれ最大 $2h-1$ 文字で決まる。短い片は実際の長さで区別する。$h=2,4,8,16,32,64$ の順に同じ近傍を持つ切断位置をまとめ、これらの半長を通過したクラスの切断対は全て個別に検査した。最も遅く現れた最初の違反の半長は1,999。20文字接頭部の全切断・全変換・有無4種の橋渡し、計10,836組で、逐語的に半分ずつソートする全因子検算が返す最初の違反の半長・開始位置とも一致した。各変換について、クラスで棄却した組数と全検した残りの組数の和を組合せ的な総数と照合した。次に記録更新を狙う際は、公表語内部の2か所を同時に変える方法が残る。[全位置・接合の探索](all_joins06.cpp)・[変換別の件数](all-joins-results.txt)

別に、Keränenの四文字固定点の隣接する異なる有向対12種を、それぞれ長さ2の三元語に置換した。最初の85文字ブロックを左から読み、最初に現れた対に9通りの出力を分岐。平方を含む接頭辞に至ると、未定の $12-s$ 個の対の全 $9^{12-s}$ 割当を同じ証拠で棄却できる。233,169の棄却接頭辞が $9^{12}=282,429,536,481$ 通り全てを被覆し、最も遅い初違反も出力30文字目だった。次の構成では対符号の長さを一定に固定する制約を外す。[原典 Problem 1](https://algebra.fi/keranen/ias2002/NewAbelianSquare-FreeDT0L-LanguagesOver4Letters.html)・[Keränenの85文字置換](https://www.algebra.fi/keranen/research/g85structures.html)・[被覆の全探索](pair_blocks06.cpp)

```sh
workdir=$(mktemp -d)
curl -fLs 'https://www.algebra.fi/keranen/research/web110117/aa2f15796_aa2f25379_aa2fr1928%2BMore.html' -o "$workdir/word.html"
python3 research-round-1/05-08/extract_06.py "$workdir/word.html" "$workdir/word" "$workdir/reverse"
c++ -O3 -std=c++17 research-round-4/words/join06.cpp -o "$workdir/join"
"$workdir/join" "$workdir/word" 500000 "$workdir/survivor"
c++ -O3 -std=c++17 research-round-4/words/pair_blocks06.cpp -o "$workdir/pairs"
"$workdir/pairs"
c++ -O3 -std=c++17 research-round-4/words/all_joins06.cpp -o "$workdir/all"
"$workdir/all" "$workdir/word" --self-check
for variant in $(seq 0 11); do
  "$workdir/all" "$workdir/word" "$variant" "$workdir/survivor"
  for bridge in a b c; do
    "$workdir/all" "$workdir/word" "$variant" "$workdir/survivor" "$bridge"
  done
done
```

## 05　幅31の閉包を証明するデータ構造

二つの置換語に対する公開短報の上限は幅30、前巡の独立C++検算は幅31。今回、長さ160の因子グラフ上で、状態ごとのFIFO先頭を1〜4文字だけ正確に保持する過大近似を作った。FIFO全長を保存し、忘れた文字が取り出し端に現れると4文字に分岐する。両グラフとも空キューに至る偽の経路があり、同じ経路を正確なFIFOでたどると不一致になる位置も確認できた。先頭4文字では最短の偽完了が第1固定点で12ステップ、第2固定点で16ステップ。先頭4文字による圧縮だけでは、幅31の帰納的証明書にならない。[公開定理1](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/shuffle-bounded-width.pdf)・[前巡の幅31検算](../../research-round-1/05-08/05-result.json)・[過大近似](fifo05.cpp)

続いて情報を落とさず、キュー長と文脈ごとに、到達可能なキュー集合の同じ接尾部を四分木で共有した。先読みも、許される各経路からFIFOを最も早く取り出す4分木を生成して共通部分を取る。幅7、12、17、20で、全ての到達状態数が前巡の1状態ずつ列挙する実装と一致した。幅17で圧縮後の最終ノードは第1で262,822、第2で487,305。到達根と許容状態の根から到達できるノードだけを残す回収を実装した。幅20では第1の2,471,606状態が947,322ノード、第2の3,124,829状態が1,283,259ノードに収まった。幅31の四分木証明書および形式検証は未完。[正確な四分木版](trie05.cpp)・[件数比較](results.txt)

幅7の2個の証明書はそれぞれ16,906バイト、7,788バイト（gzip）。独立Python読取器は根を展開して全初期状態と全遷移を調べ、遷移後の状態が証明書にない場合、実際の今後のラベル列を使って先読み条件を満たさないことを検算する。第1は29,851遷移、第2は15,935遷移が合格。第1の全ての長さ1の初期根を消した破損版は意図どおり拒否された。[第1証明書](width7-1.trie.gz)・[第2証明書](width7-2.trie.gz)・[独立読取器](check_fifo05.py)

```sh
workdir=$(mktemp -d)
c++ -O3 -std=c++17 research-round-4/words/fifo05.cpp -o "$workdir/fifo"
c++ -O3 -std=c++17 research-round-4/words/trie05.cpp -o "$workdir/trie"
c++ -O3 -std=c++17 research-round-1/05-08/width_check.cpp -o "$workdir/flat"
for id in 1 2; do
  python3 research-round-1/05-08/width_graph.py "$id" "$workdir/graph"
  python3 research-round-4/words/check_fifo05.py "$workdir/graph" "research-round-4/words/width7-$id.trie.gz"
  for k in 1 2 3 4; do "$workdir/fifo" "$workdir/graph" 31 "$k"; done
  for w in 7 12 17; do
    "$workdir/trie" "$workdir/graph" "$w" 4500000
    "$workdir/flat" "$workdir/graph" "$w" 22
  done
  "$workdir/trie" "$workdir/graph" 20 3500000
  "$workdir/flat" "$workdir/graph" 20 24
done
```
