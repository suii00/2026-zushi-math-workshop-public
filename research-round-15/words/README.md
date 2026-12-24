# 第15巡　問題05〜08

## 05　第2固定点の幅35

公表した短報定理1の第2固定点成分で、同条件の排除幅を30から35へ進めた（手元の前値34）。保存証書を展開し、生成と異なるC++検査器で702,645,321状態・996,191,361遷移を再生した。空へ戻る遷移は0。全初期辺と長さ4以下への遷移はLean 4.36.0とleancheckerで再検査した。第1固定点は前巡までの確定値33。今巡で扱った新しい幅は第2固定点のみ。次は幅依存の先読みで生じる分岐を特徴づける。[1ページPDF](handoff-05.pdf)・[原典と証明](handoff-05.md)・[圧縮証書](35b.delta.gz)・[全層と低層の再生ログ](35b-kernel.log)

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 python3 -B research-round-15/words/replay.py --kernel
```

C++のみの検査は末尾の `--kernel` を外す。証書の再生成は、第10巡の生成手順でグラフ番号を2、幅を35とする。[生成ログ](35b.log)・[生成コマンドの基礎](../../research-round-10/words/README.md)

## 06　Keränen種語を文字ごとに写す一様符号の障害

各入力文字 a,b,c,d の像を、共通の長さ $L$ の三元語として任意に選ぶ。$1\le L\le10$ の各 $L$ について、85文字の種語の先頭から何文字を、半長2以上のアーベル平方を作らずに写せるかを全探索した。最大入力文字数は $L$ の順に **12, 7, 9, 8, 8, 7, 8, 10, 7, 7**。したがってこの10種類の像長はいずれも種語全体を写せず、この種語を含む無限語に対する同型の一様符号も排除される。第14巡で扱った隣接対の符号とは定義が異なる。

隣接対の像長を1〜3とする第14巡のクラスでも、開始位置2、3、4、5の各32辺には生存符号を得た。各出力から画像を復元し、すべての半語対を文字通りソートして照合した。[具体的な出力](pair-witnesses.log)・[画像の復元](pair-check.log)

長さ4では先頭8文字 `abcacdcb` を通せるが、続く c を加えると全43,046,721割当が失敗する。色対称性を使わず、両半語を直接ソートする別実装では8文字の生存割当42、9文字は0。一般の三元無限語についてのMäkeläの問いは残る。次は、一様性を外して異なる入力文字の像長を独立にする。[像と全数結果](uniform.log)・[独立検査](uniform4-check.log)・[第12巡の06-3](../../research-round-12/candidates-06-11.md)

```sh
c++ -O3 -std=c++17 research-round-15/words/uniform.cpp -o /tmp/z15-uniform
for l in 1 2 3 4 5 6 7 8 9 10; do /tmp/z15-uniform "$l" 0 85; done
c++ -O3 -std=c++17 research-round-15/words/uniform4_independent.cpp -o /tmp/z15-literal
/tmp/z15-literal
python3 -B research-round-15/words/check_pair_witnesses.py
```

## 07　欠陥の位置と7ラン語の正確な個数

12月7日の追加証明で、候補07-2の全位置についてアーベル平方が $\lfloor n/4\rfloor+1$ 種類以上あることが分かった。中央での証明には欠陥付近の $a+b$ 種類の因子を使う。[全位置の定理・再現手順](central-defect.md)・[文字列の検算とLeanのログ](central-defect-check.log)

第14巡で有限試験を行った長い周期語の候補07-2に対して、任意の反復数・ラン長で、未処理の欠陥位置が中央高々5か所となる部分定理を得た。片側の周期因子で構成する普通の平方だけで $\lfloor n/4\rfloor+1$ 個を確保できる。第12巡の非対称7ラン族では偶数中央ランの正確な個数と、中央への1文字挿入に伴う増減を全称式にした。[1ページの引き渡し](handoff-07.md)・[中央以外の欠陥の証明](off-center.md)・[偶数中央ランの証明](even-ends.md)

```sh
python3 -B research-round-15/words/even_ends.py
python3 -B research-round-15/words/off_center.py
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean -o /tmp/OffCenter.olean research-round-15/words/OffCenter.lean
(cd /tmp && ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 LEAN_PATH=. leanchecker OffCenter)
```

## 08　3,749文字語の全位置で局所延長を検査

既存の二進語の任意の位置で $r$ 文字を削り、任意の $r+1$ 文字を挿入して長さ3,750にした。$0\le r\le12$ の全61,252,272編集（同じ語を与える重複を含む）で、周期3以上のアーベル立方が現れた。各編集の最初の禁止周期の最大は281で、$r=0$ に限ると100。よって周期3から281までの検査ですべての局所編集を排除でき、280まででは排除できない候補がある。元の語を変えない因子には禁止立方が元来存在しないため、編集箇所にかかる因子を調べれば十分。各 $r$ の最大を達成した候補については、編集位置での枝刈りを使わず語全体を走査する別コードで最小周期を確認した。[全探索](splice.log)・[最大を達成する候補の再検査](splice-check.log)・[元の語](../../research-round-1/05-08/08-word-3749.txt)

さらに、同じ語の順方向・逆方向で末尾128、512、1,024、1,500文字を一旦外してDFSで再構成した。各200万状態の全8試行で得た最長は3,749。こちらは計算予算内の観察で、各接頭辞の可能なすべての延長を排除したものではない。次は二つの離れた局所編集で、最初の編集が新たに生んだ立方を二つ目の編集で壊せるかを検査する。原問の二進無限語は未解決。[再構成ログ](suffix.log)・[原著 §3](https://arxiv.org/pdf/1507.02581#page=5)

```sh
c++ -O3 -std=c++17 research-round-15/words/splice_cube.cpp -o /tmp/z15-splice
for r in 0 1 2 3 4 5 6 7 8 9 10 11 12; do /tmp/z15-splice research-round-1/05-08/08-word-3749.txt "$r" /tmp/z15-survivor; done
python3 -B research-round-15/words/check_splice.py
```

末尾DFSは [finite_words.cpp](../../research-round-1/05-08/finite_words.cpp) をC++17・`-O3`でコンパイルする。元の語またはその逆順を第2引数として、`finite_words 8 入力語ファイル 切り詰め数 4096 2000000 15 /tmp/z15-best` を実行した。
