# 問題04　第9巡　第3座標を拡大した140,213状態の下界

対象は第8巡と同じ、上位桁から固定順の三山の必敗性を判定する、先頭零列を許す有限DFAである。原典は14,172状態、第6巡の形式下界は137,870、第8巡で139,820。今回は第3座標の大きい接頭辞を新たに区別して **140,213** を得た。判定機械の存在そのものは未解決である。[公開短報付録A定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)・[第8巡](../../research-round-8/pass/README.md)

## 第3山を広げられる理由

勝敗表の添字は最初の二山 (A,B) で、値 C(A,B) が唯一の必敗となる第3山の高さである。従って表の仮定は A,B<1,024 である。前巡は8桁の接頭辞 (a,b,c) の各座標を64未満に制限した。今回は a,b<64、c<128 とする。4列の続き (x,y,z) を加えた (16a+x,16b+y,16c+z) のうち、最初の二つは1,024未満に収まる。一方、最大2,047の第3座標は等式 C(16a+x,16b+y)=16c+z の右辺として扱える。この等式と必敗性の対応、ならびに同じ状態に達した二代表の4列の応答が等しいことをLeanで証明した。[元のゲームからの表の健全性](../../research-round-4/pass/PassGame.lean)・[長方形の検証](RectBound.lean)

## 証人と独立照合

64×64×128の全524,288接頭辞から、同じ旧鍵で異なる4列の応答を持つ577群、3,674代表を選んだ。異なる旧鍵は長さ0～3列の接尾辞で区別できる。旧集合と新集合の共通部分は高々577個なので、第4巡の137,116代表と合わせて137,116＋3,674−577＝140,213状態になる。第3座標を63までとすると139,820、79までで140,146、87で140,213。これより127まで新たな分割は生じなかった。各群と4列の応答は無順序三山を最大山順に解く別の合法手DPで照合した。このDPでは2,048未満の三山を計算してから元の順序へ戻し、第3座標の値が1,024を超える実局面も覆う。[全代表](rect-codes.tsv)・[矩形探索](rectangle.log)・[独立照合](independent.log)

## 再現

Python 3.9以上、Lean 4.35.0、Mathlib v4.35.0。最初の2行はリポジトリ直下で実行する。最後のコマンドは、Mathlibでビルド済みの第4巡証書を渡すと3,674代表の旧鍵と4列応答を154個の小証書（24本×153区間と2本の末尾区間）で検査する。各代表の判定はカーネルの `decide +kernel` を用いる。`WORKSHOP` はリポジトリの絶対パス。[検査器](../../research-round-8/pass/verify_groups.py)・[第4巡の環境](../../research-round-4/pass/README.md)

```sh
python3 -B research-round-9/pass/rectangle.py
python3 -B research-round-9/pass/check_rect.py
lake env python3 -B "$WORKSHOP/research-round-8/pass/verify_groups.py" /tmp/pass-proof-137116 /tmp/pass-proof-140213 --rectangle --jobs 3
```

全154区間と最終宣言 `PassNim.Large.bound140213` はコンパイル終了0。最終依存公理は `propext, Classical.choice, Quot.sound`。[ビルドログ](kernel.log)・[最終定理と全区間の結合](State140213.lean)・[1ページの引き渡し](handoff.md)

## 原典照合と残る問い

2026-11-27に原典定理2と、公開検索語 `three-pile Nim with a pass finite automaton lower bound`、`Nim with a pass binary P-positions` の後続資料を確認した。Low・Chanはパス付き三山の必敗局面を考察する。Larsson・Manabe・Miyaderaは減算版を扱い、通常版の三山での公式を未解決と述べる。Carretの分割和の定理は特定の山の組を扱う。照合した箇所から、ここで使う577群の3,674通りの同時分割の直接の導出は得られなかった。未収録の既報まで含む初出性は未確認。[Low・Chan 2015](https://math.colgate.edu/~integers/pg2/pg2.pdf)・[Larssonほか 2026](https://arxiv.org/abs/2605.14321)・[Carret §3](https://arxiv.org/html/2608.14230v1#S3)・[従前の文献照合](../../research-round-4/pass/large-sources.md)

次は大きな座標が第1・第2山にある接頭辞も検討する。入力順は固定されるため、三山の勝敗の対称性を使って接尾辞のビット位置も正しく置換し、異なる向きの代表間で同じ実際の接尾辞を使って区別する必要がある。
