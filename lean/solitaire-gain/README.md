# 問題13　辺を一本消して増えるのは高々二駒

[REGS 2013 の Question 3](https://dwest.web.illinois.edu/regs/foolsol.html) は Fool’s Solitaire の最大終局駒数が辺の削除でどれだけ変わるかを問う。ここでは削除の前後で連結な有限単純無向グラフに限り、**増える向き**を扱う。[問題13](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/)の半分予想は同じリストの Problem 2 に当たる。

## 一辺の削除

頂点数 $n\ge 2$、$e\in E(G)$、$H=G-e$ が連結なら
$$
F(H)\le F(G)+2.
$$
[規則](SolitaireGain/Rules.lean)では初期穴を一つ選び、ほかの全頂点に駒を置く。連続する二辺 $ab,bc$ で $a,b$ に駒があり $c$ が空なら、二駒を取り $c$ に一駒を置く。$ac$ が辺でもよい。初めから手がなければ零手で終わる。$F$ は初期穴と手順を通じた**合法手が尽きたとき**の最大駒数で、両盤で独立に最大化する。

1. [終局の独立性](SolitaireGain/Game.lean)　連結な盤で隣り合う二駒があれば、そこから空点への道に沿って最初の空点へ跳べる。
2. [修復補題](SolitaireGain/Repair.lean)　各駒に空いた隣点があり、駒どうしを結ぶ辺が全て集合 $Z$ に触れるとする。$Z$ 上の一駒から跳び、着地点にまだ隣駒があればその駒から跳び返す。この一手か二手で $Z$ から一点を外しても二条件を保てる。従って終局までに失うのは高々 $2|Z|$ 駒である。
3. [比較と一辺の場合](SolitaireGain/Gain.lean)　連結全域部分グラフ $H$ での手順を $G$ で再生する。終局の各駒には $H$ で空いた隣点があり、残った駒どうしを結ぶ辺は全て追加辺である。追加辺を覆う任意の $Z$ で修復できる。一辺なら片端だけで足りる。

## 追試

[元の証明](../edge-loss/Reverse.md)の第1節に対応する。Lean 4.37.0-rc1 の [Game](../edge-loss/EdgeLoss/Game.lean)、[Terminal](../edge-loss/EdgeLoss/Terminal.lean)、[Ready](../edge-loss/EdgeLoss/Ready.lean)、[TargetRepair](../edge-loss/EdgeLoss/TargetRepair.lean) から必要な宣言を移し、一辺削除を `SimpleGraph.deleteEdges` で明示した。非同型数や密度の定義は使わない。

[Prove2Me の環境](https://github.com/prove2me/prove2me_workspace/blob/main/references/prove.md)に合わせて Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`、`autoImplicit = false` を指定した。リポジトリ直下から次を実行する。初回は依存物の取得が必要になる。

~~~sh
cd lean/solitaire-gain
lake exe cache get
lake --fail-level=warning build
lake env lean SolitaireGain.lean
lake env leanchecker --verbose SolitaireGain
~~~

[入口](SolitaireGain.lean)の四定理の依存公理は各々 `[propext, Classical.choice, Quot.sound]`。最後の再生では入口を含む五モジュールが表示され、終了コードは 0 となる。これはローカルでの検証である。AI を使って移植・検算した。人による専門査読と新規性の確認は残っている。
