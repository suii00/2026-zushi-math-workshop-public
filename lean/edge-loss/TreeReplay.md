# 木の手順の証書から盤全体の合法手順へ

2026年12月25日。問題13。[木の要求語](TreeWords.md)の費用計算と、[ゲームの定義](EdgeLoss/Game.lean)にある実際の跳躍を接続した。[局所証書の検査](EdgeLoss/TreeReplay.lean)と[親を加える操作](EdgeLoss/TreeLift.lean)の二段階からなる。名前空間はいずれも `EdgeLoss.TreeReplay`。

## 何を証明したか

局所盤を $V$、外側を $W$ とし、盤全体の頂点を $V\sqcup W$ とする。局所盤の占有を $P$ から $Q$ にする証書の検査が通り、その要求語 $w$ を外側が占有 $S$ から $T$ まで実行できれば、盤全体で
$$
 P\sqcup S \longrightarrow^* Q\sqcup T
$$
という合法手順がある。矢印は `Relation.ReflTransGen (Jump G)` である。局所盤の全ての辺が全体に残っていれば、余分な辺があってもよい。さらに $P,S$ を合わせてちょうど一穴、$Q,T$ を合わせて盤全体で独立なら、`Realizes.finish` が `Finish G` を与える。従って $F(G)\ge |Q|+|T|$ である。

この定理の外側に関する仮定 `Supply G x T S w` は、文字ごとに外を自由に初期化できるとは仮定しない。各文字の直前と全ての文字の後に、外の点だけを使う合法手順を許す。文字の実行自体では次の通り外の占有を更新する。根は $x$、その隣の局所点は $y$、外の点は $p,g$ である。$xp$ は常に辺で、$g$ を使う場合には $pg$ も辺とする。

| 証書の命令 | 文字 | 実際の跳躍 | 外の変化 |
| --- | --- | --- | --- |
| `.jump a b c` | なし | $(a,b,c)$ | 変化なし |
| `.fill` | F | $(g,p,x)$ | $g,p$ の駒を消す |
| `.send y` | S | $(p,x,y)$ | $p$ の駒を消す |
| `.emit` | E | $(x,p,g)$ | $p$ の駒を消し、穴 $g$ に置く |
| `.receive y` | R | $(y,x,p)$ | 穴 $p$ に置く |

`check` は各命令の局所の辺・駒・穴と最後の占有の完全一致を調べる。`sound` は各命令を外側の準備手順と合わせて実際の一手に戻す。`Realizes H x P Q w` はこの結論を任意の外側と全体のグラフについて要求する。証書を忘れてもこの性質は残る。

## 親を加えても合法性が保たれる理由

新しい親を一頂点の型 `Unit` で表す。親の初期占有を $o$、目標を $z$ とすると、親の外側が `TreeWords.lift z o w` を実現できるとき、子から見た外側（親とその外側）には $w$ の供給手順がある。これが `supply_lift` である。

子の F、S、E の直前に親が空なら、親の F で埋める。続く子の F と E は、それぞれ親の S と R になる。子の S は親の外の駒を使わない。子の R の直前に親が埋まっていれば、親の E で空ける。最後に親の占有を $z$ に合わせる。この前処理と後処理は、子から見れば外側だけの合法手順である。

`Realizes.child` はこれを使って一つの子を処理する。`Children.append` は二つの森を順に処理する。左の語が空なら $a=o$、それ以外では最後の要求が R なら $a=1$、残りは $a=0$ とする。この中間の占有なら
$$
 \operatorname{lift}(z,o,w t)
 =\operatorname{lift}(a,o,w)\,\operatorname{lift}(z,a,t)
$$
と分割できる。左を処理する間は右の全ての点を固定し、次に逆の役割で処理する。余分な要求は増えない。`Children.empty` が空の森を扱い、`Children.lift` が親を含む一つの木の `Realizes` を返す。このため、子の内部手を親の要求語に記録せずに、各子の合法性の証明を合成できる。

## 費用・初期穴の検査と追試

`Cert` に満杯からの手順、代替手順の初期穴（満杯も可）、代替手順を入れる。`verify_sound` は両手順で同じ目標に到達する `Realizes` と、[数値帰納](EdgeLoss/TreeWords.lean)への入力 `TreeWords.Bounds` を与える。代替手順で初期穴を使う場合に限って `TreeWords.Ready` も要求する。先頭を調べる際に内部手は数えない。

Lean ファイルの末尾では道 $P_5$ の R を含む手順と、道 $P_8$ の二通りの手順を `decide` で検査する。後者は根 0、目標 $\{1,3,5,7\}$ である。初期穴 4 からの手順は $(6,5,4),(3,4,5),(1,2,3)$ の三手を経て S、F、E を要求する。最初の二文字 SF が初期穴の条件を満たす。

リポジトリのルートから、指定された Lean ツールチェーンと mathlib を使って次を実行する。

```sh
cd lean/edge-loss
lake --fail-level=warning build EdgeLoss.TreeReplay EdgeLoss.TreeLift
lake env lean -DwarningAsError=true EdgeLoss/TreeReplay.lean
lake env lean -DwarningAsError=true EdgeLoss/TreeLift.lean
```

[まとめて検査する入口](EdgeLoss.lean)の `#print axioms` で確認した六定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` の三つである。

**検証の境界。** 今回の一般証明は証書の健全性と手順の合成を扱う。[証書の全件検査](TreeCertificates.md)では十二点以下の木と目標の手順をこの検査器で再生した。木の列挙の完全性の形式化、任意の木をこの和型の帰納へ移す処理、応用先で外の供給ができることは別に示す必要がある。原問全体の Lean 証明や、新規性の主張には当たらない。AI による実装と Lean の検査であり、人による査読は未確認である。
