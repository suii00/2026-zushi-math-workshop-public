# 第19巡　05〜08

| 問題 | 結果 | 確認できた範囲 |
|---|---|---|
| 05　shuffle square | 4文字で、すべての通常平方 $uu$（$\lvert u\rvert\ge2$）と半長12,000以上の全 shuffle square を同時に避ける無限語がある。 | 正規なDyck道で連続する上昇に通常平方の局所禁止を反映。有限グラフと有理数による尾の評価。[証明・原典・次の課題](shuffle.md) |
| 06　Mäkeläの三元語 | 一つの指定文字だけが balanced なら、半長2以上のアーベル平方を避ける最大長は37。無限回避語の全長38窓では、三つの文字すべてがそれぞれ不平衡になる。 | 独立の2実装で、長さ37の8語と長さ38の空集合を含む全層を照合。[有限証明と証人](balance.md) |
| 07　相異なるアーベル平方数 | 長さ $p$ の互いに並べ替えのブロック列の任意の長さ $n$ の因子で、異なる平方が $n/2-2p^2-2p$ 個以上。 | アルファベットを問わない。$n\ge 8p^2+8p$ で元の予想の下界が成立。係数 $1/2$ は交互語で鋭い。[1頁候補](abelian-period.md) |
| 08　長いアーベル立方 | Dekking 固定点の符号長8以下のすべての一様二進像で、任意に長い周期のアーベル立方が現れる。非一様な像へ移す文字数行列の条件も得た。 | 前巡で未認証だった13方向をすべて補い、全66方向を再生。次の課題は非一様な像への適用範囲。[定理・原典・非一様例](codes.md) |

05・07・08は範囲を限定した原稿候補。各元問題の Yes/No は残り、同条件の文献上の数値記録との厳密な更新は確認していない。今回のA・B認定は0件。

## 再現

リポジトリのルートで実行する。05の不等式は有理数と整数で検証し、実数表示は検証後の数値。06の独立検証では文字数接頭和の深さ優先探索と、balanced な二進射影および半語のソートを使う幅優先探索を照合する。07は証明の補助検算、08は発見時の探索を使わず全閉路を検証する。

```sh
python3 -B research-round-19/words/shuffle.py
c++ -std=c++17 -O2 research-round-19/words/balance.cpp -o /tmp/zushi19-balance
/tmp/zushi19-balance 38
python3 -B research-round-19/words/check_balance.py
python3 -B research-round-19/words/check_period.py
python3 -B research-round-18/words/verify_cycles.py research-round-19/words/combined.jsonl
```

08の探索自体を再現するには次を使う。前者は長さ7で残っていた3方向、後者は長さ8でさらに加わる10方向。3プロセスで処理するので出力順は異なりうる。今回は全方向で8世代目までに閉路が得られた。[長さ7の探索](search.log)・[残り10方向](search-eight.log)・[全729組の結果](codes.log)

```sh
python3 -B research-round-19/words/seek.py
python3 -B research-round-19/words/seek.py --eight
```
