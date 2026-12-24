# 第10巡　語・符号化・立方（問題05・06・07・08）

| 問題 | 第10巡の検証内容と結果 | コード・ログ |
|---|---|---|
| 05 Shuffle square | (1) 第9巡 `33a.delta.gz` の急増を分解し、5分岐頂点のうち頂点 **614** が `386,032 → 6,983,710`（**18.09倍**）、長さ28–30が主要因であることを特定。(2) 第2固定点 $\varphi_2$ で **FIFO幅34** を生成・独立検証済み（4,168,200分岐キュー、478,174,267状態、676,554,675遷移、`completion=false`、`34b.delta.gz` SHA-256 `7d40f99d...`）。(3) 第1固定点 $\varphi_1$ の幅34は60秒プローブで `sweep 0 = 3,161,429` キュー（`33a` の 1.91倍）を出して `sweep 1` 途中に時間切れ。幅34排除は $\varphi_2$ のみに帰属。 | [analyze_w33.py](analyze_w33.py) ・ [analyze_w33.log](analyze_w33.log) ・ [34b.delta.gz](34b.delta.gz) ・ [34b-check.log](34b-check.log) ・ [34b.sha256](34b.sha256) ・ [34a-probe.log](34a-probe.log) |
| 06 Mäkelä | 像長1〜2の全開始位置 `s=0..66` を検査し、`s=0`（31辺）より短い **28辺** の障害（`s=47`）および `s=1`（30辺）を特定（最大失敗長37、末尾35件は終端到達、20件は1,000万ノード上限で打ち切り）。`s=0, 35辺` で1対のみ長さ4を許す探索は500万ノード上限（`res=-1`）で再開点を記録。 | [p06_starts_and_len4.cpp](p06_starts_and_len4.cpp) ・ [p06_results.log](p06_results.log) |
| 07 二進語の平方数 | 内部ラン長を変えた5変数7ラン族 $0^s 1^b 0^a 1^d 0^a 1^b 0^t$ を検証。小規模格子で通常の平方は 400 件が $\lfloor n/4\rfloor+1$ 未満となるが、アーベル平方の重複なし構成的下界（1,3,4,5,7ラン正規表現の明示和）が 1,125 件すべてで真値以下かつ $\lfloor n/4\rfloor+1$ 以上、さらに広域 15,000 件すべてで $\lfloor n/4\rfloor+1$ 以上（最小余裕 $+1$）を達成。 | [explore_07.py](explore_07.py) ・ [analyze_07_families.py](analyze_07_families.py) ・ [prove_07_closed.py](prove_07_closed.py) ・ [prove_07_closed.log](prove_07_closed.log) |
| 08 加法平方 | 第9〜12反復の生存構造（`(1,-7)` が15親→1親、`(7,2)` が3段目で314→1300へ跳躍など）を分解し、**(8,3) と (1,-7) で4段階持上げ（第9〜13反復、語長 7,685,443）** を達成。最小半径はそれぞれ **231**・**469** で、独立スクリプトが直接文字数え上げで各世代の平方・立方値と全4端点ずれ $\le r$ を再検証した。 | [radius_analysis.cpp](radius_analysis.cpp) ・ [radius_analysis.log](radius_analysis.log) ・ [verify_08_gen13.py](verify_08_gen13.py) ・ [verify_08_gen13.log](verify_08_gen13.log) |

## 再現コマンド

```sh
python3 -B research-round-10-nov29/words/analyze_w33.py
python3 -B research-round-9/words/pack_cuts.py unpack research-round-10-nov29/words/34b.delta.gz /tmp/34b.txt
c++ -O3 -std=c++17 research-round-10-nov29/words/p06_starts_and_len4.cpp -o /tmp/p06_fast && /tmp/p06_fast
python3 -B research-round-10-nov29/words/prove_07_closed.py
c++ -O3 -std=c++17 research-round-10-nov29/words/radius_analysis.cpp -o /tmp/radius_analysis && /tmp/radius_analysis
python3 -B research-round-10-nov29/words/verify_08_gen13.py
```
