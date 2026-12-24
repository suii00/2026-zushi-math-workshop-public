# 問題04　第10巡　4096表と3腕対称性による 1,833,381 状態の下界

第9巡の 140,213 状態（1024表・第3山拡張）に続き、まず同じ 1024 表の3腕対称和で **141,035** 状態を確認した上で、計算表を $4096\times 4096$（最大補完値 $5,622 < 8,192$）へ拡張し、厳密非ハッシュ証書により **1,833,381 状態以上** の下界を証明・独立検証した。[1ページの引き渡し](handoff.md) ・ [独立査読記録](../review/independent-review.md)

## ファイルと再現

- [three_arms_1024.py](three_arms_1024.py) / [three_arms_1024.log](three_arms_1024.log) / [three_arms_1024.tsv](three_arms_1024.tsv): 1024表の3腕対称和による **141,035** 状態（`split=701, add=3,919`）。
- [ThreeArms1024.lean](ThreeArms1024.lean): 外部 Lean 4.35.0 環境向けの定理雛形（本環境では `lean`/`lake` がサンドボックス外のため未コンパイル）。
- [certify_4096.cpp](certify_4096.cpp) / [certify_4096.log](certify_4096.log): 4096表と 0..2列（$[0,1024)^3$）・3列（$[0,512)^3$）・3腕4列（$[0,256)^2\times[0,512)$ 対称3腕）による厳密無衝突証書生成。
- [independent_dp_4096.cpp](independent_dp_4096.cpp) / [independent_4096.log](independent_4096.log): 非ビットセット別実装と $160^3$ 直接合法手DPによる全証書再検証。
- [witnesses_4096.bin.gz](witnesses_4096.bin.gz) / [witnesses_4096.sha256](witnesses_4096.sha256): 全 1,833,381 代表の圧縮証書と SHA-256。

```sh
python3 -B research-round-10-nov29/pass/three_arms_1024.py
gunzip -k research-round-10-nov29/pass/witnesses_4096.bin.gz
c++ -O3 -std=c++17 research-round-10-nov29/pass/independent_dp_4096.cpp -o /tmp/ind_dp_4096 && /tmp/ind_dp_4096
```
