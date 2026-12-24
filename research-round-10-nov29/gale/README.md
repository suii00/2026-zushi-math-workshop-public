# 問題02　第10巡　最大山31の全528タイル検証と A8 異山・非XOR構造

1. **最大山31の全528タイル再帰検証（[verify_all_tiles31.py](verify_all_tiles31.py) / [tiles31.log](tiles31.log)）**:
   第4巡の保存表 `RowArray31.lean`（5,456行）の復号値 `classifyWith` に対し、全 **528 タイル** $(a,b)$（$0\le a\le b\le 31$、全 **52,360** 局面、必敗 **1,594** 局面）がすべて局所合法手再帰 `checkTile` を満たすことを独立に全件検証した。408/528 タイルは局面数 $\le 160$（第9巡でLean検証済みの $(0,15)$, $(15,15)$ と同規模）であり、120/528 タイルが $>160$ 局面（最大は $(0,0)$ の 528 局面）。
2. **原問 A8 領域 $3\le a<b<c<d\le 127$ の欠損構造（[gale_a8_defect.cpp](gale_a8_defect.cpp) / [gale_a8.log](gale_a8.log)）**:
   $O(1)$ 最小必敗3部分集合表により $0\le a\le b\le c\le d\le 127$ の全必敗局面を計算（$\le 31$ の 52,360 局面・1,594 必敗と一致）。原問 A8 の相異なる4山すべて3以上の領域では **65,736** 個の必敗局面のうち $a\oplus b\oplus c\oplus d = 0$ を満たすのは **2,171 個（3.30%）** に過ぎず、**63,565 個（96.70%）** が非 XOR であり、ずれ $d-(a\oplus b\oplus c)$ は $-62$ から $+126$ に広く分布する（最小の非 XOR 例は $(5,6,7,8)$）。

```sh
python3 -B research-round-10-nov29/gale/verify_all_tiles31.py
c++ -O3 -std=c++17 research-round-10-nov29/gale/gale_a8_defect.cpp -o /tmp/gale_a8 && /tmp/gale_a8
```
