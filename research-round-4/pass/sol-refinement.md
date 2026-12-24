# 107,644を超える下界の独立査読

**結論。** 前巡の107,644に対する **+1 は一組だけの局所計算**から従う。137,116は、それとは違い、旧署名ごとに長さ3の接尾辞の結果を区別する追加集計を要する。独立した合法手DPで、137,116と全精密化集合を再現した。この文書での137,116は計算付き下界であって、Lean認証済みの値は各ビルドの最終定理を参照されたい。[前巡の107,644](../../research-round-2/games-sequences/report.md)・[第4巡の方法](refine_profiles.py)

## 107,645への3行

1. 第2巡では8桁の接頭辞を、共通の接尾辞0・1・2桁に対する73ビットで区別し、107,644個の署名を得た。[第2巡報告](../../research-round-2/games-sequences/report.md)
2. 8桁接頭辞 $(0,0,2)$ と $(1,2,2)$ の旧署名はともに全零だが、3桁接尾辞の低位三つ組 $(1,0,5)$ を付けると、前者の $(1,0,21)$ は非必敗、後者の $(9,16,21)$ は必敗。[局所計算](sol-refinement.log)
3. 旧全零クラスの代表をこの二つに置き換えれば、他の旧署名の代表は元の73語で区別できるので、107,645状態が必要。

この証人は第2・3巡の既存の記述には見つからなかったが、既知の小さいmex再帰だけで確かめられる。$(0,0,2)$ の接頭辞の署名が全零なのは、$2r\le c$ に対し $a,b<r$ なら $F(a,b)\le a+b+1<2r$ のため。$(1,2,2)$ の接頭辞については、下の小行列に $[2r,3r)$ 内の値が一つもない。新しい接尾辞での区別は $F(1,0)=2$ と $F(9,16)=21$ の2値で十分であり、旧計算の大きな表を再集計する必要はない。[短報p.1の再帰](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf)

| $r$ | $a=r,\dots,2r-1$、$b=2r,\dots,3r-1$ の補完高さ（行順） |
|---:|---|
| 1 | $(0)$ |
| 2 | $(7,3),(0,2)$ |
| 4 | $(5,6,13,14),(4,7,14,15),(2,4,15,16),(0,5,16,17)$ |

## 大きい下界のために必要な情報

- 各旧署名を一つのクラスとする。各座標が128未満の8桁接頭辞だけについて3桁の共通接尾辞を調べ、そこで $k$ 種類の3桁署名があればその旧クラスで $k$ 個を選ぶ。該当する小さい接頭辞がないなら旧クラスの既存代表を一つ残す。異なる旧クラス同士を比べるために、高さ1023を超える局面は不要。
- 小さい箱に現れる旧署名は30,718、同じ箱での旧・新の組は60,190、差は29,472。従って107,644 − 30,718 + 60,190 = 137,116。4,361クラスが実際に分かれた。旧全零クラス単独でも新署名が5,258種類あり、このクラスだけ別計算しても112,901になる。
- 第2巡の3桁接尾辞の53,968種類は、7桁の接頭辞にゼロ列を一つ加えれば、この小さい箱に対する3桁**単独**の署名数と同じ。ただし旧73ビット署名とどのように重なるかが記録されていないため、107,644に加算はできない。旧2桁・全73ビットの数だけから得る小さい箱の旧署名の粗い上限は $26{,}218+(107{,}644-73{,}024)=60{,}838$ で、これと53,968の比較では分割すら強制しない。上の具体的な一組が +1 を与える。107,644の探索域は各座標0〜255の全順序付き接頭辞なので、座標交換では旧署名集合を広げられない。[第2巡の切断位置比較](../../research-round-2/games-sequences/report.md)

## 再現

C++では1024³の順序付き局面を辞書順に調べ、パス有無それぞれについて合法手が到達できる既出の必敗局面があるかを残り二座標ごとに保持する。使用済み側と未使用側を各局面で順に更新し、未使用側の判定では同じ局面の使用済み側をパス先として確認。XOR公式、二変数mex、座標整列は使わない。必敗点だけを出力署名のビットに変換する。

旧署名の順に、旧3マスク、該当する小さい代表の新マスク数、各新マスクの64ビット8要素を順に並べた。整数はすべて64ビットのリトルエンディアン、新マスクは8要素の辞書式順序とした。C++とPythonの全7,296,768バイトが一致した。前者は合法手DP、後者の `refine_profiles.py` はmexと整列済み三山の二実装を照合するので、別の実装三つで比較したことになる。[C++](sol_refine.cpp)・[ログ](sol-refinement.log)

```sh
cd research-round-4/pass
clang++ -O3 -Wall -Wextra -std=c++17 sol_refine.cpp -o /tmp/sol-pass-refine
/tmp/sol-pass-refine /tmp/sol-pass-groups.bin
shasum -a 256 /tmp/sol-pass-groups.bin
python3 -B refine_profiles.py
python3 -B - <<'PY'
from pathlib import Path
import struct
from refine_profiles import completions, full_cube, profiles
t = completions(1024)
old, groups = profiles(lambda side,r: full_cube([row[:side] for row in t[:side]],r))
limbs = lambda x: tuple((x >> (64*i)) & ((1<<64)-1) for i in range(8))
encoded = bytearray()
for sig in sorted(old):
    variants = sorted(map(limbs,groups.get(sig,())))
    encoded.extend(struct.pack('<4Q', *sig, len(variants)))
    for v in variants:
        encoded.extend(struct.pack('<8Q', *v))
assert Path('/tmp/sol-pass-groups.bin').read_bytes() == encoded
for q in [(0,0,2),(1,2,2)]:
    for r in (1,2,4):
        assert not any(t[r*q[0]+i][r*q[1]+j]//r==q[2]
                       for i in range(r) for j in range(r))
assert t[1][0] != 21 and t[9][16] == 21
print('Exact byte-for-byte match and explicit old-zero split verified')
PY
```
