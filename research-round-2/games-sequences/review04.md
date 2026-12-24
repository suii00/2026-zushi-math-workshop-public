# 問題04の独立査読

公開短報の定理2と同じく、共有パスは未使用で、全山0では使えない。3座標を固定順で上位桁から同期して読む決定性有限オートマトンを対象とし、先頭ゼロを許す。今回は10ビットの三山、すなわち各高さ0〜1023をすべて扱った。上位8桁の接頭辞は256³個、下位2桁の末尾は64通り。二つの接頭辞で異なる64ビットマスクが得られれば、同一の末尾で答えが分かれるので異なる状態が必要になる。ソート済みの三山だけを入力する機械では、この共通末尾の適用条件が変わる。有限状態機械が存在するか、一般の勝敗判定式があるかは残る。[公開短報・定理2と付録A](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)

| 上位3座標を A, B, C とする集計範囲 | 異なるマスク |
|---|---:|
| 短報の A ≤ B < 128 | 非空14,172 |
| 第1ラウンドの A, B < 128 | 空を含め26,218 |
| 第1ラウンドを全座標置換で閉じる | 非空32,447 |
| A, B, C < 256 | 空を含め73,024 |

各接頭辞では全末尾を使う。2番目の範囲を置換で閉じると、3座標のうち少なくとも二つが128未満になる。ゲームの対称性は入力と末尾の同じ座標置換に対応し、マスクのビット位置も置換される。全域で非空の接頭辞は241,471個。空マスクの具体例は (0,0,255) である。[今回の列挙](pass_states.py)・[第1ラウンドのコード](../../research-round-1/04-09-11-12/pass_masks.py)

Hirsch の定理3.1と、その三山への適用により、固定した二山に対して必敗にする第三座標が一意に決まる。残りは既知の supermex で、行・列に現れた値と、パス先の通常 Nim が必敗となる xor 値を除いて最小を取る。Askgaard の固定行の加法周期性、Low–Chan の分類、Larsson らの制限付き引き算ゲームも確認した。既知結果だけから73,024または107,644を新しい有限列挙なしで3行以内に出す導出は確認できなかった。前者と同様、後者の3行の論証に必要な数値は、空語と1桁の追加によっていくつの同値類が割れるかという新たな有限計算に依存する。[Hirsch](https://arxiv.org/pdf/2010.10643v1#page=8)・[Morrison ら](https://arxiv.org/pdf/1204.3222#page=15)・[Askgaard](https://arxiv.org/abs/1902.06299v2)・[Low–Chan](https://math.colgate.edu/~integers/pg2/pg2.pdf)・[Larsson ら](https://arxiv.org/abs/2605.14321v1)

## 接尾辞を0・1・2桁とした独立再計算

8桁の接頭辞を共通に保ち、空語、1桁の8通り、2桁の64通りに対する受理結果を合わせて73ビットとした。先頭ゼロ許容なので、この73通りのどれをつないでも全接頭辞で妥当な入力になる。用いる幅は順に8、9、10桁。例えば空語では接頭辞の数値そのもの、1桁では各座標を2倍して対応するビットを足した三つ組を判定する。異なる73ビット列を持つ二接頭辞は、同じ一つの接尾辞で区別できる。

| 接尾辞の長さ | 全零込みの種類数 |
|---|---:|
| 2 | 73,024 |
| 1・2 | 102,221 |
| 0・2 | 79,950 |
| 0・1・2 | **107,644** |

73ビットの少なくとも一つが立つ接頭辞は275,538個で、(0,0,255) の73ビットはすべて零。この107,644は検査した接尾辞による区別の下界である。

行・列の使用済み値を集合で追跡する。元コードのビット演算による mex は使わない。同じ行や列で先に出た値は、1024以上であっても mex 側では保持する。

```sh
python3 - <<'PY'
n = 1024
cols = [set() for _ in range(n)]
first_col = [0] * n
by_length = [{}, {}, {}]
for a in range(n):
    row = set()
    first_row = 0
    for b in range(n):
        c = max(first_row, first_col[b])
        while c in row or c in cols[b] or ((a or b) and c == (a ^ b)):
            c += 1
        row.add(c)
        cols[b].add(c)
        while first_row in row:
            first_row += 1
        while first_col[b] in cols[b]:
            first_col[b] += 1
        for length, masks in enumerate(by_length):
            base = 1 << length
            if max(a, b, c) < 256 * base:
                prefix = (a // base, b // base, c // base)
                bit = ((a % base) * base + b % base) * base + c % base
                masks[prefix] = masks.get(prefix, 0) | (1 << bit)
masks = by_length[2]
assert all((0, 0, 255) not in block for block in by_length)
published = {v for (a, b, _), v in masks.items() if a <= b < 128}
ordered = {v for (a, b, _), v in masks.items() if a < 128 and b < 128}
permuted = {v for prefix, v in masks.items() if sorted(prefix)[1] < 128}
counts = (len(masks), len(published), len(ordered) + 1,
          len(permuted), len(set(masks.values())) + 1)
assert counts == (241471, 14172, 26218, 32447, 73024)
print(*counts)
prefixes = set().union(*by_length)
assert len(prefixes) == 275538
for lengths, expected in [
    ((2,), 73024), ((1, 2), 102221), ((0, 2), 79950), ((0, 1, 2), 107644),
]:
    signatures = {tuple(by_length[j].get(prefix, 0) for j in lengths)
                  for prefix in prefixes}
    signatures.add((0,) * len(lengths))
    assert len(signatures) == expected
    print(lengths, len(signatures))
PY
```

## Lean認証の分割案

以下は未実装。まず「同じ状態に達する接頭辞は、共通の各末尾で同じ判定を与える」を一般の決定性機械について証明する。次に64末尾からなるマスクの等値と全末尾での判定一致を対応させる。得られた単射で状態下界を出す部分は、パス付き Nim の計算と独立に証明できる。

有限の認証は、最初の目標を公表数を超える14,173件の証拠に絞れる。Pythonで異なるマスクごとに接頭辞を一つ選び、各証拠について1024×1024の二変数表から64末尾を再生成する。表の証明は行ブロックごとに分け、各セルで候補値が禁止集合に属さず、候補値未満が行・列の過去値または xor に覆われることを検査する。(0,0) は0を別に確かめる。ブロック間の列使用済みビット集合は、前ブロックの検証済み出力との一致を検査する。候補値には $a+b+1$ の上限があるので、表には11ビットの格納幅があれば足りる。最後に証拠の接頭辞範囲、マスク再計算との一致、マスク値の厳密な昇順を確認する。14,173件または73,024件を認証できれば各下界を得る。73,024をこの有限窓の**正確な**種類数とするには、別に全接頭辞のマスクが証拠一覧に属することも検査する必要がある。
