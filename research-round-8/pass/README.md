# 問題04　第8巡　全532群を同時に置き換えて139,820状態

公開短報の付録A定理2はパス付き三山Nimの完全な勝敗判定機械に14,172以上の状態を要求する。三山は固定順に2進上位桁から同期して読み、任意の先頭零列を許す。非終局で両者共有のパスを1回使え、判定の開始時にはパスは未使用。第6巡の形式下界137,870は全零の旧群1個を細分した結果である。今回、全532群を同時に用いてこの値を1,950増やした。[公開短報の定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)・[第6巡の証明](../../research-round-6/pass/README.md)

旧137,116代表から到達する状態の集合をA、新しい3,236代表から到達する状態の集合をBとする。新代表の短い署名を計算し、必要な群では3列の署名も計算して、対応する旧鍵番号を照合する。ある旧代表と新代表が同じ状態なら全ての共通接尾辞に同じ応答を返すので、旧鍵番号は等しい。したがって A∩B は選択した532個の旧鍵の代表状態集合に含まれる。また新代表同士が同じ状態なら旧鍵と4列の署名が両方等しいが、これらの組を狭義昇順で検証したので二代表は一致する。ゆえに **|A∪B| ≥ 137,116＋3,236−532＝139,820**。各群について細分数を単純に足すと交差を二重に数えるため、共通部分の上界を別に証明した。[一般補題](MultiBound.lean)・[検査の定義](MultiProfiles.lean)・[具体的な最終定理](State139820.lean)

Lean 4.35.0・Mathlib v4.35.0で135個の小証書と最終定理 `PassNim.Large.bound139820` をカーネル検証した。依存公理は `propext, Classical.choice, Quot.sound`。前巡の139,820の数値を、任意の正しい有限判定機械に対する下界につないだ。[ビルド記録](kernel.log)・[独立な勝敗表による全代表の照合](../../research-round-7/pass/check-groups.log)

次は、勝敗表の計算には最初の二山のみが添字に現れることを利用し、第3座標を拡大する。再現には第4巡のビルド済み証書を使う。Mathlib v4.35.0 の `lake env` から実行する。`WORKSHOP` はこのリポジトリの絶対パスである。各検査のソースは専用の作業ディレクトリに生成される。[依存証書の再現](../../research-round-4/pass/README.md)

```sh
lake env python3 -B "$WORKSHOP/research-round-4/pass/verify_large.py" /tmp/pass-proof-137116 --jobs 3
lake env python3 -B "$WORKSHOP/research-round-8/pass/verify_groups.py" /tmp/pass-proof-137116 /tmp/pass-proof-139820 --jobs 3
```
