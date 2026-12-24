# 問題04　パス付き三山 Nim の状態下界

三山の二進表示を上位桁から固定順で同期して読み、パス未使用から始めたときに必敗かどうかを正しく判定する有限オートマトンは、少なくとも **149,423状態** を持つ。余分な先頭零を許す従来と同じ入力規約である。第10巡の証書を実際のゲームの合法手につないだ最終定理が Lean カーネルを通った。この段階が第10巡から持ち越された149,423状態の形式化を完結する。[最終定理](State149423.lean)・[最終検証ログ](149423-kernel.log)・[1,833,381状態の証拠](../../research-round-10-nov29/pass/handoff.md)

4,096×4,096の全16,777,216対についてもパス有無の勝敗表をゲームの合法手から検証した。1,024個の4行証明を結び、1,833,381状態の証書と追加383,066状態の証書を同じ表につないだ。ゲームの規則だけを前提とする最終下界は **2,216,447状態** で、依存公理は標準の三つである。[表の全検査](short10/game-kernel.log)・[代表を結合した最終定理](widearms/State2216447.lean)・[4段階の公理照合](short10/state-kernel.log)

その後の計算で幅32,768まで広げ、長さ7までの共通接尾辞と固定山76までの周期を組み合わせ、**144,252,265状態** の下界を得た。また小さい山を固定した77行の厳密な周期から、一様な有限機械に必要な条件を示した。[数値証書の再生](expanded/README.md)・[固定山の理論](fixed-rows/README.md)

## 証明の構成

1. 旧証書から区別できる137,116個の代表状態を回収する。旧群内でさらに代表を取り直すための数え上げ補題も同じ環境で再コンパイルした。[基礎定理の検証ログ](baseline-audit.log)。当時の ZIP と[公開版](../../research-round-4/pass/README.md)では解説リンクと目録の更新によりハッシュが異なる。
2. 添字が0以上2,048未満の全4,194,304組について、パスの有無それぞれのゲームの再帰と一致することを検査した。Python が候補表と証明のソースを生成し、Lean が4行ずつ512個の定理を検査する。結合した `wideComplete` を用いると、有限表の応答にゲーム上の意味を与えられる。[表の生成・検査](verify_wide_table.py)・[応答を合法手に結ぶ補題](CubeSemantics.lean)
3. 各座標128未満の接頭辞から、共通の4桁の接尾辞4,096通りに対する応答を検査した。旧1,963群に属する全14,270件を区別できるので、これらの群を取り換えると下界は137,116 − 1,963 ＋ 14,270 になる。595個の分割証明の連続性・全域の被覆も確認した。[区別と数え上げ](CubeBound.lean)・[証書595個のログ](cube-witness-kernel.log)

最終定理の依存公理は `propext`, `Classical.choice`, `Quot.sound`。必要な大きな Lean ソースとバイナリは下の手順で再生成できる。

## 再現

Lean 4.37.0-rc1、Mathlib のリビジョン `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` で検査した。リポジトリのルートで次の変数を用意し、ビルド済み Mathlib を指す `MATHLIB` を設定する。生成物はチェックアウト外の専用作業ディレクトリに置く。

```sh
export WORKSHOP="$PWD"
export BUILD="$(mktemp -d)"
cd "$MATHLIB"
lake env bash
export P="$WORKSHOP/research-round-16/pass"
python3 -B "$P/replay_baseline.py" "$BUILD/base" --jobs 3
export LEAN_PATH="$BUILD/base:$LEAN_PATH"
python3 -B "$P/verify_wide_table.py" "$BUILD/wide" --jobs 5
python3 -B "$P/verify_cube.py" "$BUILD/shards" --base "$BUILD/base" --wide "$BUILD/wide" --jobs 3
python3 -B "$P/finish_cube.py" "$BUILD/final" "$BUILD/base" "$BUILD/wide" "$BUILD/shards"
```

全表を作る前に試す場合、`verify_wide_table.py` に別のディレクトリと `--side 32` を指定できる。全表では `--stage generate`, `--stage data`, `--stage checks --rows START STOP`, `--stage aggregate` の順に分けてよい。行境界は4の倍数である。証書側の `--rows START STOP` は指定範囲と交わる分割を検査する。同じ作業ディレクトリで再開できる。[証書の検査器](verify_cube.py)・[結合スクリプト](finish_cube.py)
