# 正しい短いプログラムの検査でメモリが足りなくなる不具合

解決済み。測定と証明は [RESULT.md](RESULT.md) を参照。現在は Kernel の `Names.weakOf`、`Names.revealOf`、`Names.similarTellsOf` を共有し、Kernel では `Names.similarTells`、Surface では `Reread.similarAgrees` を導く。

以下は調査開始時の依頼と再現手順。

## 起きること

`Word.yuta` と次を一緒に検査すると、`yuta` が 6 GB でも足りずに止まる(main bfcae3499 で確認)。誤って受理するのではなく、正しいプログラムを検査し終えられない。

```
Library Main { use Word; fn square(x: U64): U64 { mul(x, x) } }
```

`mul(x, y)` は 0.1 秒で終わる。

## 原因

`Yuta.Metatheory.Names.similar`(`Yuta/Kernel/Similar.lean`)は、`square $0` と `mul $0 $0` を比べるとき、`square` を展開する前に部分どうし(`square` と `mul $0`)を比べる。頭の名前が違うのに中を展開し続け、歩数 1000 を使い切って「分からない」と答える。その後、全部を展開して比べるので、メモリが足りなくなる。

## 直し

止まっている名前が同じときだけ、部分を比べる。違えば、新しい方の定義を1回展開する。

```lean
if ← (if blocks a == blocks b then parts (similar δ n) a b else pure false) then return true
```

`true` と答える場合が減るだけなので、健全さは変わらないはずである。`fix/similar-heads`(`similar-heads.bundle`、main bfcae3499 の上の1コミット)に入れた。

## してほしいこと

1. 反例を探す: この変更で、以前は受理して今は断るか終わらないプログラム。名前が違っても部分が等しい2つの項(`f x` と `g x` で、`f` と `g` の定義が同じ)は、展開して同じ所に着くと見ているが、未検証。
2. `similarTells` の中の `sorry` を外す。
3. `Yuta/Surface/Agreement.lean` にも同じ名前の `similarTells` があり、同じ1行の直しが要るはずである(まだ `lake build Yuta` は走らせていない)。
4. `lake build Yuta Tests` を通し、`cases` の6つが検査できることを確かめる。

直した版で通ったもの: `cases` の6つ(どれも0.1秒)、one.py、one_limits.py、codegen.py、SourceGaps、OneReread(見逃し0件)、source-meaning 4000。`exp/UK-H48` で書き直した `Reread.equal` も同じ `similar` を使うので、同じ直しで足りる見込み(こちらではまだ試していない)。
