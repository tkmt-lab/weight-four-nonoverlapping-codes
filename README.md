# The maximum size of binary non-overlapping codes of even length and weight four

**v1.0.0** · Published 2026-12-28 · [Paper](paper.pdf) · [日本語](#日本語)

How many binary words of length n with exactly four 1s can you choose if no
beginning of a chosen word may equal the end of a chosen word? For every even
length n >= 6 this article gives the exact number and a code that reaches it.
At length 14 the count of rotation orbits allows 70 words. The answer is 69.

```sh
python3 -B check_packet.py
```

With Poppler's `pdftotext` installed, expect `PASS all stages`. Without it
the checker skips PDF text extraction. The PDF itself is required. Checks ran
with Python 3.13 and 3.12. The CI workflow uses Python 3.12.

## Result

For every even n >= 6, the maximum number of words in a binary non-overlapping
code of length n and weight 4 is M = P - binom(k,2) + floor(k^2/4), where k =
floor(n/4) and P = (binom(n,4) - binom(n/2,2))/n. The bound holds for every
such code, including the empty one, and at each length n some code attains it.

Here P counts the rotation orbits of the words that are not repetitions of a
shorter word. The condition applies to all ordered pairs of codewords, a word
with itself included, and to all proper lengths from 1 to n-1.

| n | Maximum number of words |
|---:|---:|
| 6 | 2 |
| 8 | 8 |
| 10 | 20 |
| 12 | 39 |
| 14 | 69 |
| 16 | 110 |
| 18 | 166 |
| 20 | 236 |
| 22 | 326 |

At length 6 the codes {001111, 010111} and {111100, 111010} are the two of
maximum size.

## What supports it

The Lean proofs cover lengths n = 4k+2 with k >= 1 only. On 22 December 2026
the official Lean 4.19.0 distribution type-checked all 57 sources. For lengths
n = 4k with k >= 2 the evidence is the written proof, with finite upper bounds
at lengths 8 and 12.

| Lengths | Upper bound for every code | Attaining code |
|---|---|---|
| 4k+2, k >= 1 | Written proof, two arguments. Lean, two routes. | Written proof and Lean |
| 4k, k >= 2 | Written proof | Written proof |

Odd lengths, other weights, a classification of the maximum codes and a Lean
proof of the maximum for lengths 4k are outside the claims.

[Changes](changes.md) · [Article source](paper.tex) · [Claims](claims.json) · [Tables](TABLES.md) · [Verification record](VERIFICATION-RECORD.md) · [Lean](formal/README.md)

## Reproducing the checks

Work in a clean copy of this directory without extra files, apart from Git
metadata. Run both modes:

```sh
python3 -B check_packet.py
python3 -OB check_packet.py
```

The checker validates the file list and digests, reruns the finite computations
in `replay/`, and compares the results with `claims.json`, `TABLES.md`, this
page and the marked passages of `paper.tex`. It needs only the Python standard
library and no network. To see the tables alone, run
`python3 -B replay/run.py`.

To build the article with pdfTeX, run in an empty directory containing a copy of
`paper.tex`:

```sh
mkdir build
export SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1 TZ=UTC
pdflatex -output-directory=build -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -output-directory=build -interaction=nonstopmode -halt-on-error paper.tex
```

Checking the Lean sources needs Lean 4.19.0. See [formal/README.md](formal/README.md).

## Previous work

The maximum of 8 at length 8 was already known. In the sources consulted
through 22 December 2026, we found no theorem giving the maximum for binary
non-overlapping codes of weight 4 for all even lengths n >= 6. The full texts
of Wang, Fang and Feng, of Qin and Luo, and of Qin, Luo and Chen were not read.
No priority is claimed.

Stanovnik, Moškon and Mraz report the maximum at length 8 in Table 1 of their
paper on almost balanced codes. Bilotta, Pergola and Pinzani give an eight-word
code in Figure 3.11.

Lidija Stanovnik, Miha Moškon and Miha Mraz
gave the partition construction, its covering property and the decomposition by
weight. The rotation argument behind the bound P is in their second paper and in
Stanovnik's later one. Simon R. Blackburn and Yeow Meng Chee gave the generating-function
identities over all weights that the second proof refines by weight. I am
grateful to them.

## Use of AI

OpenAI Codex helped derive the bounds and constructions, drafted proofs and
Lean source files, ran computations and independent internal checks, and edited
the manuscript. Anthropic's Claude Fable identified the common rotation
argument for the two length classes and checked finite examples. Claude also
prepared the English manuscript and the Python replay and surveyed the
literature. Claude Opus 5.6 independently checked the English draft within the
team. The records do not give model versions for every task. Tatsuhiko Takimoto
is responsible for the claims and the choice of sources.
The checks described here are internal, and the article has not been refereed.

## License

Code and Lean sources use [Apache-2.0](LICENSE). The article, documentation
and data use [CC BY 4.0](CC-BY-4.0.txt). See [LICENSE-NOTICE.txt](LICENSE-NOTICE.txt)
and [CITATION.cff](CITATION.cff).

## 日本語

### 偶数長・重み 4 の二進非重複符号の最大語数

v1.0.0。公開日 2026-12-28。

ちょうど四つの 1 を含む長さ n の二進語を集めます。同じ語どうしを含むどの順序対でも、
1 から n-1 までのどの長さでも、一方の先頭部分がもう一方の末尾部分に一致しない
とき、この集まりを非重複符号と呼びます。偶数の n >= 6 すべてについて、語数の最大値は

P - binom(k,2) + floor(k^2/4)、ただし k = floor(n/4)、P = (binom(n,4) - binom(n/2,2))/n

です。空の符号を含むどの符号もこの値を超えず、同じ長さでこの値に達する符号があります。
長さ 14 では、回転軌道の個数 70 に対して最大値は 69 です。9 つの長さの値は上の表にあります。

長さ 4k+2（k >= 1）には紙の証明が二つあり、どちらも Lean 4.19.0 で形式化されています。
2026 年 12 月 22 日に公式 Lean 4.19.0 で全 57 ファイルの型検査を通りました。
長さ 4k（k >= 2）は紙の証明です。有限の上界を検査したのは長さ 8 と 12 で、4k の最大値の Lean の証明は
ありません。奇数長、ほかの重み、最大符号の分類は扱いません。

一式の直下で `python3 -B check_packet.py` と `python3 -OB check_packet.py` を実行します。
同梱の PDF は必須です。pdftotext があれば末尾に PASS all stages と出ます。
無ければ PDF の文字照合だけを省きます。

長さ 8 の最大値 8 は Stanovnik・Moškon・Mraz の表 1 に、8 語の例は Bilotta・Pergola・Pinzani の図 3.11 にあります。
2026 年 12 月 22 日までに読んだ範囲では、全偶数長 n >= 6 の最大値を与える定理は見つかりませんでした。
Wang・Fang・Feng、Qin・Luo、Qin・Luo・Chen の三著作は本文を読めていません。
優先権は主張しません。

分割の構成と重み別の分解を与えた Stanovnik・Moškon・Mraz の各氏、母関数の式を与えた
Blackburn・Chee の両氏の研究に感謝します。OpenAI Codex は上界と構成の導出、証明の下書き、Lean 原稿の作成、
計算、所内の独立検算、執筆と編集に携わりました。Anthropic の Claude Fable は二つの長さの型に
共通する回転の論法を見いだし、有限例を確認しました。Claude は英語版の執筆、再計算用 Python の作成、
文献調査にも携わり、Claude Opus 5.6 が英語稿を所内で独立に点検しました。作業によってはモデルの版の記録がありません。
主張と出典の選択には著者 Tatsuhiko Takimoto が責任を負います。外部査読は受けていません。
