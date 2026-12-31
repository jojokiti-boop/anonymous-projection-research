# 8D20　平面の実多重集合を20点まで分離する固定8方向

2026年12月31日　研究稿 Rev02

英文稿定理1で m₂(20) ≤ 8 の通常証明を提示する。入力に共通な非空のザリスキー開集合と、整数8方向の具体例を含む。丹沢「7方向・15点」Rev12 定理0.1を別途採用する場合に、15 ≤ n ≤ 20 で m₂(n) = 8 が従う。特殊な8方向の失敗と両立する。人間による査読、主定理の形式化、新規性の最終確認は未了。

## 読む順序

- [和文概要 2頁](summary/8D20_JA.pdf) と [主張対応表 1頁](summary/8D20_Table.pdf)
- [English paper, 21 pages](paper/8D20.pdf) and [TeX source](paper/8D20.tex). Sections 2–6 prove the reduction from arbitrary multisets. Sections 7–9 close the 26 pairs. Section 10, especially equation (14) on page 13, gives the cycle argument. Section 11 gives the binary argument for (19,55). Section 12 proves simultaneous specialization. Sections 13–15 record the separate audit, attribution and arithmetic.
- [先行研究・位置付け](PRIOR_WORK.md) と [ライセンス・AI寄与](LICENSES/README.md)。

## オフライン再現

展開してこのファイルと同じディレクトリに移り、Python 3.10以上で実行する。検証は標準ライブラリだけで完結する。実行環境は Python 3.12.16。最適化オプションは使わない。

```sh
python3 -E -B verify.py
```

The runner verifies the internal SHA-256 manifest, runs six programs, regenerates the twelve CSV tables in memory or checks them against separate calculations, and compares deterministic output with the six matching logs. A line beginning REJECT records successful detection of a negative control. The manifest omits itself. The predecessor is cited by fixed public URL in PRIOR_WORK.md; the present verifier does not depend on its archive.

## What the finite checks certify

| Program | Method and scope |
| --- | --- |
| [tables.py](code/tables.py) | Nine exact tables from digit blocks, unbounded knapsack, fixed-largest recursion, multinomial orbit counts, inclusion–exclusion and maximization with witnesses. |
| [crosscheck.py](code/crosscheck.py) | A separate implementation. Bit counts, ordered cut masks, integer square roots, coverage by generating functions, all pairs, attainable (raw,capped) sets, verification of 327 optima with witnesses, all six printed tables and five deliberate corruptions. |
| [controls.py](code/controls.py) | Singular endpoint, sign, shared budget, permutation cycle ranks, disjoint strips, sharpness for two indicator constraints alone, graphs, exact small matrix examples and both integer lists. |
| [ideals.py](code/ideals.py) | Positive controls on true lower ideals including powers. Binary initial segments through nineteen, all lower ideals in three variables through eight, and two spurious numerical witnesses. |
| [partitions.py](code/partitions.py) | Three additional tables. All derangement cycle types, all relaxed strips, all labelled graphs on five vertices, using separate enumeration checks. |
| [prior_check.py](code/prior_check.py) | Exact special lists, Fano-plane sample at seven rows, padding and a rational interval calculation for the published sufficient condition in Lester–Sørensen v4. Its log is prior.txt. |

The scripts do not enumerate real inputs or all matching tuples. The logical bridge from those objects to the finite inequalities is the ordinary proof. The optional flag --emit on tables.py or partitions.py writes their own CSV outputs and is unnecessary for verification.

## Data dictionary

| File | Contents |
| --- | --- |
| [digits.csv](data/digits.csv) | F(u) and 5u − 2F(u), for 0 through 40. |
| [ranks.csv](data/ranks.csv) | The scalar lower bounds for 18, 19 and 20, and the differential upper bound. A dash means R ≥ N. |
| [frequency.csv](data/frequency.csv) | All 171 positive frequency tests through size 19, including failed cells. F_zero is F(R−e). D is the partition optimum. g is the deficit. |
| [pairs.csv](data/pairs.csv) | The 26 scalar candidates, T, W, F, loss allowance, possible positive frequencies, designated minimum-rank frequencies, and proof route. An empty designated field excludes the pair. |
| [proof.csv](data/proof.csv) | All 18 remaining branches for 11 pairs. The positive excess H−W is the contradiction. |
| [profiles.csv](data/profiles.csv) | All 90,210 nondecreasing rank vectors before the pair filter. Orbit sizes count labelled vectors. The pair, designated and Gram bits are individual tests. The last three bits include all earlier tests. |
| [counts.csv](data/counts.csv) | Sequential counts by (R,S). Ordered counts precede every filter. |
| [gram_survivors.csv](data/gram_survivors.csv) | All 109 rows surviving the first three filters. Maxima and one witness apiece for the relaxed cap, raw-sum and common-B tests, described in §13. The raw column gives the maximum **capped** total after imposing a raw-sum constraint. |
| [thirteen.csv](data/thirteen.csv) | Thirteen rows passing the coarse cap. Witnesses are numerical certificates for the relaxation only. The orders of the rows in §13 and the CSV may differ. |
| [cycles.csv](data/cycles.csv) | All 137 partitions of 20 without singletons. The first bound evaluates (14) at β = 1/5, the second uses only the number of cycles. These upper bounds need not be attained. |
| [strips.csv](data/strips.csv) | All 49 pairs of marginal histograms on the two outside strips. Each triple gives counts for 0, 1, 2 occupied entries. Joint realizability is unnecessary. |
| [graphs.csv](data/graphs.csv) | All 1,024 labelled graphs. Bits represent edges in lexicographic order from the low bit. Frequencies include all available triangles. The candidate flag tests the relaxed size and count requirements of §11 before applying the frequency contradiction. |

## Optional builds

Run pdfLaTeX twice with -no-shell-escape on paper/8D20.tex, using the packages in its preamble. The Japanese HTML files include the full text. The supplied PDFs use a separate print layout in code/build_summary.py with PyMuPDF, lxml, FontTools and Noto Sans/Serif CJK Japanese and Noto Sans Latin system fonts at the paths in the script. Running that script from a fresh working directory creates a rebuilt directory. Rendering dependencies and PDF metadata may affect byte output. The numerical verifier needs no typesetting or network access.

This unrefereed AI-assisted research draft reports no new Lean acceptance, independent novelty certification, or peer review. License grants take effect only upon authorized public release; see LICENSES/README.md.

## Revision 02
Bibliographic comparison expanded, earlier predecessor revisions updated, cardinality clarified, and Japanese PDFs rebuilt for text extraction after a critical AI-assisted review. Main theorem and finite tables unchanged; the separate 30-point product observation is conditional on F8, not a new priority claim.
