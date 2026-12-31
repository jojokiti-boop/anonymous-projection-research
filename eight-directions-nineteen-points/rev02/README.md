# 8D19　平面上の実多重集合の固定8方向分離

2026年12月31日　未査読研究稿 02 / 丹沢甲太郎 (Kotaro Tanzawa)

19点までの全実多重集合を同時に分離する固定8方向が存在し、そのような方向の組は空でないザリスキー開集合を含みます。英文稿定理1は上界単独の通常証明です。丹沢「7方向・15点」Rev12 定理0.1を前提にした場合に15～19点の最少方向数が8と定まります。人による査読と主定理の形式化は未了です。

## 読む順序

- [和文概要 2頁](summary/8D19_JA.pdf) には主張、整数8方向、難所の2通りの論証をまとめました。
- [A4検証表 1頁](summary/8D19_Table.pdf) で主張・証明・検証範囲・先行差分を確認できます。
- [English paper, 14 pages](paper/8D19.pdf) and [TeX source](paper/8D19.tex). Sections 2–6 build the reduction. Sections 7 and 8 separately exclude the last four rows. Section 9 proves specialization. Sections 10–12 document the audit and frequency table.
- [Primary-source comparison](PRIOR_WORK.md) covers 15 entries, theorem numbers, dates, versions, distinctions in quantifiers and limitations of the review.
- [Pinned predecessor](https://github.com/jojokiti-boop/anonymous-projection-research/tree/39211c8049f08f36d92a806993defb9540608107/eight-directions-eighteen-points/rev01). Only its unchanged Python checker and its MIT license are redistributed here. Attribution and digest are in [baseline/ATTRIBUTION.md](baseline/ATTRIBUTION.md). The prior source manifest and its seven listed payloads were checked separately against that fixed snapshot.

## Offline reproduction

Unpack the ZIP, change into the directory containing this README and run the following command with Python 3.10 or later. The audit was run with Python 3.12.16. Only the standard library is needed. Leave assertion optimization off.

```sh
python3 -E -B verify.py
```

The runner checks all payload digests in the root SHA256SUMS, checks the pinned checker digest, executes the original checker, recomputes the CSVs in memory, parses the numerical tables in the new TeX source, runs the controls, and compares deterministic outputs with the four corresponding logs. The pinned Rev01 upstream checker is silent on success and is intentionally unchanged. The main runner refuses optimized mode; for the direct baseline command below, use exactly -E -B (omit -O). The deterministic calculation outputs are included in logs/. To inspect any one calculation, run the corresponding script directly.

```sh
python3 -E -B baseline/verify_rank_table.py
python3 -E -B code/audit.py
python3 -E -B code/check_printed.py
python3 -E -B code/controls.py
python3 -E -B code/prior_check.py
```

The optional flag `--emit` of audit.py replaces the five CSVs for development. It is unnecessary for verification. The root manifest omits itself. The external digest covers the compressed archive.

## Reading the evidence

| File | Meaning |
| --- | --- |
| [digits.csv](data/digits.csv) | Digit-block calculation of F and an independent binary split recurrence for 0 through 38. |
| [ranks.csv](data/ranks.csv) | All n from 8 to 19 and ranks from 5 to n−1. Each minimum is found by a signed integer test, including the n=8 endpoint. |
| [slices.csv](data/slices.csv) | Nonempty frequencies at sizes 2 through 18, including rejected cells. A maximizing partition certifies a numerical bound only. |
| [outcomes.csv](data/outcomes.csv) | All sixteen (R,S) pairs surviving the scalar inequalities at 19. Gaps are exact rational numbers. Blank cells are inapplicable. In the odd-rank parity row the zero high-count entry means that no heavy-rank hypothesis was used. |
| [profiles.csv](data/profiles.csv) | Counts and example rank vectors at successive necessary tests. These are neither support sizes nor counts of geometric collisions. |

The initial sorted profile generation includes every nondecreasing eight-tuple of entries in [1,R−1] with the prescribed sum. The ordered totals use orbit sizes and a separate bounded-composition convolution. Pair capacity imposes R−8 ≤ rᵢ+rⱼ ≤ R for i≠j. The designated column applies the individual lower bound. The heavy column charges the cap loss for the minimum required number of frequencies at least eight in ranks 17 and 18. The weighted column uses the positive parts. The final two profiles require the mathematically proved rank-five and rank-twelve arguments. The program checks the numerical consequences of these arguments and does not enumerate derivative ideals or matching tuples.

[check_printed.py](code/check_printed.py) uses every ordered cut mask instead of partitions to check the 153 numerical cells. [controls.py](code/controls.py) checks exact matrix ranks, the three-versus-four derivative distinction, genuine lower ideals, Gram matrices, the large integer specialization and deliberate alterations. A line beginning REJECT indicates successful rejection of a negative control. [prior_check.py](code/prior_check.py) checks two special eight-direction collisions, a seven-row example with padding and a separate published sufficient condition. These examples do not prove universal statements.

## Optional document builds

Compile the English source with pdfLaTeX twice, using the packages in the preamble and no shell escape. For Japanese outputs the supplied HTML and CSS also work as reading copies. The optional build_summary.py uses the HTML content with its own print layout, PyMuPDF, FontTools, lxml and the Noto Sans/Serif CJK Japanese faces in the system TTC files at the paths in the script. Run that script from a fresh directory to create a rebuilt subdirectory. PDF metadata and font subsets may vary by environment. Verification uses the supplied PDF byte hashes and separately checks the numerical TeX source.

Kotaro Tanzawa directed the research and set the scope and testing priorities. ChatGPT substantially assisted proof development, drafting and numerical code; Codex-supported tooling was used for exact replay, package and document checks. Upon authorized release the named author is responsible for the published claims. There is no new Lean acceptance claim. The source comparison does not establish priority. The numerical checks do not replace the proof or human peer review.

## License and attribution

See [LICENSES/README.md](LICENSES/README.md) for the file-specific grants to take effect upon authorized release, credit, code licenses and third-party font/dependency terms. Earlier versions are unaffected.

## Revision 02 attribution correction
See [ERRATUM.md](ERRATUM.md). The theorem, finite data and pinned predecessor checker are unchanged. Rev01 remains fixed at commit c4d5216d73523e69ef314c6ae894d5498010f168.
