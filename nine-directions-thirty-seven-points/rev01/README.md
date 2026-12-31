# Nine fixed directions for planar multisets

**Kotaro Tanzawa** · Independent Researcher, Japan  
D37 Rev01 · 1 January 2027 · Unrefereed preprint

Read **D37_Rev01_Release_EN.pdf**. Pages 1–30 give Sections 1–11. The six earlier arguments follow with their own local pagination.

| Part | PDF pages | Role | Source |
|---|---:|---|---|
| I | 1–30 | Separation through 37, integer rows and universal obstructions | paper/D37.tex |
| II | 31–46 | P1–P11, through 32 | inherited/core06/plane/plane.tex |
| III | 47–54 | E1–E6, through 33 and six-copy patterns | inherited/core06/plane/edge/edge.tex |
| IV | 55–68 | Skew form, layers and prescribed directions | inherited/core06/plane/stress/stress.tex |
| V | 69–82 | Varying the lift and endpoint tests | inherited/core06/plane/stress/next.tex |
| VI | 83–98 | Mass 36 and the reduction of its rank lists | inherited/core07/plane/frontier/plane07.tex and density.tex |
| VII | 99–112 | Mass 36, final exclusions | inherited/core07/print/Supplement.tex |

## Results and evidence

* One nine-row list works for **all** inputs with multiplicities and all sizes 1 through 37. Section 9 proves an open-set statement and, separately, an explicit list in integer power notation. The largest exponent is 5,062,108,861.
* **For each** eight-row list there is a collision at 30. Together these give an exact minimum of nine for 30–37. The separate success of eight rows at 29 is unnecessary. The obstruction at 30 already appeared in [8D29 Rev04](https://github.com/jojokiti-boop/anonymous-projection-research/tree/2d229ea0f20e860056a01fd7dd2802933f5500ce/eight-directions-twenty-nine-points/rev04), Section 19.
* **For each** nine-row list there is a collision at 59. The pair may depend on the list. Sizes 38 through 58 are unresolved here.
* The finite part tracks 533 rows through 536 branches to 91 indices and 52 tags. Page 15 shows their assignments. Pages 16–25 give the ordinary arguments. At page 24 the eight-plane case exceeds capacity. Only the seven-plane case requires the equality argument. The universal statements use ordinary proofs and finite checks. The Lean results discussed in Section 11 concern the separate eight-row work.

## Check the distribution

Use a clean extraction. Keep any outputs outside the tree, including redirected console output. Run with assertions enabled and bytecode writing disabled.

~~~sh
python3 -B verify.py
python3 -B controls/replay.py
python3 -B controls/replay.py --full
~~~

The second command performs the standard tests. The third includes the longer finite computations and the appendix drivers. See **REPRODUCE.md** for software, scope and negative controls. FILES.csv lists payload sizes and SHA-256 values. SHA256SUMS also covers FILES.csv. The enclosing archive must be checked against a separately held digest.

## Rebuild the paper

Use Bash, Python with PyMuPDF, Pandoc, pdfLaTeX, Latin Modern, AMS fonts, the LaTeX packages named in the sources and Poppler's pdfinfo. Tested with PyMuPDF 1.26.6, Pandoc 3.1.11.1 and pdfTeX 1.40.26 from TeX Live 2025/dev on Debian. Use a fresh sibling directory.

~~~sh
bash typeset/build.sh ../d37-build
python3 -B typeset/check_print.py ../d37-build/D37_Rev01_Release_EN.pdf
~~~

The reference build used **LOCAL_TEX_FORMAT=1** before the Bash command to initialize the Debian TeX format and font maps locally. On an installation with working formats and maps the default uses those. The script generates Part I from the eleven Markdown files, head.tex and the route table, checks its TeX byte for byte against paper/D37.tex, builds the six appendices and binds the result. Other Pandoc or TeX versions may change the TeX or pagination. For direct TeX use, copy paper/D37.tex to a separate build directory and run pdfLaTeX twice there. That compiles Part I only. Check the distributed PDF directly using **python3 -B typeset/check_print.py**.

## Attribution and use

Section 11 records prior work, responsibilities and AI use. The author licenses his text and data under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and his software under [MIT](LICENSE-CODE.txt). See [RIGHTS.md](RIGHTS.md) for scope, [RIGHTS.csv](RIGHTS.csv) for individual files, [INHERITED.csv](INHERITED.csv) for the 31 earlier project files and [THIRD-PARTY/NOTICES.md](THIRD-PARTY/NOTICES.md) for fonts. Use [CITATION.cff](CITATION.cff) for citation metadata.
