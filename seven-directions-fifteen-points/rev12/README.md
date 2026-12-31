# Seven prescribed directions fail on ordinary sets of fifteen points — Revision 12, unrefereed

This revision derives from the preserved Rev11 and public Rev10 theorem, [DOI 10.5281/zenodo.25818394](https://doi.org/10.5281/zenodo.25818394). It does not change the mathematical theorem or proofs in those fixed records. It clarifies proof steps, corrects the literature position, and includes a separate integrated ordinary-set Lean formalization. The two sets may intersect; eight-direction sufficiency is not asserted.

## Evidence and scope
- Paper: Sets.tex / Sets.pdf. Earlier versions and their identifiers remain unchanged.
- The legacy check `common` in New.lean is only a checker of one common triple for different numerical masks within each listed mask class. Equality of masks is explicitly bypassed; it does not verify table distinctness, Fano axioms or exhaustion. Other legacy lemmas concern supplied matching sums, observation recovery and conversion conditional on no duplicates.
- The separate `formalization/` tree contains the integrated 15 proof modules plus statement audit, provenance, exact-pinned replay and negative tests. It proves `Fano.all_rows_finset` and `Fano.padded_finset` for arbitrary seven real rows and size 15 or 15+r, with Finset cardinalities, distinct endpoints and equality of Multiset.map on Finset.val. The rational/integer reduction, seventh-moment polynomial identity, newness, and sufficiency of eight directions are not certified by these added modules.
- The new integrated replay used Lean 4.24.0 + pinned Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7 and built project modules against a populated cache, not a cold Mathlib build and not another kernel. no independently verified cold build is claimed.
- The cited minimum over direction lists (Sato ten) is distinct from the maximum least collision size over direction lists (our upper bound fifteen); the equality for the latter depends on Lester–Sørensen's reported generic computational separation through fourteen, not rerun here.

## Reproduction
Run `sha256sum -c SHA256SUMS`, `python3 -B test.py` without optimization, and compile Sets.tex twice with `pdflatex -halt-on-error Sets.tex`.
For the legacy checks use the existing compatible pinned dependency cache with Lean 4.24.0 on PATH and PACKAGES set to its .lake/packages, then `sh build.sh` in a disposable copy (it writes negative.log). This is not the full theorem.
For the new integrated checks use `cd formalization; MATHLIB_ROOT=/path/to/exact/pinned/mathlib bash replay.sh`. The script verifies its own manifest, exact Mathlib commit and dependency commits, compiles all 15 proof modules and audits the two final types, then expects rejection of the three negative controls. A full source build of Mathlib itself is not claimed.

## Licenses
On publication, original paper material in Sets.tex and Sets.pdf is covered by CC BY 4.0 (LICENSE-PAPER.txt). Original code, associated scripts and documentation are covered by MIT (LICENSE-CODE.txt), to the extent of rights held by the author. Earlier editions retain their own terms. The two license texts are retained from Rev11 without change. The original Rev07 code license is identical. Dependencies remain external under their own terms. The PDF embeds subsets of Latin Modern (GUST Font License, LPPL 1.3c or later: https://ctan.org/pkg/lm) and AMSFonts MSBM10 (SIL Open Font License: https://ctan.org/pkg/amsfonts); their own terms apply. No standalone fonts, dependency source or binary toolchain is bundled.
