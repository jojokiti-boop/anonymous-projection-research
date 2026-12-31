# Eight fixed planar projections separate real multisets of at most eighteen points

Unrefereed preprint by Kotaro Tanzawa (Independent researcher, Japan). The eight rows are fixed independently of the unknown input; the theorem asserts existence and simultaneous generic separation, including multiplicities, not separation by every eight-direction list.

The unconditional upper-bound proof is independent of the previously documented seven-direction lower-bound construction. The exact threshold stated in the conditional corollary requires that separate result. The manuscript claims neither first discovery nor first publication. Prior works and relevant distinctions are cited in the text.

Verification: the ordinary proof is not formally verified in Lean. The exact arithmetic checker tests the finite tables only (Python 3.10+, standard library, no network). Run:
    python3 -B verify_rank_table.py
    sha256sum -c SHA256SUMS

Build: a normal pdfLaTeX installation including geometry, amsmath, amssymb, amsthm, booktabs, hyperref, microtype, and lmodern; compile EightDirections18.tex twice with -no-shell-escape. No datasets, external source code, font files, executable binaries, private logs or other manuscripts are included. The exact PDF is not required to reproduce the same byte hash when TeX metadata differs.

Licensing: manuscript, TeX source and README.md: CC BY 4.0. Arithmetic checker: MIT. See LICENSES.md, LICENSE-CC-BY-4.0.txt and LICENSE-MIT.txt. Embedded fonts retain their own licenses.
