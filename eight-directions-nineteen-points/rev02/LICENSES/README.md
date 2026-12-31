# File-specific license and attribution notice

Author: Kotaro Tanzawa, independent researcher, Japan. Copyright (c) 2026 Kotaro Tanzawa, to the extent of his rights. He initiated and directed the research and set the scope and verification priorities. ChatGPT substantially assisted proof development, drafting and numerical code; Codex-supported tooling was used in exact replay and document/package checks. The work is unrefereed. Upon authorized release the named author is responsible for the published claims.

The following grants take effect only upon authorized public release by Kotaro Tanzawa of this fixed revision (Revision 02), not upon preparation of this package. They do not change licenses or notices for other versions or other rights holders.

## CC BY 4.0 — author's research, explanations and finite calculation records

Applies to the author's content in precisely:
- paper/8D19.pdf, paper/8D19.tex
- summary/8D19_JA.pdf, summary/8D19_JA.html, summary/8D19_Table.pdf, summary/8D19_Table.html, summary/layout.css
- README.md, PRIOR_WORK.md, ERRATUM.md, baseline/ATTRIBUTION.md, LICENSES/README.md
- data/digits.csv, data/outcomes.csv, data/profiles.csv, data/ranks.csv, data/slices.csv
- logs/audit.txt, logs/controls.txt, logs/printed.txt, logs/prior.txt

Creative Commons Attribution 4.0 International (CC BY 4.0), legal text in CC-BY-4.0.txt, canonical link https://creativecommons.org/licenses/by/4.0/. Attribute Kotaro Tanzawa, the work title “Eight fixed planar projections separate real multisets through nineteen”, this fixed revision (Revision 02) and permanent source/DOI when available; indicate modifications. No claim over factual or mathematical information that is not protected by copyright. Third-party material, including font software, is excluded and retains its own terms.

## MIT — author's code

MIT.txt applies only to the author's own code in these six files:
- verify.py
- code/audit.py
- code/build_summary.py
- code/check_printed.py
- code/controls.py
- code/prior_check.py

The older checker baseline/verify_rank_table.py is an unmodified copy from the fixed predecessor Rev01 at GitHub commit 39211c8049f08f36d92a806993defb9540608107; its original MIT notice is included in baseline/LICENSE-MIT.txt and the fixed source is cited in baseline/ATTRIBUTION.md. No new terms are asserted over the original predecessor version.

## Third-party materials and dependencies

- SHA256SUMS is integrity metadata; no blanket copyright or license claim is made over hashes.
- English PDF embeds subsets of Type 1 Latin Modern fonts, Copyright B. Jackowski and J. M. Nowacki on behalf of TeX Users Groups, under GUST Font License 1.0 (LPPL 1.3c or later), see GUST-FONT-LICENSE.txt and LPPL-1.3c.tex. Latin Modern is based on Donald E. Knuth's Computer Modern (https://ctan.org/pkg/lm).
- The English PDF also embeds subsets of AMSFonts MSBM10 and MSAM10, copyright 1997, 2009 American Mathematical Society, and EUFM10 copyright 1997, 2009, 2011 American Mathematical Society, with corresponding Reserved Font Names, SIL Open Font License 1.1 (OFL-1.1-AMS.txt), see https://ctan.org/pkg/amsfonts.
- Japanese PDFs have embedded Noto Sans CJK JP Bold and Regular version 2.004 (2014–2021 Adobe), Noto Serif CJK JP Bold 2.003 (2017–2024 Adobe), and a Noto Serif Regular 2.004 fallback in the two-page overview (2015 Google LLC). See OFL-1.1-NOTO.txt, https://github.com/notofonts/noto-cjk and https://github.com/notofonts/latin-greek-cyrillic. The font terms are SIL OFL 1.1; the document license does not license font software.
- Python standard library (Python Software Foundation License) is required for finite verification and not included. Optional PDF build dependencies: normal pdfLaTeX distribution with geometry, amsmath, amssymb, amsthm, booktabs, fancyhdr, xcolor, lmodern, microtype and hyperref; PyMuPDF 1.26.6 (AGPLv3 or Artifex commercial license), FontTools 4.61.1 (MIT), lxml 6.1.1 (BSD-3-Clause); installed Noto font files. They are external dependencies and retain their original terms. No TeX packages, external library source or binaries, standalone fonts, or external manuscripts are distributed in this package.
- License texts reproduced here retain their original terms; no additional grant over those texts is asserted.

The package is unrefereed. Neither numerical checks, a published record, nor this license establishes a proof of academic novelty or guarantees the mathematical claims.
