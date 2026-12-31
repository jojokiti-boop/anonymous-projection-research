# File-specific license and attribution notice

Author: Kotaro Tanzawa, independent researcher, Japan. Copyright (c) 2026 Kotaro Tanzawa, to the extent of his rights. The research was initiated and directed by the author; substantial AI assistance from ChatGPT and Codex is disclosed in the paper. The manuscript is unrefereed.

The following grants take effect only upon authorized public release by Kotaro Tanzawa of this fixed revision. They do not retrospectively change licenses or notices for earlier versions, other repository paths, or other rights holders.

## CC BY 4.0 — author's research and explanatory text

Applies to the author's content in exactly these files:
- Logarithmic.pdf
- paper/Logarithmic.tex
- SCOPE_SUMMARY.pdf
- SCOPE_SUMMARY.tex
- VERIFICATION_SCOPE.md

Creative Commons Attribution 4.0 International (CC BY 4.0), legal text in CC-BY-4.0.txt, canonical link https://creativecommons.org/licenses/by/4.0/. Attribute Kotaro Tanzawa, the work title “How many sorted projections suffice? An all-degree proof of the logarithmic bound”, this fixed revision and its permanent source/DOI when available; indicate modifications. Third-party material, including embedded fonts, is excluded from this grant and retains its own terms.

## MIT — author's code

MIT.txt applies only to the author's own code in:
- check_fullspark_counterexample.py
- lean/Binomial.lean
- lean/Clouds.lean
- lean/Core.lean
- lean/FilterRanks.lean
- lean/Gain.lean
- lean/Grid.lean
- lean/LogarithmicBound.lean
- lean/Loss.lean
- lean/Partial.lean
- lean/Pivot.lean
- lean/Ranks.lean
- lean/Strict.lean
- lean/Weighted.lean
- lean/UniversalWeightedErasure.lean
- lean/WrapperReadback.lean
- lean/replay_wrapper.sh
- lean/verify_pins.py

The previously public source modules are unchanged in this revision; copies in earlier folders retain their own prior notices. No third-party library is relicensed or included as source/binary.

## Dependency metadata and third-party fonts

- lean/lean-toolchain and SHA256SUMS are version and integrity metadata. No blanket copyright or MIT claim is made over toolchain/dependency metadata.
- lean/mathlib-lake-manifest.json preserves the pinned Mathlib dependency-lock data (JSON identical to upstream; this replay copy has one extra trailing newline) at commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Mathlib's Apache-2.0 license at that commit is reproduced verbatim in Apache-2.0-Mathlib.txt. See https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The lock refers to eight external packages; their original terms remain distinct. No Mathlib/package source, cache, compiled objects or compiler is redistributed.
- The two PDFs embed subsetted Type 1 Latin Modern fonts, Copyright 2003–2021 B. Jackowski and J. M. Nowacki on behalf of TeX Users Groups, under the GUST Font License 1.0 (LPPL 1.3c or later); license materials reproduced as GUST-FONT-LICENSE.txt and LPPL-1.3c.tex. Latin Modern is based on Donald E. Knuth's Computer Modern.
- Both PDFs also embed a subset of AMS MSBM10, Copyright (c) 1997, 2009 American Mathematical Society, Reserved Font Name MSBM10, licensed under SIL Open Font License 1.1 (OFL-1.1-AMS.txt). The document license does not extend to font software. No standalone font software is supplied.
- The license texts reproduced here retain their original terms; no separate grant over those texts is asserted.

This release neither grants rights in third-party works nor makes claims of newness, correctness guarantees, peer review or fitness for a particular purpose. See VERIFICATION_SCOPE.md for the precise machine-verification limits.
