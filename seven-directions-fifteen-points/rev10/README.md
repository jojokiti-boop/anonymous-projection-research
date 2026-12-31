# Seven prescribed directions fail on ordinary sets of fifteen points — Revision 10

This unrefereed paper extends the multiset construction in [Revision 7](https://doi.org/10.5281/zenodo.25797926) to ordinary sets. See [the paper](Sets.pdf) for the proof and examples on pages 1–3 and the comparison of quantifiers on page 4. The two sets may intersect.

## Licenses

On publication, original material in Sets.tex and Sets.pdf is covered by [CC BY 4.0](LICENSE-PAPER.txt). Original Python, shell and Lean code, lakefile.toml and this README are covered by the [MIT License](LICENSE-CODE.txt) on publication. These terms apply only to rights held by the author. Earlier editions retain their own terms. Dependency pins and toolchain identifiers convey no rights in third-party software. Fonts, quoted material and dependencies retain their respective terms. No standalone fonts, Lean distribution or dependency sources are bundled.

## Reproduction
Run python3 test.py without optimization. The first two lines are the inputs of common in New.lean. Each bit marks one lexicographically ordered triple starting at bit zero. The remaining lines give coordinates, intersections, sorted histograms and signed seventh moments. Compile with pdflatex -halt-on-error Sets.tex (Latin Modern, AMS, microtype, booktabs, fancyhdr).
From a fresh directory containing these files, use elan with lean-toolchain (4.24.0). Keep lake-manifest.json unchanged. Run lake exe cache get to materialize the pinned dependencies and retrieve compiled objects, then sh build.sh. If building entirely from source, use lake build Mathlib.Data.Real.Basic Mathlib.Data.Finset.Card Mathlib.Tactic.LinearCombination in place of cache retrieval. Verification used a populated dependency cache. A complete cold build has not been verified. Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. For an existing compatible cache set PACKAGES to its .lake/packages directory and put Lean 4.24.0 on PATH.
The script checks New.lean then expects three errors in Negative.lean. The finite table check does not prove that the listed masks exhaust the planes. The real recovery lemma assumes the three observations. The conversion lemma assumes no duplicates. The geometric identification of the observations, assembly, change of basis and integer scaling are ordinary arguments. No full formalization or priority claim.
