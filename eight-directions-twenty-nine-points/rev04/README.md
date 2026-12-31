# Eight fixed planar projections separate real multisets through twenty-nine points

**Kotaro Tanzawa**  
Independent Researcher, Japan  
Rev04 · 1 January 2027 · Unrefereed preprint

[Read the paper](paper/8D29_Rev04_EN.pdf) · [Reproduce the results](REPRODUCE.md) · [Find a file](FILES.csv)

There exists a fixed list of eight planar observations that separates all real planar multisets of size at most 29. At 30 points an ambiguity can be constructed for each prescribed list. The two directions of the argument have different dependencies.

## Mathematical statements

For each row in the plane one observes a multiset of scalar products. The rows are fixed before either input is chosen. Occurrences in different projections are unpaired. Size counts multiplicity on one side.

| Statement | Evidence and dependence |
|---|---|
| A single eight-row list separates every pair of real planar multisets of size at most 29 | Theorem 1. Ordinary mathematical argument with finite checks, §§1–17. No F8 assumption. Unrefereed. |
| A nonempty Zariski open set of lists and explicit integer lists work simultaneously through 29 | §18, conditional on the preceding exclusion. The short weights on page 1 use an additional finite calculation. |
| For every list of eight rows there are two different ordinary sets of 30 points with identical observations | §19. The seven-row F8 theorem and a translation in the last kernel suffice. This implication does not need the upper bound. The Lean appendix includes Eight29.thirty. |
| Eight rows are necessary and sufficient at each size 15 through 29, and 30 is the first size at which every eight-row list fails | Corollary 1 uses both the upper argument and the separate F8 input. |
| Lean upper implication for the long list | Eight29.upperIf needs Eight25.ReducedTest Eight29.fixed 29. That geometric premise is open in Lean. The short-weight construction has no Lean claim here. |

The existence of a collision for some selected lists at 29 is consistent with Theorem 1. Section 19 gives a polygon example and an integer example, each with its own choice of directions.

## Reading the paper

The proof takes one least failure and retains the rational sites, multiplicities and eight matchings across the derivative and moment arguments. The contents page explains the forward references. Section 5 contains the full numerical census, §7 converts moment vanishing into mass bounds, and §§10–16 treat the two possible lift dimensions and the remaining equality cases.

The certificate directory contains twenty data files, fourteen calculation programs, their expected logs, a verifier and a local manifest. The records in focus29.csv are a diagnostic subset. Use bridge.csv and the independent series count for coverage. The full graph and the local implications conditional on the screen are described in REPRODUCE.md. No earlier project archive is needed.

The formal/lean directory contains the formal appendix, its expected output, two existing license notices and instructions implemented as scripts. Rebuilding requires the separately pinned Lean and Mathlib environment. The finite checks and typesetting are independent of that installation.

## Reproduction

Run from an unmodified copy of this directory. Write all new output elsewhere.

~~~bash
sha256sum --quiet -c SHA256SUMS
python3 -EB verify_package.py --negative
python3 -EB certificate/code/verify.py
python3 -EB certificate/code/verify.py --negative
~~~

See REPRODUCE.md for the complete procedure, including negative controls, optional PDF rebuilding, pinned sources, Lean replay and limitations. The top-level manifest covers all other files recursively. The archive digest travels separately.

## Author, citation and licenses

Kotaro Tanzawa directed the investigation and is responsible for the manuscript and supplements. OpenAI ChatGPT contributed substantially to mathematical research, proof development, attempted refutations, code, verification and writing. See [Contributions](CONTRIBUTIONS.md) for the disclosure, [CITATION.cff](CITATION.cff) for citation metadata and [Attribution](ATTRIBUTION.md) for earlier work and modifications.

The author's text, explanations and data are available under CC BY 4.0 and the author's code under MIT, to the extent the author can license them. The original F8 notices remain in effect. The copied Mathlib configuration is under Apache 2.0. Fonts and other third-party materials retain their own terms. See [Licenses](LICENSE.md) and [Third-party notices](THIRD-PARTY/NOTICES.md).
