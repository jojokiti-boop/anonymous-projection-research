# The exact number of sorted projections for three points

**Unrefereed AI-assisted research record — RC1 (27 December 2026).**

> **Correction (30 December 2026):** RC1 withdraws any claim to first establishing the exact threshold. See the [correction notice and revised manuscript](https://github.com/jojokiti-boop/anonymous-projection-research/tree/5ac273e00422b55dfefee5f403ddc554b8d53704/corrections/RC1-Correction02).

For every integer dimension k ≥ 2, the least number of fixed nonzero real directions whose sorted scalar projections distinguish every multiset of exactly three points is 2k. Repeated points and degenerate configurations are included. This is the problem posed in Section 7 of [Lester and Sørensen, arXiv:2611.06470v4](https://arxiv.org/abs/2611.06470v4); the prior work supplies the lower bound and the cases through dimension four.

## Files

- Threshold_RC1.pdf — the seven-page mathematical manuscript.
- Threshold_RC1.tex — manuscript source.
- Threshold_RC1.zip — immutable original RC1 containing the complete Lean project, mathematical source audit, references, verification scripts and reference build evidence.
- independent_statement_check.lean — a separately written literal restatement of the target problem in terms of injectivity on the subtype of cardinality-three multisets; it is verified as a consequence of the original formal theorem, not a second independent proof.
- independent_build.log — clean independent source rebuild, axiom audit and kernel replay transcript; includes the separately written restatement.
- SHA256SUMS — hashes of the release files.

## Verification and scope

Lean 4.24.0 and Mathlib at revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7 were used. In an independently prepared environment, all 1,703 pinned dependency cache objects were hash-checked, 16 proof modules freshly built, 57 named declarations inspected for axiom use, and 235 distinct declarations replayed successfully through the Lean kernel. The final theorem and the independent restatement depend on only propext, Classical.choice and Quot.sound. The Mathlib cache objects were not rebuilt from source. No independent human peer review is represented.

The formal proof covers the exact threshold, principal-open genericity and positive integer existence. The separate numerical height bound, full-measure interpretation, alternative quadratic proof and finite-group extension in the manuscript are not claimed to have been formalized. The original archive has SHA-256 f3d98f6316d8c8cdae058441f82732a1b0474cfc637a16a2a37eb2b24b04d253.

## Research credit and provenance

Research initiated and directed by **Kotaro Tanzawa (丹沢甲太郎)**; research record and release responsibility: Kotaro Tanzawa. OpenAI ChatGPT and Codex systems contributed substantially to mathematical proof development, literature checks, computation, Lean formalization, debugging, writing and review. AI systems are not authors; the role of the human participant described here is not a claim that they independently proved or professionally reviewed the results. Formal journal authorship and human mathematical verification are not yet settled. Priority, novelty and journal acceptance are not claimed as independently established.

The frozen archive includes its contemporaneous pre-release notes. Those notes describe the state before any release decision; this README describes the release candidate separately. They are retained unchanged for provenance.

## Citation and permissions

Provisional title-first citation: *The exact number of sorted projections for three points: two proofs and a Lean formalization of the sharp threshold*, RC1, 27 December 2026, unrefereed AI-assisted research record. Cite the frozen archive's SHA-256 and the exact theorem, Triple.statement.

No separate reuse license has been selected. No additional rights or permissions are represented by this statement. Third-party dependencies and cited works retain their own terms. No personal or workplace contact information is supplied.

## Further published records

The following unrefereed preprints and correction are available at their version-specific DOI links:

- [Eight directions, 29 points (Rev04)](https://doi.org/10.5281/zenodo.25846211)
- [Nine directions, 37 points (Rev01)](https://doi.org/10.5281/zenodo.25847622)
- [Nine directions, 38 points (Rev01)](https://doi.org/10.5281/zenodo.25857031)
- [Nine directions, 39 points (Rev01)](https://doi.org/10.5281/zenodo.25861472)
- [Correction to the 37- and 38-point records](https://doi.org/10.5281/zenodo.25860138)
