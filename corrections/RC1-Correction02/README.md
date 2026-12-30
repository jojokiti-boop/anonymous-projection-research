# Sorted projections for three points — Reproofs and a Lean formalization of the exact threshold

**RC1-Correction02 · 30 December 2026 · unrefereed AI-assisted research record**

[Correction and chronology](CORRECTION.md) · [Paper](Threshold_Correction02.pdf) · [LaTeX](Threshold_Correction02.tex)

Akihiro Koide presented a proof of the threshold and generic separation in Theorem 2.1 of Figshare [v1](https://doi.org/10.6084/m9.figshare.34767996.v1) and [v2](https://doi.org/10.6084/m9.figshare.34767996.v2). In every dimension k ≥ 2, exactly 2k fixed nonzero real directions suffice and fewer cannot distinguish every three-point multiset. Repeated points are allowed. Both versions also give rational choices and a stronger positive integer bound in Appendix A, Proposition A.1. We withdraw any claim to first discovery. Section 7 of Lester and Sørensen, arXiv:2611.06470v4, was the motivation.

Our first reproof shares substantial structure with Koide’s. The quadratic argument treats a more general planar group action. Neither the alternative argument, extension nor formalization is claimed as a verified first.

## Using the correction

This supplement contains the eight-page paper, its source, the correction, this README and SHA256SUMS. Check the files with `sha256sum -c SHA256SUMS`. Run pdfLaTeX three times on Threshold_Correction02.tex with shell escape disabled. For the unchanged code, use the [original release](https://github.com/jojokiti-boop/anonymous-projection-research/releases/tag/v0.1.0-rc1) or [Zenodo](https://doi.org/10.5281/zenodo.25759264). The frozen source commit is `cf087f42b9618e40c9e0701a3f623677d944ecd5`. Historical files retained there include

- Threshold_RC1.zip — immutable original RC1 containing the complete Lean project, mathematical source audit, references, verification scripts and reference build evidence.
- independent_statement_check.lean — a separately written literal restatement of the target problem in terms of injectivity on the subtype of cardinality-three multisets; it is verified as a consequence of the original formal theorem, not a second independent proof.
- independent_build.log — clean independent source rebuild, axiom audit and kernel replay transcript; includes the separately written restatement.
- SHA256SUMS — checksums of the original release files.

## Original verification and scope

Lean 4.24.0 and Mathlib at revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7 were used. In an independently prepared environment, all 1,703 pinned dependency cache objects were hash-checked, 16 proof modules freshly built, 57 named declarations inspected for axiom use, and 235 distinct declarations replayed successfully through the Lean kernel. The final theorem and the independent restatement depend on only propext, Classical.choice and Quot.sound. The Mathlib cache objects were not rebuilt from source. No independent human peer review is represented.

The formal proof covers the exact threshold, principal-open genericity and positive integer existence. The separate numerical height bound, full-measure interpretation, alternative quadratic proof and finite-group extension in the manuscript are not claimed to have been formalized. The original archive has SHA-256 f3d98f6316d8c8cdae058441f82732a1b0474cfc637a16a2a37eb2b24b04d253.

## Research credit and provenance

Research initiated and directed by **Kotaro Tanzawa (丹沢甲太郎)**; research record and release responsibility: Kotaro Tanzawa. OpenAI ChatGPT and Codex systems contributed substantially to mathematical proof development, literature checks, computation, Lean formalization, debugging, writing and review. AI systems are not authors; the role of the human participant described here is not a claim that they independently proved or professionally reviewed the results. Formal journal authorship and human mathematical verification are not yet settled. Priority, novelty and journal acceptance are not claimed as independently established.

The frozen archive includes its contemporaneous pre-release notes. Those notes describe the state before any release decision; this README describes the release candidate separately. They are retained unchanged for provenance.

## Citation and permissions

Provisional title-first citation for this revision — *Sorted projections for three points — Reproofs and a Lean formalization of the exact threshold*, RC1-Correction02, 30 December 2026, unrefereed AI-assisted research record. For the formal statement cite Triple.statement in the original archive. The original DOI identifies the earlier version only.

No separate reuse license has been selected. No additional rights or permissions are represented by this statement. Third-party dependencies and cited works retain their own terms. No personal or workplace contact information is supplied.
