# Correction to RC1 · 30 December 2026

I withdraw any claim that RC1 first established the exact three-point threshold. Akihiro Koide had already presented a proof in Theorem 2.1 of *Sharp Finite Projections for Three and Four Atoms: Minimality, Mass Rigidity, and Stable Reconstruction*, Figshare [v1](https://doi.org/10.6084/m9.figshare.34767996.v1) (24 October 2026) and [v2](https://doi.org/10.6084/m9.figshare.34767996.v2) (14 November 2026). For each dimension d ≥ 2, the minimum is 2d fixed nonzero real directions, uniformly over all three-point multisets, including repetitions. Both versions give generic separation on a nonempty Zariski-open set and rational choices.

Appendix A, Proposition A.1 in both versions gives positive integer entries at most 2·6^(2d−1) + binom(2d−1,d−1) + 1. RC1 gives the larger bound 2·6^(2d) + binom(2d−1,d−1) + 1. The latter is retained to explain the method. Neither the existence result nor the bound is a new contribution of RC1.

Section 7 of [Lester and Sørensen, v4](https://arxiv.org/abs/2611.06470v4) motivated this work. Its later presentation of the question as open should not have been used to infer priority. Koide v1 was public before RC1 was written and before its immutable release on 27 December 2026 at 01:38:46 JST.

RC1 should be read as an independent reproof and Lean formalization, with an alternative quadratic argument and a generalization to finite subgroups of O(2). The first proof substantially overlaps Koide’s Sections 2.1–2.5 in centering, parity, pairing and rank arguments. No novelty or first formalization is asserted for the remaining work. This comparison does not certify the prior proof or imply peer review.

The theorem statements, proofs and Lean sources are unchanged. This notice supersedes the earlier positioning in the abstract, introduction, README and release description. The historical [v0.1.0-rc1 release](https://github.com/jojokiti-boop/anonymous-projection-research/releases/tag/v0.1.0-rc1) and [Zenodo record](https://doi.org/10.5281/zenodo.25759264) remain the provenance for the original files.
