# How many sorted projections suffice? A strengthened logarithmic upper-bound candidate

**Unrefereed research candidate — 27 December 2026.**

For k≥2, n≥1, let m_k(n) be the least number of suitably chosen fixed real linear projection directions for which every multiset of n points in R^k is determined by its separate projected multisets (multiplicity retained, correspondence across rows unknown). This package proves

`(k−1)(1+floor(log₂ n))+1 ≤ m_k(n) ≤ ceil(k log₂(2n)).`

The lower bound is known (Dym et al., arXiv:2510.22186v2, Theorem 5 for n>1). The upper bound is a candidate improvement addressing Lester and Sørensen, arXiv:2611.06470v4, §7, first question, and improves the earlier [public logarithmic candidate](https://github.com/jojokiti-boop/anonymous-projection-research/tree/11877a6233552d12ef9ce384772f342129fc68f9/logarithmic-rc1). In the plane the same statement concerns parallel X-rays; higher-dimensional hyperplane fibres are not line X-rays. The stronger incidence inequality is ∑_v 2^(−D_v/k)>1 for distinct N≥2 points and suitably generic directions for fixed k,m,N, where D_v is the number of rows in which v has a partner. The paper proves that inequality and the transfer to unrestricted rows conventionally.

The Lean result chooses a single list of distinct positive integer moment-curve nodes before quantifying over input multisets. Its count is exactly Nat.clog 2 ((2*n)^k), mathematically ceil(k log₂(2n)). It also verifies weighted atom recovery for arbitrary additive commutative groups with support at most n, and an erasure guarantee for larger lists. The word recovery here means uniqueness, not an efficient decoding algorithm. The genericity/strict Kraft theorem in its full nonuniform form is not machine-verified. The paper and Guide identify the two proof routes independently.

## Files and reproducibility
- `Logarithmic.pdf` and `paper/Logarithmic.tex`: self-contained English proof.
- `lean/`: source closure, statement/axiom checks, same-kernel replay, guide and build log. Use Lean 4.24.0 (797c613eb9b6d4ec95db23e3e00af9ac6657f24b) and Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. `MATHLIB_ROOT=/absolute/path/to/mathlib bash lean/run.sh`. The build starts with source in a fresh temporary directory and depends on the pinned prebuilt Mathlib dependencies; it does not use previous project oleans. See Guide for theorem definitions and scope. The trust base is Lean kernel and pinned dependencies.
- `SHA256SUMS`: exact checksums of all other package files (`sha256sum -c SHA256SUMS`).

## Provenance and status
Research initiated and directed by Kotaro Tanzawa, responsible for release and research record. ChatGPT and Codex contributed substantially to mathematical discovery, proof drafting, formalization and verification; AI systems are not authors. Scholarly authorship eligibility, novelty, priority and independent mathematical expert review remain to be established. This is not a journal acceptance or peer-reviewed publication. The previous releases remain unchanged. No license is specified; no reuse authorization beyond applicable law is represented. Third-party dependencies and cited works retain their own terms. The scope is solely the improved logarithmic upper bound and associated incidence, genericity, weighted uniqueness and erasure results; no computational efficiency, row-corruption or noise claims are made.
