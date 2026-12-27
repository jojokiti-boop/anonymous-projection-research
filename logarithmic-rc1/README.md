# Logarithmically many sorted projections suffice

**Unrefereed AI-assisted research record — logarithmic release candidate (27 December 2026).**

For integers d ≥ 0 and n ≥ 1, there are m = 2(4d+1)(⌊log₂(2n)⌋+1) distinct positive integers t₁,…,tₘ such that the fixed directions (1,tᵢ,…,tᵢᵈ) simultaneously distinguish every pair of real n-point multisets in dimension d+1 by their sorted scalar projections. Repeated points and degenerate configurations are allowed. The nodes are chosen before the multisets are quantified. In particular, with k=d+1≥2 this gives m_k(n)=O(k log(2n)), uniformly in k and n. Together with the known grouped-dipole lower bound it gives m_k(n)=Θ(k log(2n)). This is a machine-checked candidate answer to the first open question in §7 of Christopher Gorham Lester and Raymond Hau Sørensen, *How many sorted projections determine any n points in R^k?*, arXiv:2611.06470v4 (24 November 2026): https://arxiv.org/abs/2611.06470v4. The novelty and priority assessment is not independently settled.

## Files and scope
- `LogarithmicProjections.pdf` and `LogarithmicProjections.tex` — self-contained mathematical proof of the displayed upper bound, with the matching classical-order lower bound and statement comparison.
- `lean/` — the frozen proof sources needed for `Erasure.logarithmic`, auxiliary theorems, and separately prepared statement/replay drivers. `Erasure.literal` gives the more general finite cutoff 2n < (3/2)^{⌊m/(4d+1)⌋} with the same fixed-grid separation conclusion.
- `VERIFICATION.md` — exact build instructions, dependency pins, statement scope and verification record.
- `SHA256SUMS` — hashes of release files.

Only this coarse logarithmic theorem and its supporting elementary results are the subject of this release. No exact asymptotic constant, general-direction genericity, numerical reconstruction algorithm, special finite-point threshold, other later research or journal acceptance is claimed here. The proof concerns exact equality, not robustness to noisy observations. Equality of multisets of real scalar values is equivalent to equality of their sorted lists; every chosen direction is nonzero because its first component is 1.

## Verification
The proof uses Lean 4.24.0 and Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The literal statement and its dependencies are included. A fresh build using the pinned official dependencies and a dependency-only kernel replay succeeded on 11 modules, 193 declarations, including 152 theorem declarations. The additional direct restatement `fixed_nonzero_directions` also compiled. The upper theorem and its restatement depend on only `propext`, `Classical.choice`, and `Quot.sound`. See `VERIFICATION.md` for the precise checks actually performed and their limits. No independent human peer review or second proof assistant is represented. The Mathlib dependencies are part of the trust base.

## Research credit and provenance
Research initiated and directed by **Kotaro Tanzawa (丹沢甲太郎)**; research record and release responsibility: Kotaro Tanzawa. OpenAI ChatGPT and Codex systems contributed substantially to mathematical research, proof construction, literature checks, formalization, debugging, writing and review. AI systems are not authors. The human role described here does not assert that the human participant independently proved or professionally reviewed the mathematical results. Formal journal authorship, human mathematical verification, scholarly novelty and priority remain unsettled.

This is a standalone extract of a previously frozen research record. Included original proof modules are unaltered; newly prepared documentation and verification drivers are identified separately. The earlier three-point result remains a distinct release (https://github.com/jojokiti-boop/anonymous-projection-research/releases/tag/v0.1.0-rc1).

## Citation and permissions
Provisional title-first citation: *Logarithmically many sorted projections suffice*, logarithmic release candidate, 27 December 2026, unrefereed AI-assisted research record. Cite the exact frozen archive/hash and Lean theorem `Erasure.logarithmic`.
No separate reuse license has been selected. No additional rights or permissions are represented by this statement. Third-party dependencies and cited works retain their own terms. No personal or workplace contact information is supplied.
