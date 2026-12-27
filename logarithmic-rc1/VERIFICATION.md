# Verification and reproducibility

## Status
On 27 December 2026, a fresh, separately provisioned environment downloaded the official Lean 4.24.0 Linux x86_64 release (commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b) and checked out Mathlib at f897ebcf72cd16f89ab4577d0c826cd14afaafc7. All eight transitive package Git revisions were compared with Mathlib's checked-in manifest. The official Mathlib cache supplied 1,701 required dependency files. The included eleven original proof modules were then rebuilt from source with warnings treated as errors, in an empty temporary directory. No previously compiled project objects were used.

- `Erasure.logarithmic`, `Erasure.literal` and the additional direct injectivity restatement `fixed_nonzero_directions` all compiled, with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
- A replay over a dependency-only Lean environment (3,301 imported base modules; no original project declarations in that base) succeeded for all 193 declarations, including 152 theorem declarations, in the 11 original modules. The replay checks absence of unsafe, partial, axiom, and directly placeholder-dependent project declarations. No duplicate declarations were merged.
- The separately added `StatementCheck.lean` directly restates fixed nonzero direction injectivity on the cardinality subtype, using `Erasure.logarithmic`. It is not a second proof. Its compilation and axiom report appear in the same log; it is not counted among the 11 replayed modules.

The original proof modules are byte-for-byte copies of the preserved source. The human-readable manuscript and `Scope.lean`, `Recheck.lean`, `run.sh`, and `StatementCheck.lean` are prepared for this extract. The independent build initially encountered an unnecessary-simpa warning in the new restatement driver (treated as an error); this was resolved by using `simp at e`. The original proof sources were unchanged and the entire build/replay was then rerun successfully. The final successful output is in `audit/independent-build.log`. The toolchain and package pin check is recorded in `audit/dependency-pins.txt`, including the SHA-256 of the downloaded official Lean binary archive.

This verifies the specified upper theorem. It is not an independent human proof review, not a from-source rebuild of the entire Lean/Mathlib ecosystem, and not replay in an independently implemented kernel. The upstream release and official cached dependencies form the trust base. No other unpublished theorem, sharper analytical coefficient or conjecture is included or claimed.

## Repeat the proof checks

Install Lean 4.24.0 from the [official release](https://github.com/leanprover/lean4/releases/tag/v4.24.0) or through elan, ensuring `lean --version` reports commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b. Clone the official Mathlib repository and check out the pinned revision:
```sh
git clone https://github.com/leanprover-community/mathlib4.git
cd mathlib4
git checkout --detach f897ebcf72cd16f89ab4577d0c826cd14afaafc7
# In this pinned checkout, fetch compiled transitive dependencies:
lake exe cache get
```
Alternatively, retrieve only the required import closure using the official cache command:
```sh
lake exe cache get $(grep -h '^import Mathlib\.' /absolute/path/to/release/lean/*.lean | awk '{print $2}' | sort -u)
```
Keep the checked-in dependency manifest untouched; do not run a dependency update. Check package revisions against the recorded manifest. Put the pinned Lean binaries on PATH, then run:
```sh
MATHLIB_ROOT=/absolute/path/to/mathlib4 bash /absolute/path/to/release/lean/run.sh
```
This selects only the relevant source files; no project object files are distributed. The mathematical statement can be read directly in `lean/Logarithmic.lean` and `lean/StatementCheck.lean`. Lean and Mathlib are independently licensed upstream projects (Apache-2.0); their source and binary distributions are not vendored here.

## Literature check
The exact definition and first question were reviewed in Lester–Sørensen, [arXiv:2611.06470v4](https://arxiv.org/abs/2611.06470v4), latest version listed on 27 December 2026 (24 November revision). Related work includes [Matoušek–Přívětivý–Škovroň (2008)](https://doi.org/10.1137/080715706) and [Dym et al. (2026)](https://arxiv.org/abs/2510.22186v2). The scoped search found no competing resolution of precisely this order question, but is not an exhaustive review and does not establish priority. The paper's ordinary proof is a human-readable presentation of the finite-grid method, not an assertion of human authorship or independent human certification.
