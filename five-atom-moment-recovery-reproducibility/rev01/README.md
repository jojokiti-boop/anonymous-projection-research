# F25 Rev04 correction and reproducibility supplement

Kotaro Tanzawa, independent researcher, Japan. Unrefereed research. Fixed predecessor: https://doi.org/10.5281/zenodo.25816200. The exact predecessor PDF is included (SHA-256 afac0adb49eba5d525c0c125b1c7f60fbd01c561e5f8a0b8b0e6e02d55609df3). It is not a revised paper and no prior published file is modified.

Read ERRATUM.md for two important presentation corrections and the quantifier clarification. CLAIMS.md and ClaimMap.pdf distinguish the ordinary proof, formal scope and known antecedents. Theorem 1.1 is unchanged: suitably chosen fixed 2k scalar projections for Q in k≥4 and all positive measures supported on at most five sites each; any smaller list can fail. The complete measure is not reconstructed.

## Integrity and finite checks

From this package root run `sha256sum -c SHA256SUMS`. In a normal Python 3.12 environment with SymPy 1.14.0 installed and assertions enabled, run the following from the root.

```sh
python3 -B calculations/flag25.py
python3 -B calculations/geometry24.py
python3 -B calculations/perp24.py
python3 -B calculations/planes25.py
```

The four scripts completed under Python 3.12 and SymPy 1.14.0 in the separate package check; see verification/FiniteReplaySummary.md. The four exact finite controls are unchanged selected source files from earlier work supporting the same public theorem. The scripts describe their own boundaries; they do not prove genericity or the full theorem, and do not run Lean. No network needed for verification once prerequisites are installed.

## Formal replay

Use Linux and an exact Lean 4.24.0 Release compiler, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, plus mathlib v4.24.0 with exact manifest and the required public dependencies already built. The toolchain, compiler binaries, source trees and dependency caches are not distributed. The imports needed are in proof/ExternalImports.txt and the fixed manifest is in proof/mathlib-lake-manifest.json; in a correctly prepared public mathlib checkout the standard cache tool can retrieve matching imports. The replay itself performs no network download.

```sh
export PATH=/path/to/lean/bin:$PATH
export MATHLIB_ROOT=/absolute/path/to/pinned/mathlib
export F25_JOBS=4 LEAN_NUM_THREADS=2
bash proof/replay.sh > ../f25-replay.log 2> ../f25-replay.err
```

This checks the selected source manifest and literal type pins, creates a temporary build, compiles the import closure, runs standard Lean's replay, checks the end statements, and audits axioms. Use normal Python execution (not optimization). Only the temporary build is deleted at exit. The 190 original source modules are unchanged; the selected 141 named targets and auxiliary drivers are scoped to the stated public theorem and design/completion interfaces. The closure is module-level, not a proof-term-minimal construction. A successful earlier scoped fresh build with pinned public prebuilt prerequisites recorded 1575 scoped declarations and 1254 theorem types, 141 literal target checks, standard axioms only. See verification/ObservedTerminalAxioms.txt. The raw private transcripts are not supplied. This does not constitute an alternative-kernel check, a fresh cold dependency build or a replay of all original mutation controls.

Only ordinary proofs cover the fully algebraic incidence theorem and fifth-root design assembly, actual weighted completion, specialization and the measure dictionary. The new documents contain no other research extensions. Author/AI contributions and conditional release terms: LICENSES/README.md. The package and paper are unrefereed; no final novelty or review guarantee.
