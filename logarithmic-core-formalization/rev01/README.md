# Strict incidence bounds for sorted projections — F6Core02

Kotaro Tanzawa, independent researcher, Japan. 31 December 2026. Unrefereed, AI-assisted mathematical research. The named author initiated and directed the research and is responsible for the claims; ChatGPT substantially assisted proof development, drafting and code. Codex-supported tools assisted reproduction and package checks.

## Mathematical scope

For each fixed dimension and cardinality cap, a suitable fixed list of directions separates all real multisets with repeated points allowed. The generic list is chosen before the input, not a statement about every list. The dyadic estimate provides the earlier logarithmic ceiling, while the variable-base strict incidence test yields exact finite sufficient improvements below that ceiling under the stated conditions. The latter are not claimed to be optimal or better than every other published bound. A failed scalar test does not establish a collision or lower bound.

The paper and the Japanese summary explain the hypotheses and distinguish ordinary proof, exact finite computations and formal statements. The terminal Lean statements include `F6.Geo.separate_dyadic`, `separate_strict`, `separate_rank`, `separate_certified` and `simultaneous`; the strict direction test is a numerical premise of the applicable endpoint theorem. Optimization, first-success bands, all suggested improvements and the later rank refinements are not collectively formalized. No distinct-kernel validation, human peer review, or final novelty determination is claimed. See the claim map, source and literature note.

## Standalone finite replay

Use Python 3.12 or later, standard library only, assertions enabled. From this root run `sha256sum -c SHA256SUMS`, then `python3 -B controls/replay.py --quick` or `python3 -B controls/replay.py` for complete regeneration of the four JSON data sets. The included three earlier supplemental controls reproduce only the data needed for the paper. The original nested research archive is not required. This replay does not invoke Lean or prove the ordinary arguments.

## Lean replay

Use Lean 4.24.0 commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b and mathlib v4.24.0 with the exact pins in `dependencies/`. Set `MATHLIB_ROOT` to the absolute prepared mathlib path, then run `source controls/lean_env.sh` and `python3 -B controls/run_lean.py > ../lean-rerun.log`. The script builds from fresh project sources, checks expected positive files and five expected negative controls. The original author's results were independently repeated on the same pinned standard kernel: 34 modules, 29 positive check files and 5 expected rejections. The 290 axiom reports and selected graph tables matched exactly. See `verification/INDEPENDENT_REPLAY.md` for the actual timeout/resumption and limits. Full raw execution logs are not distributed. To check your newly generated log against the supplied tables, use a disposable copy: create `logs/`, place your complete transcript at `logs/lean-build.log`, then run `python3 -B controls/inspect_lean.py` and `python3 -B controls/routes.py`. A distinct kernel implementation is not claimed. Pinned library dependencies and toolchain are obtained separately from public upstream sources. No compiler, third-party library source, binaries or external manuscripts are distributed.

The source PDF is rebuilt with pdfLaTeX and external standard TeX packages; the source remains the authoritative mathematical text. The proof source files have not been modified from the research original. The file-specific license notice is in `LICENSES/README.md`; grants take effect only upon the author’s authorized public release of this revision.
