# Separate finite replay of selected controls, 31 December 2026

Python 3.12 / SymPy 1.14.0, assertions enabled. The four untouched source scripts were run separately during package preparation. All completed exit zero without a detected failed assertion:

- flag25.py: four Vandermonde-type dimension pairs; all 512 subsets of nonzero pairs over F2; sharpness and cover/degeneracy checks.
- geometry24.py: exact finite geometry, restrictions and degeneracy controls only.
- perp24.py: exact common-space/null and non-null-line controls.
- planes25.py: local rational four-space configurations, transverse-plane/crossing controls.

These are finite, local tests, not proof certificates for the complete generic theorem. No new Lean execution is inferred from them. The earlier pinned Lean replay is separately summarized in README and ObservedTerminalAxioms.txt.
