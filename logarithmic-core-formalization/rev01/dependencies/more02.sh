export LEAN_PATH=.:.lake/packages/batteries/.lake/build/lib/lean LEAN_SRC_PATH=.:$(echo .lake/packages/*|tr ' ' ':') MATHLIB_CACHE_DIR="$PWD/.lc"
lean --run FetchLean.lean get Mathlib.Algebra.Module.Submodule.Union Mathlib.RingTheory.AlgebraicIndependent.Transcendental Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra Mathlib.RingTheory.Algebraic.Integral Mathlib.Analysis.Analytic.Uniqueness
