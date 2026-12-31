# Source this from the extracted archive after preparing mathlib.
: "${MATHLIB_ROOT:?Set MATHLIB_ROOT to an absolute mathlib4 v4.24.0 root}"
export LEAN_PATH="$MATHLIB_ROOT/.lake/build/lib/lean"
for d in "$MATHLIB_ROOT"/.lake/packages/*/.lake/build/lib/lean; do
    export LEAN_PATH="$LEAN_PATH:$d"
done
