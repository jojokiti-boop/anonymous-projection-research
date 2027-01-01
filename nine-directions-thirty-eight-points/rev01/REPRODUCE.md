# Offline reproduction

Work in the extracted D38_Rev01_Release directory. Additional files in this tree cause the inventory check to fail. Keep any new logs and build products elsewhere. All indices called raw0 and parent_raw0 start at zero. Only reading1 starts at one.

## Verify and replay

The reference environment used Linux, Python 3.12.16 with assertions enabled, g++ 14.2.0 with C++17, SymPy 1.14.0 for the full parent replay, and Lean 4.24.0. The main 38-point computation uses standard Python modules. The hybrid graph calculation and parts of the full parent run require a local compiler and an executable temporary directory.

    python3 -B verify.py
    python3 -B replay.py
    python3 -B check/readings.py
    python3 -Bu replay.py --generate --hybrid --original
    sh lean/replay.sh

The first command verifies the inventory, parent identity and ordered reading table. The second re-evaluates the supplied rows, reconstructs four decision tables in temporary storage and compares them byte for byte. The third checks all 1,452 decisions and three deliberate corruptions. The fourth also generates all 38-point records in three ways. Omit individual flags to select a subset.

- --generate uses independent.py with degree-ordered graphs and separately implemented arithmetic.
- --hybrid uses the D37 arithmetic plus face_cache.cpp, an alternative graph program. It shares the arithmetic with the next run.
- --original runs the unchanged D37 generator at 38. Its default JSON representation is data/raw.json. The compact array data/rows38.json has SHA-256 4e043780ad3abcf953599d90abca0c0515d38a08770f305c82a4e48ad24ee8f3. Agreement is by ordered values including profiles and frequencies.

To check the parent’s finite certificates separately, extract the supplied archive into an empty temporary directory and run its full driver.

    tmp=$(mktemp -d)
    python3 -m zipfile -e reference/D37_Rev01_Release.zip "$tmp"
    python3 -Bu "$tmp/D37_Rev01_Release/replay.py" --full

The earlier archive includes its own reproduction instructions. This check does not reprove all earlier theorems or re-evaluate third-party research.

## Data and crosswalk

- data/ledger1441.csv is the principal table. The rank list contains nine space-separated integers. The profile is the five binary face counts and the bit slack. For the 60 records with a five-face, the frequency list gives only lower bounds. The optional preliminary rule in sectionRule may refer the record to a later test. The final column is definitive.
- high.csv covers 1,016 indices and branches.csv covers their 1,026 readings. dense.csv covers 169 further indices, one with two readings. References from the high table to the fifth-moment chapter are resolved in the principal table. The L3 test takes precedence when applicable.
- data/readings1452.csv expands the final table. The blank parent index identifies additions. The option column records stress interpretations and the exceptional bit mergers. The lower bound on the first-order dimension includes the initial covector. The codimension column records an upper bound. It need not be attained.
- D38_01_Dependencies.csv links the proof identifiers to the relevant D37 sections and new checks. Program names there are relative to check/ except for the top-level replay.py. The rule fourth5 uses P5 and G. Code checks the finite hypotheses. The geometric implications require the proofs.

The master check tests nonnegative Gram residual before using real square roots. For mass 37 at (11,23), E = −37/252 already forbids the record. The old negative-residual case is skipped at the scalar step. At 38 all retained records have nonnegative E. No odd-mass elimination is imported.

## Lean and typesetting

The shell script accepts an absolute path to the Lean binary in LEAN. It prints the axiom dependencies of six arithmetic statements. The kernel evaluations crossover and scalar use no axioms. The three natural-number arguments essential, six and sixCosts use propext, Classical.choice and Quot.sound. The finite table comparison pencil uses propext and Quot.sound. Its table is supplied. The geometric assumptions, the derivation of that table, enumeration completeness, the main theorem and the two obstructions are outside this formalization. The script returns success only after Lean rejects a reversed sign and an excessive lower bound.

The single source proof/D38_Rev01_EN.tex compiles under XeLaTeX with DejaVu and Latin Modern Math installed. To regenerate the TeX from the ten chapter files and the typeset fragments, use Pandoc 3.1.11.1. The output path must be new.

    tmp=$(mktemp -d)
    python3 -B typeset/make.py "$tmp/D38_Rev01_EN.tex"
    cmp proof/D38_Rev01_EN.tex "$tmp/D38_Rev01_EN.tex"
    (cd "$tmp" && xelatex -halt-on-error D38_Rev01_EN.tex && xelatex -halt-on-error D38_Rev01_EN.tex)

PDF metadata, subset identifiers and build environments can change the byte sequence. The PDF inside the archive is the master copy. FILES.csv lists all payload files, excluding itself and SHA256SUMS to avoid self-reference. SHA256SUMS includes FILES.csv and excludes only itself.

