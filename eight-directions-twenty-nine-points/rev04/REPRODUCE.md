# Reproducing the calculations and typesetting

Kotaro Tanzawa · Independent Researcher, Japan · Rev04 · 1 January 2027 · Unrefereed preprint

## Scope and integrity

Use a fresh, unmodified extraction on a case-sensitive filesystem. Compare the archive digest with the accompanying digest before extraction. In this release the path containing README.md is the package root. The archive has 123 files. There are 13 at the top level, 50 under certificate, 43 under formal/lean, 13 under paper and four under THIRD-PARTY. FILES.csv indexes all paths, including the manifests and the index itself. Each SHA256SUMS covers every other file under its own directory. A matching digest establishes identity with the referenced file. It does not certify the arguments.

The finite checks were run with CPython 3.12.16 on Linux. They require only the standard library. Keep assertions enabled. Use Bash, Python and GNU coreutils for the following commands. All scratch directories should be outside the extraction.

~~~bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
python3 -EB verify_package.py --negative
(cd formal/lean && sha256sum --quiet -c SHA256SUMS)
python3 -EB certificate/code/verify.py
python3 -EB certificate/code/verify.py --negative
~~~

The package verifier checks all three manifests, the 23-module source inventory and the file index. It also rejects undeclared directories and symlinks. Its six negative tests run in temporary copies. The certificate verifier checks the list of files and every local hash before running the fourteen programs. It compares output lines with certificate/logs. Success ends with “Finite programs compared 14 of 14”. With --negative, temporary copies of the certificate are modified, depleted and augmented. All three must be rejected. The commands --hash-only, --delta and --io select the inventory alone, the first two programs and the first five, respectively.

## What each program checks

| Program | Object of the check |
|---|---|
| review8 | High-rank windows, additional projected choices, extrema over ordered direction pairs and incorrect quantifier controls. |
| routes | Rebuilds the dependencies, 213 local records and two impact counts. It tests missing inputs and circular edges. |
| projectors | Rational inequalities and direction-pair bounds indexed by the selected records, including a case where the projector test alone is inconclusive. |
| controls | Ten local tests, including the equalities passed to later cases and the distinction between curve squares and unrestricted squares in §13. |
| special | The prescribed integer example, its 232 incidences and the rank test modulo 1013. |
| counts | Independent arithmetic census by polynomial products with 4,575 keys. |
| models | The selected list admitting an ambiguity at 29 and related numerical models. |
| integer | The minor bound and distinct weighted sums for the two integer schedules. The altered weight 28 gives a collision. |
| seed | Seven-row identities and instances of doubling. This finite sample alone does not imply the universal statement. |
| four | Four-direction cases and an invalid repeated test row. |
| fourplus | Triangle additions and affine span of templates. |
| adjacent | Triangle chains for two-dimensional kernels. |
| cubic | Exchange ranks, support enumeration and cubic estimates. |
| seven | A six-site specialization and chord counts. |

All fourteen comparisons are required for the full finite replay. None checks that the geometric reduction to its input follows. For example, the two quadrics tested by controls vanish identically on the parametrized quintic, since substitution gives polynomials of degree at most ten and eleven distinct test values are used. Their values in the ambient space have rank two. This refutes a stronger intermediate assertion, without producing any collision of the multisets.

## Typesetting

Use pdfLaTeX with Latin Modern, the AMS packages, geometry, booktabs, fancyhdr, xcolor, microtype and hyperref. The build here used pdfTeX 1.40.26 (TeX Live 2025/dev/Debian). Use the same working directory for the three passes and a clean external build directory.

~~~bash
export TZ=UTC FORCE_SOURCE_DATE=1 SOURCE_DATE_EPOCH=1798761600
OUT=$(mktemp -d)
(
 cd paper
 for n in 1 2 3; do
   pdflatex -recorder -no-shell-escape -interaction=nonstopmode -halt-on-error \
     -output-directory="$OUT" 8D29R4.tex > "$OUT/pass$n"
 done
)
grep 'Output written' "$OUT/pass3"
cmp "$OUT/8D29R4.pdf" paper/8D29_Rev04_EN.pdf
~~~

In two separate build directories, passes two and three each reproduced the same 67-page PDF. The fixed timestamp is for reproducible builds. It identifies the manuscript version and does not assign a publication date. For the seven displays with explicit tags in core, cubic and L, do not let the unnumbered display consume a numbered destination. The final log should have no duplicate destinations or undefined references. Different installations can change the PDF bytes. The following optional check uses PyMuPDF 1.26.6 to compare text, rendering at 108 dpi, outline and link destinations when bytes differ. It does not fetch the URI targets.

~~~bash
python3 -EB - "$OUT/8D29R4.pdf" <<'PY'
import sys, fitz
a, b = fitz.open('paper/8D29_Rev04_EN.pdf'), fitz.open(sys.argv[1])
assert len(a) == len(b) == 67 and a.get_toc() == b.get_toc()
def links(p):
    return [[l.get(k) for k in ('kind','page','from','to','uri','nameddest')]
            for l in p.get_links()]
for p, q in zip(a, b):
    assert p.get_text() == q.get_text() and links(p) == links(q)
    assert p.get_pixmap(dpi=108).samples == q.get_pixmap(dpi=108).samples
print('PASS PDF content and navigation')
PY
~~~

## The dependency tables

The census uses all 4,575 keys in `certificate/data/bridge.csv`, including 2,533 at the cap of 29. Its admissibility tests are necessary conditions. The 213 keys in `focus29.csv` form a diagnostic subset. Within it H means planar lift and rank at least thirteen, except for the rank-thirteen word 34444444. L is the complement. The 15 keys indexed by `rank1.csv` overlap this partition. A rank word encodes seven single digits and one remaining integer. Only records 201 and 203 have a two-digit last rank.

* `dependencies.csv` gives the full module graph in proof order. Each of the 46 nodes names a result or a group of implications in the indicated section. The 88 entries of `premises` across the rows point to earlier nodes. TwoFactor feeds both Odd and Fiber. Odd and View precede Budget. The projected branch first uses the screened ranges at D4. Density stops at fifth propagation. PlanarTiny combines it with the separate endpoint Tiny. Hmass passes equality to E13 or E14. The graph records required branches of the proof as a whole, including branches with mutually exclusive hypotheses.
* `proof213.csv` uses record numbers starting at 1. The two closure columns give local arguments conditional on the numerical screen. For those arguments `premises_given_screen` omits the direct Budget input at Positive, J1, L4 and D4. All explicit structural inputs remain. Unequal is used only in the rank-fifteen window with excess −1 or 0. Each space-separated list of endpoints is required together. The secondary list, when present, gives an alternative. The two columns ending in `_with_screen` include the entire Budget closure as well, even when Odd alone excludes a given key locally. This convention adds no dependency from Odd back to Budget.
* `impact.csv` includes all nodes, including zeros. Withdrawing a node removes every listed route for a key precisely when the node occurs in the intersection of that key's route closures. The first count and ID list take admission as given. The second pair also requires the numerical screen. For example TwoFactor occurs in every local route for 188 keys, whereas all 213 rely on it for the screen. Zero local losses do not imply that a lemma can be omitted from the theorem. Separate flags track the entire upper argument, its integer specialization and the thirty-point obstruction.

From the certificate directory run `python3 -EB code/routes.py` to compare all three generated tables byte for byte. To write them afresh use `--emit` in a separate working copy. The checker rejects circular dependencies, missing screen or product-rank inputs, and confusion between the local and screen-inclusive scopes. It verifies the indexing and finite conditions. The geometric implications are proved in the paper.

## Lean appendix

The appendix tests the longer radix-29 schedule. The ordinary proof, its arithmetic checks, the 30-point obstruction and the conditional upper result have different scopes. The author used ChatGPT in proof and software development. For the disclosure see CONTRIBUTIONS.md.

### Obtaining and checking the dependencies

The Lean 4.24.0 release for Linux x86-64 is available from the [Lean release page](https://github.com/leanprover/lean4/releases/tag/v4.24.0). The dependency index formal/lean/env/isolated_pins.csv records each repository, commit, local archive name and compressed archive hash. To reproduce the inputs, take the source tarball from the listed repository. For Mathlib the reference archive uses tag v4.24.0 and has prefix mathlib4-4.24.0. For the other eight repositories use their full commit identifiers. The public archive path is the repository URL followed by /archive/refs/tags/v4.24.0.tar.gz for Mathlib or /archive/COMMIT.tar.gz for each other project. Save each under the exact name in the archive column. Do not extract and repack before checking. Compression and path prefixes affect the bytes. A matching commit by itself does not guarantee a byte-identical archive. If a provider changes an archive, the strict test requires a retained copy with the recorded digest.

Use a separately prepared Mathlib v4.24.0 installation with the pinned Lake manifest and its package build directories. The protocol below uses its compiled objects as trusted inputs. It does not fetch them. The only copied Mathlib configuration file here is the linked [manifest](formal/lean/env/mathlib-lake-manifest.json), covered by the [upstream notices](THIRD-PARTY/NOTICES.md).

### Full project replay
 Let PINS be the absolute path to the nine local Git tar archives listed in formal/lean/env/isolated_pins.csv, with their recorded SHA-256 digests and Git commit headers. Let CACHE be the absolute path to a compatible prebuilt Mathlib directory with its Lake packages. Use the Linux x86-64 Lean 4.24.0 binary at commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, first on PATH. The binary SHA-256 is 8fadc3ed92cc9decb94c96ee9c0876e91e03a3a5e69138f32114f02789e2766c. Mathlib is pinned at f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Use the 2,786-byte build manifest in env for comparison. An extra final line feed changes its digest.

From the package root after checking the outer manifest, run this block in Bash. It creates a fresh source tree with the checked inputs and uses the existing build objects as trusted dependencies. It leaves the installed tree untouched. No dependency download or build is performed. If a required object is absent, the project build will fail. The checked installation used here had no separate build directory for Cli.

~~~bash
set -euo pipefail
: "${PINS:?Set PINS to the nine-archive directory}"
: "${CACHE:?Set CACHE to the prebuilt Mathlib directory}"
export LC_ALL=C.UTF-8
W=$(mktemp -d)
export MATHLIB="$W/mathlib"
(
  cd formal/lean
  sha256sum --quiet -c SHA256SUMS
  python3 -EB env/strict_sources.py "$PINS" --isolate "$MATHLIB"
  for p in "$MATHLIB" "$MATHLIB"/.lake/packages/*; do
    suffix=${p#"$MATHLIB"}
    external="$CACHE$suffix/.lake/build"
    if [ -d "$external/lib/lean" ]; then
      mkdir -p "$p/.lake"
      ln -s "$external" "$p/.lake/build"
    else
      test "$suffix" = "/.lake/packages/Cli"
    fi
  done
  python3 -EB env/strict_sources.py "$PINS" --tree "$MATHLIB"
  python3 -EB env/preflight.py
  bash replay.sh > "$W/lean.log" 2>&1
  cmp expected.log "$W/lean.log"
)
~~~

The scoped source check covers 8,038 files, including 8,013 Lean sources. It checks each package separately and excludes .lake build outputs and .git metadata. The Lean preflight checks the executable and build manifest digests, package names, and absence of FetchLean.olean at the roots of the ten candidate search paths. Source matching does not establish the origin of compiled objects. No independent kernel or cold Mathlib build is used. In particular, passing this test on the isolated tree says nothing about extra source files in another installation.

For an optional negative test, run the following in the same shell. It tests a separate temporary copy containing one extra Lean source and expects exit code 3.

~~~bash
(
  cd formal/lean
  python3 -EB env/strict_sources.py "$PINS" --isolate "$W/control"
  printf '%s\n' '-- Inventory control only.' > "$W/control/UnlistedCheck.lean"
  status=0
  python3 -EB env/strict_sources.py "$PINS" --tree "$W/control" > "$W/control.log" || status=$?
  test "$status" = 3
  grep -F 'EXTRA mathlib UnlistedCheck.lean' "$W/control.log"
  grep -F 'FAIL strict inventory 1' "$W/control.log"
)
~~~

### Interpreting the build

- The local manifest covers every other file in the Lean directory. The narrower input-sources.sha256 covers 22 prerequisite modules plus Review28. A full replay checks 26 modules, including those 23, followed by Positive.lean and four expected rejections. A successful replay ends with “PASS with explicit ReducedTest premise and all four intentional rejections”. The four type errors in expected.log are intentional.
- BadUnconditional removes the geometric hypothesis. BadPrefix supplies only the prefix through 28. BadThirty treats failure at 30 as failure at 29. BadRadix lowers the strict coefficient bound by one bit. Failure of these terms checks their types only.
- Eight29.thirty derives failure at 30 for arbitrary lists, via Fano.all_rows_finset, Review28.fromPublic and doubling. This conclusion is independent of the upper theorem. Eight29.upperIf assumes Eight25.ReducedTest Eight29.fixed 29, still unproved in Lean. The small bound through seven, reductions and radix arithmetic do not supply that premise. The geometric argument and the shorter integer schedule are outside this formalization.


### Validation of this edition

The finite programs were rerun in full. For the Lean appendix the previous full replay covered the same mathematical code. Changes to Review28, Review29 and Radix29 are confined to introductory comments. The final verification used two matching local copies of the 22 unchanged input sources and their prebuilt objects, recompiled Review28, Radix29, Gate29, Review29 and Positive, and ran the four rejection tests. The output from Review28 onward was compared with the corresponding part of expected.log. The procedure above is for an independent full replay from source against the pinned dependencies. Neither the earlier full project replay nor the incremental check rebuilds Mathlib or uses a second kernel.
