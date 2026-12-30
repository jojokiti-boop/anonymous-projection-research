# Seven directions fail on fifteen points

Kotaro Tanzawa · Independent Researcher, Japan

Revision 07 · Preprint · Not peer reviewed

For any fixed seven real linear rows on the plane there exist two unequal multisets of size 15 with identical value multisets in each row. Rows may vanish, repeat or be proportional. Matching is separate for each row. Points may repeat. Adding a common multiset gives each size at least 15, including 16. This rules out seven universal probes at these sizes. No sufficiency or minimal witness size is asserted.

## Reading the proof

FanoLower.pdf gives the ordinary argument using 30 labelled planes. The signed seventh-moment coefficient has magnitude 105. The extra-direction test concerns the constructed pair in the stated completed chart. Saniga [2] credits Polster for the labelled planes and partition. Fox [3] gives the cubic. The proposed contribution combines the cubic, its complementary quartic, row-dependent switches and a nonzero signed seventh moment.

For prescribed directions, compare the switching and product constructions [4,5] with Lester and Sørensen [1], whose five-plus-two grouping gives a collision at 24 points. The selected-direction examples [6,7] address a different quantifier. Agreement of low moments is familiar from lattice X-rays [8]. Inagaki et al. [9] use Fano designs to match degree-two moments in seven dimensions. Here the entire projected multiset agrees on each prescribed planar row. Reference numbers follow the paper. This limited comparison establishes no priority, asymptotic improvement or upper bound.

## Reproduction

Extract into an empty directory and run `sha256sum -c SHA256SUMS`. Use Lean 4.24.0 as specified in lean-toolchain. The included lake-manifest.json pins Mathlib v4.24.0 (f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and eight dependencies by Git revision. Preserve this file.

From the extraction root run `lake build Bridge`. For an offline build, first provision .lake/packages with the nine repositories at their listed revisions and compatible compiled dependency caches in their respective .lake/build directories. These are not included. The earlier unpinned attempt with networking disabled failed at Reservoir lookup. Checks with the pinned manifest use cached public dependencies. Neither fresh network resolution nor a full dependency rebuild is claimed.

To check the same 13 modules directly from a second clean extraction with the same dependency layout, use Bash and the pinned lean executable.

    root="$PWD/.lake/packages"
    export LEAN_PATH=".:$(printf '%s:' "$root"/*/.lake/build/lib/lean)"
    for m in FanoPoints FanoOrder FanoRow{0..6} Fano Arbitrary Challenge Bridge
    do
      lean -o "$m.olean" "$m.lean" || exit 1
    done

Fano.lean proves Fano.fifteen for ordered slopes. Arbitrary.lean gives Fano.all_rows and Fano.padded. Read Challenge.lean for the independent count, map and sort definitions and Bridge.lean for Challenge.certificate and Challenge.sorted15. The earlier Nanoda 0.4.31 check of those roots covered 8,054 declarations with propositional extensionality, classical choice and quotient soundness. The paper describes a separate 8,030-declaration export. Neither check covers the seventh-moment identity or the additional-direction characterization. No dedicated statement comparator was run.

For the paper run pdflatex -no-shell-escape FanoLower.tex twice. PDF metadata may vary.

## Contributions and AI use

Kotaro Tanzawa initiated and directed the research, selected the problem, guided the methodology, requested checks and evaluated the results. He takes responsibility for the manuscript and corrections. OpenAI's ChatGPT contributed substantially to mathematical exploration, proof development, formalization, coding, drafting and verification. Exact model versions and settings are unconfirmed. The author does not claim an independent derivation or personal verification of every step.

## License scope and effective date

The licenses below take effect when Kotaro Tanzawa authorizes and publicly releases Revision 07, only for rights he holds. Possession of a private review copy alone grants no public license. The included license texts are unchanged.

* FanoLower.tex and FanoLower.pdf — Creative Commons Attribution 4.0 International (CC BY 4.0). See LICENSE-PAPER.txt. Credit Kotaro Tanzawa, cite the title and version, link the source and license, and indicate changes.
* Original project code in the thirteen Lean modules and lakefile.toml, and the accompanying README — MIT. See LICENSE-CODE.txt.
* The manifest and toolchain pin identify dependencies. SHA256SUMS records file integrity. No upstream rights are granted here. Third-party materials including embedded fonts, Lean, Mathlib and its dependencies retain their respective terms. The package includes no dependency source trees or compiled Lean files.
