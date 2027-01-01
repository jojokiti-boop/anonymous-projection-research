# Nine fixed directions for planar multisets of up to 39 points

Kotaro Tanzawa · Independent Researcher, Japan  
D39 Rev01 · 1 January 2027 · Unrefereed preprint

Start with [the English manuscript](D39_Rev01_Release_EN.pdf). Section 1 states the theorem. The guide on p. 43 identifies the dependencies, p. 44 explains induction at fixed slopes and p. 47 separates two counts at physical dimension three. Manuscript sources are in proof/.

## Authorship and verification

Kotaro Tanzawa set the research question and the 39-point scope, directed the work, specified verification priorities and requested revisions. He takes responsibility for the claims and any errors. OpenAI ChatGPT and Codex contributed substantially to proof development, case analysis, attempts at refutation, programming, computations, drafting, editing and typesetting.

The author makes no claim to have personally checked every line of the proofs, code, computations or sources. This preprint is unrefereed. No complete independent certification, end-to-end formal verification or priority claim is made. The finite certificate checks specified data and implications. Section 14 distinguishes those checks from the written argument.

## The corrected induction

For every independent input s, H0 uses cancellation at s and the exclusion for each new endpoint. After the connected pattern is chosen, one maximizing lift and its own base projection z are used. Formal variation on that lift is allowed. Section 8 compares generators at a regular pivot. The numerical ledger does not certify the ordinary argument.

Read the original D37 Part IV S4 with K. Tanzawa, [*Corrigendum to the mass-34 argument for nine fixed directions*, v1.0, pp. 2–3](https://zenodo.org/records/25860138), [DOI 10.5281/zenodo.25860138](https://doi.org/10.5281/zenodo.25860138), [fixed GitHub sources](https://github.com/jojokiti-boop/anonymous-projection-research/tree/0152fb12ddeac7b736f135646bade5ce333bac7f/corrections/nine-directions-d37-d38-s4/v1.0). Apply H1 once at 34, replacing stress.tex lines 93–96. The D37 copy in D38 retains the original wording. H1 replaces that step in the proof, without editing either public archive. There is no second patch at mass 38 or 39. The correction ZIP has SHA-256 8eb30189f70e04e9ce298681f2592bf4fa1fa7f05e8207a16ad2e9dc080ee8e7. The original correction bundle and the record of the eleven files at the pinned GitHub commit are in reference/. The old public preprints retain their own identifiers.

## What is counted

[Claims.csv](Claims.csv) maps 18 claims to their assumptions and uses. [Dependencies.csv](Dependencies.csv) lists the 31 exits. D1–D3 feed 60 rows (one decision each). I12 stops at the D3 row bound on four. F12 needs the corollary and L1 on 56. L2 supplies equality in the rank-four residual subcase. The full conclusion of F applies to 235 readings. Its first proof already covers the four-value case, leaving A3 as an alternative only.

In physical dimension three, put d = S − 2R + 1 and u = a₁ + a₂ + a₅ − 3, with ranks in increasing order. The T3 sum comparison excludes 206 above the threshold and 109 nonuniform equality cases. Its four uniform equality cases remain K-skew. The full d > u comparison marks 1,419 readings, including all 1,376 K-three readings and 43 others (21 L3, 6 N19 and 16 F10). The 315 are part of the 1,376. No row has been moved.

## Offline checks

Extract the ZIP into a fresh directory. In its root, use Python 3.10 or later with assertions enabled. The focused command checks the upstream source anchors, the single in-memory replacement, rank guards, reading counts and rejection of modified assignments. It uses the fixed tables without regenerating them. SHA256SUMS covers every other file, including FILES.csv. That inventory covers the payload and excludes the inventory and manifest themselves.

~~~sh
sha256sum -c SHA256SUMS
python3 -B replay.py --focused
~~~

The following commands are optional. The default run checks the finite certificate using the Python standard library. The --full run also regenerates the rows and the D38 reference calculations. It requires g++ with C++17 and an executable temporary directory. Use --jobs 1 for sequential execution. The last command invokes the original D37 generator at this endpoint. The broader enumerations were not rerun for this edition’s final packaging.

~~~sh
python3 -B replay.py
python3 -B replay.py --full
python3 -B tests/original.py
~~~

The wider inherited tests include two linear failures in dual39.py and span_control.py, simple-pole and specialization controls in poles.py, mass-nine and overlap checks in mass9.py and slice_control.py, and sharp guards for coordinate independence and uniform ranks in three.py. These are scoped controls. No example here is a disjoint pair with nine independent projection reports.

## Tables and verification methods

- data/rows39.json is the full ordered array, no trailing line feed. Each tuple contains physical dimension, coefficient dimension, sum, sorted ranks, binary profile and sorted frequencies. In profile order the counts are singletons, edges, triangles, four-faces, five-faces and slack. The 666 five-face tuples encode lower bounds only.
- data/ledger5105.csv has one record per zero-based raw index. The old38 field is the corresponding zero-based D38 index or empty. data/readings5157.csv has one line per proof decision. The per-row reading number starts at one. The empty option is a uniform case, none in dense.csv is an infeasible search, plain means no merger, and a+b denotes a pair of bit frequencies. Codimension upper bounds always refer to the first-order space including the original column.
- data/from38.csv preserves every old reading, maps its full raw key to the new index and names the new rule set. Joining by that index gives the precise new options. Reading choices at the two endpoints are not a bijection. data/dense.csv and data/stress39.csv are the exact high-dimensional subledgers. Dependencies.csv lists all 31 exit names. Count distinct raw indices by union, as some indices touch more than one name. The assigned reading counts add.
- tests/degree.py adapts the independent D38 degree-list enumeration, including the graph pruning. tests/secondary.py calls the earlier arithmetic with the face function replaced by a C++17 search. It compares 33 small queries directly with the original. tests/third.py uses a separate arithmetic implementation with the same C++17 graph search, and regenerates both endpoint arrays. The first implementation shares no graph search code with the other two. The routes use the same mathematical necessary conditions. They are not independent proofs of necessity.
- tests/stress39.py uses equal-rank symmetry and tests/stress39_check.py enumerates labelled component nullities with a separate bit partition algorithm. tests/dense39.py uses recursive mergers and modular elimination at two node lists. tests/alt39.py independently enumerates set partitions and partner subsets and uses exact integer elimination on a third list.
- tests/low39.py checks the two rational specializations of the E6 representatives, their triples, the integer budgets of the layer arguments and small ranks. In the broader checks the D37 census is executed on a temporary extraction. tests/boundary.py checks normal-space budgets, the bit weights and a deliberately insufficient algebraic construction. tests/transfer.py computes the example minor by fraction-free integer elimination and checks data/integer39.json. In its power2 rows [1,k] means the row (1,2^k), not (1,k).
- tests/ledger.py creates the full join in memory and compares all bytes. tests/cover.py imports no other checker. It uses both separately verified subledgers, proves the independent routing counts by direct comparisons, checks the endpoint join and checks the residue and specialization arithmetic. tests/dependencies.py cross-checks the counts in the dependency index.

## Negative controls and limits

The optional broader checks reject a missing or replaced raw key, omitted and substituted decisions at 348 and 3410, a duplicated parent reading, an altered dependency count, collapsed E6 or tensor nodes, equal displacement specializations and a corrupt quartic profile. Separate controls exhibit the effect of dropping the three-coordinate or common-null-space restriction. The trace discriminant crosses zero on two of the previous low-codimension tests. The abstract cubic of Section 13 passes individual row caps but fails the joint determinant test. For the transfer, radix 38 merges two monomials in an actual minor, and base 2^76 fails the strict coefficient guard. Neither test implies failure of a particular earlier direction list.

## Rebuilding the English paper

Pandoc, XeLaTeX, DejaVu Serif, DejaVu Sans, DejaVu Sans Mono and Latin Modern Math are needed only for typesetting. Run from the root, creating a fresh directory outside the fixed tree.

~~~sh
mkdir ../d39-render
python3 -B typeset/make.py ../d39-render/article.tex
cd ../d39-render
xelatex -halt-on-error article.tex
xelatex -halt-on-error article.tex
~~~

## Provenance and terms

The original D38 Rev01 release, by Kotaro Tanzawa, is stored byte for byte under reference. See [D38 Rev01](https://doi.org/10.5281/zenodo.25857031). The GitHub revision is 2c207806a92de1c3309393dbe3ae3409a54f80bb in jojokiti-boop/anonymous-projection-research, path nine-directions-thirty-eight-points/rev01. The local Git object list in reference/github_tree.json records name, object ID and file size, with zero used for directories. The snapshot supports offline checks. D38 is 2,795,674 bytes, SHA-256 b15e1a6348fb2bc7070f41bfb40486fbfadb2c0f89ffaea49a5ae133013d4e45. The D37 Rev01 release inside it has [DOI 10.5281/zenodo.25847622](https://doi.org/10.5281/zenodo.25847622) and SHA-256 072f02633a7b91f0b0f90df2313c4dd53cfd26e323e480b8eb731c7ca736dd1a.

Earlier material includes D37 Section 3, its moment and small-array arguments, the D38 enumeration, codimension-five, stress, displacement, specialization and typesetting sources. Those materials have been adapted for 39, with new proofs and separate checks. Their original CC BY 4.0 and MIT terms and font notices are retained as applicable. Consult the supplied releases for the precise exceptions, third-party rights and original credits.

Kotaro Tanzawa licenses the original text, tables and data under CC BY 4.0 and the original software under the MIT License, to the extent he holds the relevant rights. Earlier works, third-party material and fonts retain their own terms. See [RIGHTS.md](RIGHTS.md) for scope, exclusions and notices.
