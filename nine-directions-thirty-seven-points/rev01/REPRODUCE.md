# Reproducing the finite evidence

Run from the extracted root, on a case-sensitive filesystem with original line endings. The main tests need Python 3.10 or newer and SymPy. The recorded environment used CPython 3.12.16 and SymPy 1.14.0. Use normal Python execution with assertions enabled. The inherited shell drivers also use Bash, standard Unix tools and a C++17 compiler named g++ (tested with Debian GCC 14.2). Neither a network connection nor a proof assistant is used.

## Main run

Both modes validate the tree against SHA256SUMS and FILES.csv at entry and exit. Use a clean extraction with no other files. The root replay.py and controls/replay.py invoke the same driver. Choose one command.

~~~sh
python3 -B controls/replay.py --full
~~~

This regenerates and compares both raw arithmetic ledgers and all arithmetic decisions, enumerates the 9,408 reduced squares for E6, checks ranks, restores the route assignments, checks the five CSV files and runs the examples and negative controls. It includes the short checks, the longer E6 check, both appendix shell drivers and the C++17 test. It uses one of the two byte-identical P11 generators and checks that the two inputs are identical. The code compares generated data in memory. No certificate is overwritten.

~~~sh
python3 -B controls/replay.py
~~~

This quicker command uses the supplied raw rows and six E6 representatives as inputs. It executes the decision and comparison steps and the examples. It skips the generation of the raw rows and the E6 census. The success of either command requires an exit code of zero. The appendix commands below are also available individually.

## Which parts of the proof are checked

* Tests for Sections 2 and 3 are in tests/generate.py and tests/eliminate.py. The former constructs raw records from numerical bounds. The latter resolves derivative orders and checks the eligible decisions. Modular pivots at a specialization are witnesses for generic lower bounds. A deficient specialization alone gives no generic upper bound.
* The order of the six entries of a raw row in certificates/rows36.json and rows37.json is physical rank r, coefficient dimension R, sum S, sorted ranks, binary face counts with slack, and sorted bit frequencies. Grouping uses the first four entries. A high-order option in decisions36.json or decisions37.json lists the numbers of increments in degrees two, three and four, the slack and a merger marker. The zero-based raw index is preserved. Entries marked low or moment pass to further arguments. The scalar inequality is a separate test on the moment entries.
* For Section 5, tests/ledger.py reconstructs branches536.csv and routes52.csv. At 37 there are 533 raw rows. Indices 397, 405 and 426 each have two interpretations. Each interpretation is checked. The 536 records lose 20 impossible mergers, 37 rank-two cases, 346 skew failures, nine skew pencil failures, six repeated-index cases and 27 scalar failures. The remaining 91 distinct raw indices yield 52 tags. Route totals in records and tags are 27/16 for lines, 13/12 for contraction, 7/7 for the five-direction pencil, 22/7 for the fifth moment and 22/10 for the sixth. The column raw0 uses spaces to separate multiple zero-based indices.
* For Section 2 the separate files branches36.csv and endpoint36.csv reconcile the two counting orders. The 219 records give 47 low and 26 moment records after the earlier filters, or 40 tags before scalar comparison. Taking the dimension-twelve case first and handling 25 tags by the indicated geometric arguments leaves 14, then eight after the other scalar comparisons, then six by the Gram comparison. Performing the scalar comparisons first gives 33 tags before the 25 geometric cases. The table labels the premises of the ordinary mass-36 proof. At 37, load37.csv distinguishes the 8-plane lower bound 11 from the 7-plane lower bound 10 under the no-direct-triple assumption of Section 8.
* For Section 6, tests/census.py orders the matchings by the image of zero after normalizing the unused matching. Of 9,408 representatives, 9,402 have rank 22 at the test specialization. Six have rank 21 there with simple observed projections on both sides. Tests in routing.py check these six representatives, triple connectivity, two separate rational pinned kernels for each representative, and 30 displacement minors. The routing.json file records the selected minors and route data. The script independent.py checks the small inequalities, contraction ranks at another specialization and the lower-bound table entries. It shares data and some definitions with the other scripts.
* For Section 9, certificates/integer.json encodes literal rows and power rows separately. A power entry [1,k] denotes (1, 2^k). Tests in integer.py check exponents, digit collisions for the wrong radix, coefficient and rank controls, and 225 normalized patterns for **four** rows at sizes one through three. They never expand the largest power. The proof for nine rows and all sizes through 37 uses determinant bounds in Section 9.3.
* For Section 10, inherited/core06/plane/stress/fano.py checks the parity orbit, all 210 formal projection identities, the alternating moment constant and a size-30 example. The file examples/overlap.py reconstructs one 59-per-sign example, verifying the nine histograms. The root driver also computes both examples directly from fano.json and overlap.json. The universal quantifiers are proved in Section 10.
* Controls include altered capacities, coincident nodes, proportional displacements, one merger option duplicated in place of another, an omitted index, wrong plane counts, a changed sign, an invalid translated corner and a one-coordinate perturbation. Rejection is expected. A matching count by itself does not verify the arithmetic decisions.

## Longer appendix runs

~~~sh
set -eu
python3 -B inherited/core06/plane/check_plane.py
python3 -B inherited/core06/plane/edge/check_edge.py
bash inherited/core06/plane/stress/replay.sh
bash inherited/core07/plane/frontier/replay.sh
python3 -B inherited/core07/plane/frontier/density.py
~~~

Part II verifies only the subsystem bounds used here, with 2 through 9 rows and 36 rank entries. It checks the four fixed signed identities on their reflected bases, rejects four altered copies, and verifies sixteen trace cutoffs. See P1, P5 and P11. The two copies of plane.json have identical bytes. Part III checks the six-copy patterns. The first shell driver runs the 34 and 35 tables, the Fano and endpoint tests, then compiles and executes layers7.cpp. In that program the final INCONCLUSIVE case is the deliberate repeated-slope control after the two target cases have passed. The second driver recomputes the common Part II table from the identical local copy, the earlier 36 census, its support tests and the reduction to 14. The last command checks the numerical steps from 14 to eight to six. The script inherited/audit.py, included in the main run, checks equality of the two copies of the input tables, the E6 correspondence, the 219 raw records after rank normalization, and the 14 selected tags. It also verifies endpoint arithmetic, arithmetic decisions on the stored 36 records and the Gram tests. The two drivers write only under newly allocated temporary directories and remove their temporary files. The complete run checks the eleven distinct keys in controls/expected.csv. This table names each program and the byte length and SHA-256 of its deterministic standard output after CRLF-to-LF normalization. The program base/check_plane.py used by the second driver is byte-identical to the named generator. The standard run checks the four keys verify_endpoints, audit, density and fano. Version banners and temporary names are excluded from these comparisons. A mismatch fails the run. The numerical inputs and their generation rules are in the certificates, JSON tables and accompanying code. A matching digest checks reproducibility of the specified output only.

The geometric implications, the elimination of the last six tags at 36 and the last 52 at 37, and the existence and integer specialization of separating lists are ordinary proofs. None of these commands certifies the entire mathematical argument.
