# How D38 uses D37 Rev01

Kotaro Tanzawa, *Nine fixed directions for planar multisets*, D37 Rev01, 1 January 2027, unrefereed preprint. [DOI 10.5281/zenodo.25847622](https://doi.org/10.5281/zenodo.25847622) · [Fixed repository revision](https://github.com/jojokiti-boop/anonymous-projection-research/tree/f5ef5c41658f83d858aa60638fd787d5edd4caf0/nine-directions-thirty-seven-points/rev01).

The archive `D37_Rev01_Release.zip` is included byte for byte, with all its notices. Its length is 2,367,800 bytes and its SHA-256 is `072f02633a7b91f0b0f90df2313c4dd53cfd26e323e480b8eb731c7ca736dd1a`. The accompanying `GitHub_SHA256SUMS` matches the manifest inside it. The references below use that edition alone. D38 adds the even endpoint, new case analysis and an updated integer specialization in separate files. No change is made inside D37.

## Logical use

| D38 step | Input from D37 Rev01 | Scope |
|---|---|---|
| Cancellation | Theorem 1 and its proof in Part I §§1–8, with Parts II–VII | Separation through 37 holds at the same independent slopes before specialization. A surviving component must have mass 38 per sign. |
| Reduction | Part I §§1–3, Part II P2–P7 and P11, Part VI P7.2 | One maximal lift, derivative and Gram bounds, subsystem costs. D38 evaluates the bounds at the new mass. |
| Low dimensions | Part I §6, Part III E3, E4 and E6, Part V N3 | Stress, contraction and small-layer facts. D38 uses six representatives in `certificates/E6.json` and its own displacement test. |
| Moments and higher ranks | Part I §§3–4 and 6–8 | In particular §6 gives the ratio argument and §7 gives the descent through fifth-moment vanishing. D38 supplies its own even-mass layer analysis and the extension of the fourth-moment step to codimension at most five. |
| Fixed lists | Part I §9 | The kernel argument and coefficient bound are applied anew, with base-38 digits. |
| Obstructions | Theorem 2, Part I §10 and Part IV S9 | Every eight-row list fails at 30, and every nine-row list fails at 59. Only the first is needed for the minimum on 30–38. The separation proof uses neither obstruction. |

The D37 count of 533 records is a comparison baseline. D38 tests all records again. Its full generation routes include `tests/generate.py` from D37 and a hybrid calculation sharing that arithmetic. Copies of the same D37 data in different appendix trees represent a single source. In particular the Part VI copies of `plane.json`, `check_plane.py` and `edge.json` agree byte for byte with their earlier counterparts. Its `check_edge.py` changes two path references. The six E6 representatives agree with the earlier table.

## File scope and credits

[D37_Members.csv](D37_Members.csv) indexes all 94 files relative to the inner `D37_Rev01_Release/` directory. It includes the 92 payloads, their inventory and the manifest. Each file receives a primary role in the necessity column. Direct proof and finite input mark steps used in D38. Prior proof and prior finite identify earlier support for the cited results. Lower proof and lower finite identify the obstruction argument. Regeneration, comparison, validation and integrity describe computation or checking. The other roles cover provenance, rights, examples and presentation. A typeset copy and its sources can encode the same proof. Every member is retained to preserve the archive.

The table follows the original `RIGHTS.csv` and adds the sources and adaptations recorded for the 31 earlier files in `INHERITED.csv`. The terms for the author's D37 text and data are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), within the scope of `RIGHTS.md`. D37 software retains the MIT notice in `LICENSE-CODE.txt`, copyright 2026–2027 Kotaro Tanzawa. Third-party material retains its own terms. In the D37 PDF these include the GUST Font License 1.0 for Latin Modern and the SIL Open Font License 1.1 for the AMS fonts with reserved names MSAM10 and MSBM10. See the inner `THIRD-PARTY/NOTICES.md` and the three accompanying license files. These font records apply to the D37 PDF only. The inventory documents the recorded terms and does not certify ownership or confer permission to release D38.
