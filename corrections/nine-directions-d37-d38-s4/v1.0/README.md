# Corrigendum to the mass-34 argument for nine fixed directions

Kotaro Tanzawa · Independent Researcher, Japan  
Version 1.0 · 1 January 2027 · Unrefereed corrigendum

This standalone correction applies to both preprints listed below. It leaves the original editions intact. Read D37_D38_S4_Corrigendum_Release_EN.pdf alongside them. Page 1 identifies the error and quotes the two superseded paragraphs. Page 2 specifies the hypotheses and consequences. Page 3 gives the replacement.

## Affected editions

- [D37 Rev01, Nine fixed directions for planar multisets](https://doi.org/10.5281/zenodo.25847622), Part IV, S4, pp. 59–60 of the complete PDF. The faulty inference occurs on p. 59. In inherited/core06/plane/stress/stress.tex replace lines 93–96, including the page break. Leave the preceding case and S5 onward intact. [D37 fixed source tree](https://github.com/jojokiti-boop/anonymous-projection-research/tree/f5ef5c41658f83d858aa60638fd787d5edd4caf0/nine-directions-thirty-seven-points/rev01).
- [D38 Rev01, Nine fixed directions separate planar multisets through 38 points](https://doi.org/10.5281/zenodo.25857031), Chapter 1, “What first changes”. Apply the correction when using the D37 proof at the same independent slopes. The embedded D37 ZIP is the original edition. [D38 fixed source tree](https://github.com/jojokiti-boop/anonymous-projection-research/tree/2c207806a92de1c3309393dbe3ae3409a54f80bb/nine-directions-thirty-eight-points/rev01).

The resulting proof uses a residual rank bound of five. A shared triangle vertex would require at least six occurrences. The theorem statements, fixed-list specializations and finite tables are unchanged. The two prescribed-list obstructions of D37 Theorem 2 do not use this argument.

## Check and typeset

From a clean extraction use Python 3.10 or later, with no extra packages. Run the first command alone to check the inventory and local counts. Either additional command checks the quote and exact patch in memory against an original ZIP. No original archive is included or written.

    python3 -B verify.py
    python3 -B verify.py ../D37_Rev01_Release.zip
    python3 -B verify.py ../D38_Rev01_Release.zip

The commands assume the original ZIPs are next to the extracted directory. Their SHA-256 values in order are

    072f02633a7b91f0b0f90df2313c4dd53cfd26e323e480b8eb731c7ca736dd1a
    b15e1a6348fb2bc7070f41bfb40486fbfadb2c0f89ffaea49a5ae133013d4e45

Expected results include 18 maximum bases and 190 pairs of triangles. The finite checks concern only these elementary implications and source identity. They do not prove the geometric hypotheses. Read S4.patch as a unified text diff against the D37 root. Repair.tex is the replacement in that diff and is included directly by Corrigendum.tex.

With pdfLaTeX and the packages listed in the source, use an empty output directory outside this tree. Set the build variables once and run the pdfLaTeX command three times. PDF bytes can vary with the typesetting environment.

    export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
    pdflatex -no-shell-escape -halt-on-error -output-directory=../out -jobname=D37_D38_S4_Corrigendum_Release_EN Corrigendum.tex

FILES.csv records byte counts, CRC-32 and SHA-256 for each payload file. SHA256SUMS includes FILES.csv and all payloads. Its own digest is external.

## Attribution and licences

- The quoted paragraphs and unchanged context in the patch are from Kotaro Tanzawa, D37 Rev01, Part IV, S4, © 2027 Kotaro Tanzawa, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Their original licence continues. The printed quotation omits the page break. The new text changes the rank inference and supplies the full priority and support argument. Retain attribution, the source, applicable notices and a description of changes.
- Kotaro Tanzawa licenses the article, TeX, README, manuscript diff S4.patch, inventories and other original documentation under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). See [the licence text](terms/CC-BY-4.0.txt). The same terms apply to the author's content in the PDF.
- Only the author's original verification program [verify.py](verify.py) is licensed under the [MIT License](terms/MIT.txt). Retain the applicable copyright and permission notice. The accompanying notice is carried over from D37.
- These grants apply only to rights the author is entitled to license. Other works, software and font programs retain their own terms. The PDF embeds Latin Modern Type 1 subsets, copyright 2003–2009 B. Jackowski and J. M. Nowacki on behalf of TeX Users Groups. See the [GUST Font License](terms/GUST-FONT-LICENSE.txt). No standalone fonts are distributed. Licence texts retain their own terms.

## Responsibility and verification

Kotaro Tanzawa directed the work and takes responsibility for the correction, the claims and any errors. OpenAI ChatGPT/Codex contributed substantially to detecting the error, developing and testing the proof, programming, drafting, comparison and typesetting. No personal line-by-line verification is claimed.

This corrigendum has not been peer reviewed. Verification covers the specified file changes, the abstract direction example, the finite incidences and the document build. The original full enumerations were not rerun. The argument for the geometric implications is an ordinary mathematical proof. No formal verification of the main theorems is claimed.
