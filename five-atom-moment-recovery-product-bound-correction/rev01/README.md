# Equality in the product bound over a field

Kotaro Tanzawa · Independent Researcher, Japan  
2 January 2027 · Correction · Not peer reviewed

This note corrects one assertion about equality in the abstract (p. 1) and after the proof of equation (11) (§7, p. 11) of [Literature Revision 04](https://doi.org/10.5281/zenodo.25816200). The [earlier correction and reproducibility supplement](https://doi.org/10.5281/zenodo.25829457) remains unchanged.

Under the nonvanishing hypothesis of (11), the lower bound p + t − 1 holds over every field. At least p + t − 1 distinct field elements suffice to attain equality. Over the binary field with p = t = 3 the minimum is six. The proof of Theorem 1.1 uses only the lower bound.

## Files

- `F25_Rev04_Product_Correction.pdf` is the one-page correction.
- `F25_Rev04_Product_Correction.tex` is the complete source for pdfLaTeX.
- `README.md` describes the scope, attribution and file checks.
- `SHA256SUMS` lists the SHA-256 digests of the other three files.

To check the distributed files, run `sha256sum -c SHA256SUMS` in their directory. To typeset the note, copy the TeX source to a separate directory and run `pdflatex -no-shell-escape F25_Rev04_Product_Correction.tex` twice there. PDF bytes may depend on the TeX distribution and build environment.

## Attribution and license

Claude Duet identified the field-size issue. OpenAI Codex assisted with checking the binary example and drafting the correction. Kotaro Tanzawa takes responsibility for the contents.

© 2027 Kotaro Tanzawa. The authored text, TeX source and accompanying documentation are licensed under the [Creative Commons Attribution 4.0 International License](https://creativecommons.org/licenses/by/4.0/) (CC BY 4.0). The same terms apply to the checksum list to the extent rights subsist. Embedded fonts retain their own terms.
