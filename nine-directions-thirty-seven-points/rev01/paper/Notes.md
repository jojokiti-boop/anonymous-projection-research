# Scope, prior work and verification

## Which result uses which input

The nine-row theorem gives separation simultaneously for sizes one through 37. Its proof uses the six appended papers for the smaller sizes and the finite checks described in Sections 2–8. It requires neither the success of eight rows at 29 nor the seven-row construction of Section 10.

To prove the exact minimum from 30 through 37, combine this upper theorem with the obstruction at 30 for **every** eight-row list. That obstruction already appears in [T29, Section 19]. We verify the signed version because the same seed supplies the nine-row obstruction. For every nine-row list an ambiguity exists at 59. Padding gives the same conclusion at every larger size. The first size at which all nine-row lists fail lies between 38 and 59 inclusive. We leave 38 through 58 unresolved.

## Comparison with earlier work

**Observation model.** The sorted-column formulation of [BHS] admits different permutations on each observed column, including arbitrary choices at ties. Once the matching tuple is fixed, kernel containment gives a rank criterion. See [BHS, Proposition 3.8(1) in the preprint] for the coordinate-block setting and [LS, Lemma 2.7] for general lists. The generic dichotomy in [LS, Theorem 1.4] leaves the successful side to be proved at a given size. The sufficient full-spark count \(n(k-1)+1\) in [D, Theorem 4] gives 38 rows at \(k=2,n=37\).

**Trajectory and geometric methods.** A planar observation with row \((1,t)\) reports the values of affine trajectories at time \(t\). For derivative filtrations and determinant methods compare [Z, Lemmas 3.1–3.3 and supplements]. The appended papers develop the projected derivative, incidence, layer and trace methods through the even endpoint. At 37 the actual component mass is odd. The proof treats both physical ranks, the residual fifth moment at coefficient dimension ten and the sixth-moment cases at dimension nine. The list of five geometric arguments in Section 5 follows a finite cover by necessary conditions.

**Integer substitution.** The use of coordinate normalization, a bound on the coefficients of minors and positional encoding has direct precedents in [T29, Section 18]. Here the matrix after elimination has six free slopes. Section 9.3 uses a torus bound on coefficients and base-37 digits. Its large coordinates are specified exactly. We make no assertion of minimal height.

**Obstructions.** Theorem 1.3 of [LS] gives universal obstructions at 36 for eight rows and 60 for nine by the corresponding substitutions. See also [LS, Lemma 2.4] for products. The prescribed seven-direction input of [T7] yields 30 for eight as in [T29]. The two additional differences in Section 10 give at least one cancelled unit of each sign in the four translates. The proof of this saving uses the common matched row of the two chosen sites. The nine-row upper proof makes no use of it.

\clearpage

## Evidence and responsibility

The five final exclusions, the passage from real inputs to the numerical bounds, the specializations and the all-list constructions are ordinary mathematical proofs. Programs regenerate finite tables, check rational identities and test examples. They do not certify all geometric implications.

In the separate work [T29], the Lean theorem **Eight29.thirty** proves the eight-row obstruction at 30. The theorem **Eight29.upperIf** for the longer eight-row integer schedule assumes **Eight25.ReducedTest Eight29.fixed 29**. These are statements about that work. No Lean proof of the nine-row separation, its integer list or the universal obstruction at 59 is claimed here. This paper supplies no Lean build.

**Authorship and use of AI.** Kotaro Tanzawa defined the research questions and scope, directed the investigation and checks, and requested attempts to refute the arguments. OpenAI ChatGPT was used extensively to propose and develop arguments, search for flaws, write and revise code, generate and check certificates, draft and revise the manuscript, compare versions and prepare the files. The author takes responsibility for the mathematical claims, computations, citations and any remaining errors. The manuscript has not undergone independent human peer review. No priority claim follows from these comparisons.

**License.** © 2027 Kotaro Tanzawa. The author's text and data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The author's software is licensed under MIT. The separate font terms and rights of third parties remain unchanged. See RIGHTS.md in the accompanying archive.

## References

**[BHS]** R. Balan, N. Haghani and M. Singh, *Permutation-invariant representations with applications to graph deep learning*, [arXiv:2203.07546v1](https://arxiv.org/abs/2203.07546v1). *Applied and Computational Harmonic Analysis* **79** (2025), 101798. The corresponding journal proposition is cited as 3.9 in [T29]. Our pointer above uses the preprint numbering.

**[D]** Dym, Wellershoff, Tsoukanis, Levy and Balan, [arXiv:2510.22186v3](https://arxiv.org/abs/2510.22186v3), Theorem 4.

**[LS]** C. G. Lester and R. H. Sørensen, *How many sorted projections determine any \(n\) points in \(k\) dimensions?*, [arXiv:2611.06470v4](https://arxiv.org/abs/2611.06470v4).

**[T7]** K. Tanzawa, *Seven prescribed directions fail on ordinary sets of fifteen points*, Rev12, Theorem 0.1, [fixed source](https://github.com/jojokiti-boop/anonymous-projection-research/blob/4466135e40bd8bad51854b8a779ea7c01754f90a/seven-directions-fifteen-points/rev12/Sets.tex). See also [DOI 10.5281/zenodo.25822571](https://doi.org/10.5281/zenodo.25822571).

**[T29]** K. Tanzawa, *Eight fixed planar projections separate real multisets through twenty-nine points*, 8D29 Rev04, unrefereed preprint dated 1 January 2027. [Fixed manuscript and verification package](https://github.com/jojokiti-boop/anonymous-projection-research/tree/2d229ea0f20e860056a01fd7dd2802933f5500ce/eight-directions-twenty-nine-points/rev04), Theorem 1 and Sections 18–19. The two Lean statements are in [Review29.lean](https://github.com/jojokiti-boop/anonymous-projection-research/blob/2d229ea0f20e860056a01fd7dd2802933f5500ce/eight-directions-twenty-nine-points/rev04/formal/lean/Review29.lean) and [Gate29.lean](https://github.com/jojokiti-boop/anonymous-projection-research/blob/2d229ea0f20e860056a01fd7dd2802933f5500ce/eight-directions-twenty-nine-points/rev04/formal/lean/Gate29.lean), respectively.

**[Z]** Q. Zhao, *Fixed Sampling of Unlabeled Polynomial Trajectories*, v1, main paper and supplements, [DOI 10.5281/zenodo.25794612](https://doi.org/10.5281/zenodo.25794612).
