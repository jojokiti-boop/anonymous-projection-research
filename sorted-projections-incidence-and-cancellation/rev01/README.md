# Sorted projections in every dimension
## An incidence bound and cancellation

Kotaro Tanzawa · 1 January 2027 · **Unrefereed preprint**

The PDF and its TeX source contain the complete ordinary proofs. Section numbers match page numbers. This guide gives the finite comparisons in a form that requires only integer and rational arithmetic. No executable code, inputs from reviewers, or formal proof files are required.

### Typesetting

Use XeLaTeX with Latin Modern, the standard Computer Modern and AMS mathematics fonts, and the packages named in the TeX preamble. In a clean directory containing F6_S07_EN.tex, run the following command twice to resolve cross-references.

~~~sh
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode F6_S07_EN.tex
~~~

The reference layout has 15 A4 pages. TeX and font versions can affect layout and PDF bytes.

### Exact checks for Sections 9–11

Use the following rows in order. Write $d=k-1$, $p=m/k$ and $R=2n$. All fractions are exact.

| $k$ | $n$ | $m$ | $R$ | $T$ | $z$ | $g$ | first $J$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 18 | 15 | 36 | 5/9 | 4/9 | 9/10 | 7 |
| 4 | 17 | 20 | 34 | 1/2 | 8/15 | 3/20 | 5 |
| 8 | 15 | 39 | 30 | 5/7 | 7/10 | 3/20 | 4 |

1. Use $P(x)=x^d-(d/k)x^k-d(1+p)x^{d+k}/(d+k)$ and $Q(x)=P(x)+d(1+p)x^{d+k+1}/(d+k+1)$. For each $Q(T)=a/b$ in lowest terms with $b>0$, check $a>0$ and $2^m(a+b)^k-(Rb)^k>0$. Compare the three fractions with Section 10. The older sufficient test in Section 9 retains both $P(x)\ge0$ and a strict power comparison. In its negative example the inadmissible base is less than $-2$.
2. Independently form the partial sums $S_j$ of Section 10 from $j=0$ through the indicated $J$. Use the finite binomial sum for $M_j$ and the coefficient recurrence printed there. Test $R\le S_j$ first. In these 19 comparisons $R-S_j$ is always positive. The first index with $(R-S_j)^k\le2^m$ must be $7,5,4$ respectively, with strict inequality at each first success.
3. Check $2^{md+1}<R^{kd}\le2^{(m+1)d}$. The two displayed row formulas in Section 11 give $m+1$ in each example. For the older polynomial bound compute the tangent upper bound $U(z)$ in that section and check $2^m(1+U(z))^k<R^k$. These are comparisons with specific formulas. The counts $15,20,39$ are sufficient and carry no claim of minimality or priority.

### Retained rows and two separate conclusions in Sections 12–13

1. For each $t=0,\ldots,m$, restart the recurrence of Section 12 at $l_0=1$. Use zero for negative indices and empty sums. Compute $B_t=\max(2,l_t,4[t\ge k])$. Check $2^m B_t^k>R^k2^t$ for all 77 inputs. The minima of $B_t^k/2^t$ occur at $(t,B_t)=(14,31),(19,31),(22,7)$. The three full-row values $l_m$ are $43,40,32$. Section 12 first removes zero coefficients and uses the nonzero leaf weights throughout the induction.
2. Keep $m,z$ fixed. Check $P(z)>0$ and $(R-g)^k<2^m(1+P(z))^k<R^k$. For each $t$, take the least integer $L\ge2$ with $L^k\ge2^t(1+P(z))^k$. Check $(L-c)^k>2^t$ with $c=2/5$ for $k=3$ and $c=3/20$ otherwise. Retain $(t,L)$ only when $(L-g)^k<2^t$. As $g<1$, no larger integer can pass. Only the first example has survivors, namely $(1,2),(2,2),(4,3),(5,4),(8,7)$. For $t=5,8$ also check $(L-1/2)^3>2^t$. These are necessary cost conditions.
3. For the mixed split set $k=3,t=15$ in the recurrence. A singleton child is last in one fixed tie order at every degree. Keep the numerator unchanged through $a=3$, giving $l_3=7$. For $a=4,\ldots,15$ subtract $B$ from the numerator inside the ceiling before dividing by $a$. With $B=8$ the last entry is 36. This alone contradicts the upper bound 35.
4. Restart from the cost conditions. Section 13 excludes three pairs using the same original points and exactly their retained rows. For the seven-point case use $m=8$ in $P$, giving $P_{3,8}(4/9)=100592/885735$. Verify $256\cdot986327^3-343\cdot885735^3=7297338140310583823>0$. The remaining two pairs give $B=4$. Restarting the mixed recurrence gives 40. Both 36 and 40 are conditional lower bounds on the number of children. Neither is a row count.

### Scope, attribution and license

The proof of Theorem 4 includes the planar test with $2^8<20^2\le2^9$. One list must work for all pairs, each side having support size at most ten. The theorem makes no minimality assertion about that test.

Section 15 describes the public Lean theorems, the limits of separate checks, the role of AI-assisted review and the author's responsibility. No full formal verification or independent human peer review is claimed. The mathematical results in this preprint do not depend on access to unpublished material. Earlier work is cited in the paper. The external links below identify earlier public records, not this preprint.

- [Tanzawa, logarithmic bound, V5.2](https://doi.org/10.5281/zenodo.25825208)
- [Tanzawa, strict incidence bounds, Rev01](https://doi.org/10.5281/zenodo.25828335)
- [Tanzawa, polynomial test, Supplement Rev01](https://doi.org/10.5281/zenodo.25829940)
- [Zhao, logarithmically many sorted projections](https://doi.org/10.5281/zenodo.25811153)

Upon public release, the author's original text in the PDF, TeX and this guide is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/), to the extent the author holds the applicable rights. Earlier works and third-party material retain their own terms. No standalone font files or executable code are distributed. The PDF embeds subsets of Latin Modern (B. Jackowski and J. M. Nowacki, [GUST Font License](https://ctan.org/license/gfl), based on LPPL) and Computer Modern and AMS typefaces from the American Mathematical Society distribution ([SIL Open Font License 1.1](https://openfontlicense.org/open-font-license-official-text/)). The font software remains under its original licenses, not CC BY 4.0.
