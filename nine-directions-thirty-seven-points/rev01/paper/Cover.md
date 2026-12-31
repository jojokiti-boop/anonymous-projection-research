# From 533 arithmetic rows to five geometric arguments

A **raw row** records \((r,R,S,\mathrm{sort}(a))\) together with the binary face counts, slack and sorted bit frequencies of Section 3. Call its first four fields its **tag**. A tag retains physical rank. Suppressing frequencies gives 322 records from 533 rows. Suppressing the remaining binary information gives 244 tags at entry. The table keeps the original zero-based row numbers even after sorting into proof groups.

## All merger choices

Each high-order reading contributes a separate decision. If no merger works, record one terminal rejection. At indices \(397,405,426\) there are two ordinary readings each. They have \((e,f,t,b_*)=(6,1,0,1)\) and \((5,2,0,2)\). The first fails the skew test and the second fails the repeated-index cubic test. The archive checks every index, including both alternatives at these three indices.

\begin{center}\small
\begin{tabular}{lr}
\toprule
Decision & Number\\\midrule
No admissible bit merger &20\\
Rank two, quartic or insufficient support &10+10\\
Rank two, three parts, two cubics or three axes &9+7+1\\
Skew image and kernel constraints &346\\
Two-dimensional skew image &9\\
Repeated index in degree three &6\\
Scalar fourth-moment contradiction &27\\\midrule
Total exclusions &445\\
Transferred to ordinary arguments &91\\\bottomrule
\end{tabular}
\end{center}

Thus \(533+3=536\) interpretations lead to \(536-445=91\) distinct raw indices. The fourth-moment comparison applies to 49 of the interpretations. Its 27 exclusions leave 22 with \((R,S)=(10,21)\), joined by 69 lower-dimensional records. The forced moment identities and the separate scalar inequality have different uses. In particular the sign of the inequality at dimension ten requires a fifth-moment argument.

## What can be forgotten

The partition below is by the hypotheses of the ordinary proofs. At \(R=8,S=15\) or \(R=9,S=18\) with at least three lines use the line test. The contraction test at \((9,19)\) also uses the common zero-slack second-order profile, checked on **all thirteen** raw records before grouping. At \((8,16)\) use the pencil test. For \((10,21)\) use the fifth moment. At \(R=9,\ S=17,18\) with at most two lines use the sixth moment.

Sorting a rank word renames directions. It never changes which spaces are attached to those directions in the geometric proof. The arguments work for every realization of each indicated type. They require no assumption that different rows admit a simultaneous realization of any independently optimized bounds.

\begin{center}\small
\begin{tabular}{lrrl}
\toprule
Argument & Raw indices & Tags & Place\\\midrule
Lines &27&16& Section 6\\
Contraction &13&12& Section 6\\
Five-direction pencil &7&7& Section 6\\
Fifth moment &22&7& Section 7\\
Sixth moment &22&10& Section 8\\\midrule
Total &91&52&\\\bottomrule
\end{tabular}
\end{center}

\clearpage
## Complete index of the 52 tags

Each occupied rank column represents one tag. Each entry is a raw index or an inclusive range. A dash means that there is no surviving record for that rank. Words are in nondecreasing order. The table is generated from routes52.csv. The full decisions are in branches536.csv.

\begin{center}
\small
\renewcommand{\arraystretch}{1.12}
\begin{tabular}{lrrcrr}
\toprule
Argument & \(R\)& \(S\)&Rank word & \(r=2\)& \(r=3\)\\
\midrule
ROUTE_ROWS
\bottomrule
\end{tabular}
\end{center}

The last five words need both ranks. In particular the first one-line word in that group has eight planes and rank sum 17. The other has seven planes, one three-space and rank sum 18. These two cases have different load comparisons in Section 8.
