# An exact edge obstruction after both chamber and sign counts tie

This check treats a specific real arrangement of eight directions with dependent abscissae. It is independent of the proof for algebraically independent abscissae. For \(i=0,\ldots,7\), use
\[
  s_i=i,\quad c=(0,0,0,10,12,15,20,30),\qquad v_i=(-s_i,1,c_i).
\]
The seven coplanar triples are 012, 036, 045, 137, 146, 247, 256. There is no coplanar quadruple. The dual arrangement has precisely 44 chambers. Its two parity classes both have 22 chambers, including 18 triangular and 4 quadrilateral chambers in each class. Thus even the numbers required of the two signs pose no obstruction here.

To check these counts use the chamber sign sets \(A=\{i:f(v_i)<0\}\). After normalization every chamber has a functional taking values \(c_i-a s_i-b\) or their negatives. Equalities of two values \(c_i-a s_i\) occur at the finitely many slopes determined by pairs. Pick one sample \(a\) in each intervening interval, including both exterior intervals. Sorting those eight values gives all possible negative sets as prefixes or complements, since ties can be avoided in every chamber. Two chambers sharing just one sign change are adjacent by a segment crossing that plane. The parity of the size of the negative set changes on every adjacency.

Suppose a nonzero signed configuration after cancellation with at most 22 occurrences of each sign balances along the eight directions. Equality in the chamber bound forces all support sites to be exposed vertices, and each chamber identifies its unique maximizing vertex. Write \((A,i)\) for the edge between chambers labelled \(A\) and \(A\cup\{i\}\), with \(i\notin A\). As established by the wall argument, this edge vector equals \(\pm\lambda(A,i)v_i\), with \(\lambda(A,i)>0\).

Choose the marked points on an ordinary or triple line \(c=a s+b\), labelled in ascending order by the list \(H\). Take the functional
\[
                   f(v_i)=\epsilon (c_i-a s_i-b),\qquad \epsilon\in\{1,-1\}.
\]
Its exposed face has exactly the vertices belonging to the \(2|H|\) chambers around it. Every incident chamber supplies a vertex by continuity, and every maximizing vertex appears there by perturbation toward one of its exposing functionals. Their cyclic order starts with all signs positive on \(H\), other signs fixed by \(f\), and toggles the labels of \(H\) in ascending order twice. Indeed on these directions the perturbation takes the form \(u+v s_i\). With \(v>0\), decreasing \(u\) gives the first pass, and negating the perturbation gives the second. The face is a polygon because two consecutive edges have distinct directions.

On a quadrilateral face opposite edges have equal scale by closure. For a hexagonal face take three consecutive edges in directions \(i,j,k\). The chord between the endpoints of this path is parallel to \(v_j\). The initial vertex must have a partner on its \(v_j\)-line. That partner belongs to the same face because \(f(v_j)=0\). Neighbors in the boundary cycle have one of the other directions. At distance two on either side the displacement includes one edge parallel to \(v_j\) and one nonparallel edge, so is also impossible. This leaves just the opposite vertex. Taking the determinant of the chord with \(v_j\) after projection onto the first two coordinates gives
\[
           \frac{\lambda_k}{\lambda_i}
                  =\frac{|s_i-s_j|}{|s_k-s_j|}.
\]
Absolute values accommodate either orientation of traversal.

The table gives a closed chain of six edges, with the face containing each edge and its successor and the forced ratio of the successor scale to the current scale. Digits in the first column list the elements of a set. The final row returns to the first edge.

| \(A\) | \(i\) | \(H\) | \(\epsilon\) | ratio |
|---|---|---|---|---|
| 367 | 0 | 045 | −1 | 5 |
| 3567 | 4 | 34 | −1 | 1 |
| 567 | 4 | 247 | +1 | 3/5 |
| 56 | 2 | 256 | +1 | 3 |
| empty | 6 | 67 | +1 | 1 |
| 7 | 6 | 036 | −1 | 1 |

In every row the specified edges are separated by exactly one intervening edge of that face. The product of ratios is 9, whereas positive scales on a closed chain require 1. The checker code/edge44.py verifies all six boundary memberships, distances and ratios by integer or rational arithmetic.

Thus this particular seven-triple arrangement attains the chamber and parity counts but cannot support the required simultaneous matchings on 44 sites. This does not classify other special arrangements or exclude collisions after the third coordinate is discarded.
