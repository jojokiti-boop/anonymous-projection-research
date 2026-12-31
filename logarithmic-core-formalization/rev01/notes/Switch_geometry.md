# A pivot exchange with a genuine corner

This is the geometric companion to `CheckSwitch.lean`. It gives an ordinary
proof that the data used there occur in the polynomial module. The Lean file
verifies the profile, including both sides and the tie, directly from the
finite data.

## Messages and columns

Take $k=2$. Write $a,b,c,d,e,f$ for the six independent nodes on edges
$01,02,13,14,25,26$ respectively. A realization by distinct polynomials of
degree at most one is obtained by rooting the tree at 0, setting $P_0=0$,
and adding $u_i(T-s_i)$ on descending edge $i$, with the six $u_i$ independent
over the node field. For any two labels the difference is a signed sum over
their nonempty path, so it is nonzero. At node $s_i$ it vanishes precisely
for the pair on edge $i$. Indeed any other path contains an edge $j\ne i$
whose coefficient of $u_j$ evaluates to $\pm(s_i-s_j)\ne0$.

Put $D=(2,3,3,1,1,1,1)$, $Y_v=(1+t^2)^{-D_v/2}$, $0<t<1$. The column for
$T^j e_v$ has score $t^j Y_v$. In descending score order the four constant
columns on the leaves $3,4,5,6$ come first. They span the last four edge
coordinates and every further leaf column is redundant. Modulo this span,
the constant column at 0 is $(1,1)$, up to a row sign convention, and
comes next among independent columns. The remaining one-dimensional
deficit may be filled by a constant column at 1 or 2, or by $(a,b)$
from $T e_0$. All other candidates have a smaller score than one of these.
Give the constant at 1 priority over the constant at 2.

The two candidates for the full degree vector are therefore
$$
B_E=(1,1,0,1,1,1,1),\qquad B_L=(2,0,0,1,1,1,1).
$$
Choose $B_E$ when $Y_1\ge tY_0$ and $B_L$ when $Y_1\le tY_0$. The unique
threshold is $t_* = \sqrt{(\sqrt5-1)/2}$ since $t^2(1+t^2)=1$.
Either tie order at $t_*$ works, provided the same order is used throughout
the construction of a single basis.

## Direct check of the nullities

In both cases the four leaf basis columns are $(T-c)e_3,(T-d)e_4,
(T-e)e_5,(T-f)e_6$. Coordinates below are in label order $0,\ldots,6$.
For $B_E$ take
$$
\begin{aligned}
p_0&=(T-b,a-b,0,a-b,a-b,0,0),\\
p_1&=(0,T-a,0,c-a,d-a,0,0),\\
p_2&=(1,1,1,1,1,1,1).
\end{aligned}
$$
For $B_L$ take
$$
\begin{aligned}
p_0&=((T-a)(T-b),0,0,0,0,0,0),\\
p_1&=((T-b)/(a-b),1,0,1,1,0,0),\\
p_2&=((T-a)/(b-a),0,1,0,0,1,1).
\end{aligned}
$$
Every tuple satisfies all six equations by evaluation. In each case the
leading monomial is $T^{B_v}e_v$ because lower score means larger shifted
degree. At the exchange, take 1 before 2 before 0 for $B_E$, or 0 before
1 before 2 for $B_L$ in descending-score tie order. The preceding
independence calculation excludes smaller leading exponents. Successive
leading-term cancellation proves spanning.

For $B_E$ simultaneously order rows and columns by $2,0,1,3,4,5,6$, and for
$B_L$ by $1,2,0,3,4,5,6$. Both matrices become lower triangular. Every
principal subdeterminant is the product of the corresponding diagonal
entries. The node factors occur once each, on coordinates
$(1,0,3,4,5,6)$ for $B_E$ and $(0,0,3,4,5,6)$ for $B_L$ in edge order.
At any node the principal nullity is one if that coordinate is present
and zero otherwise. In the singular case deleting that coordinate leaves
a nonsingular minor. This is exactly the function $z$ used in the test.

## Why continuity does not allow differentiation across the exchange

Write $H_E,H_L$ for the two fixed branches. Their difference is
$$
H_E-H_L=(1-t)(tY_0-Y_1)
=(1-t)Y_1\big(t\sqrt{1+t^2}-1\big).
$$
The derivative of $t\sqrt{1+t^2}$ is $(1+2t^2)/\sqrt{1+t^2}>0$.
Thus $H_E'(t_*)-H_L'(t_*)>0$. The lower envelope has a strictly larger
left derivative than right derivative at $t_*$. This gives a concrete
failure of differentiability even though both selected branch slopes
are nonnegative and the value is continuous.
