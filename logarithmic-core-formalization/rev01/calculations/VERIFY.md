# Independent replay of the integer certificates

Run `python3 calculations/verify.py` from the package root. The input defaults
to `certificates/bands.json` relative to the script. An optional argument
selects another file. The program uses only the Python standard library,
does not import the generator and never rewrites its input. A failed
test gives a nonzero exit. All proof checks remain active under Python's
optimization flag.

## Claim being checked

Let \(N=2n\), \(d=k-1\), \(w=t^d\), \(G_N(w)=\sum_{j=0}^{N-1}w^j\),
and \(0<t<1\). At the count immediately below the original ceiling,
\(2^m<N^k\le2^{m+1}\), a positive certificate means
\[
     G_N(w)\ \ge\ N\,((1+t^k)/2)^{m/k}
\]
at some interior \(t\). Equality works here because the incidence theorem
is strict. A negative certificate means this numerical test fails for
every interior \(t\). It supplies no counterexample to separation.

## Small inputs

For each \(2\le k\le10\) all seven even \(N=2,\ldots,14\) must occur in
order. The integer polynomial
\[
 P(t)=N^k(1+t^k)^m-2^m G_N(t^d)^k
\]
is reconstructed using inclusion-exclusion on bounded compositions.
The coefficient of \(u^j\) in \(G_N(u)^k\) is
\[
 \sum_{h=0}^{\lfloor j/N\rfloor}(-1)^h
   \binom{k}{h}\binom{j-Nh+k-1}{k-1}.
\]
A positive sample is checked by homogeneous Horner evaluation. For a
negative record, the dyadic cells must tile \([0,1]\) exactly in the
given order. On each cell \([j/b,(j+1)/b]\) with \(b=2^e\), independently
form \(Q(u)=[b(1+u)]^L P((j+(j+1)u)/(b(1+u)))\), with
\(L=\max(km,dk(N-1))\). Horner translation followed by the binomial
transform produces the coefficients directly. Nonnegativity with at
least one positive coefficient certifies positivity for \(u>0\).
Every interior join must be strictly positive. The global endpoints
are excluded. This replay does not reuse the subdivision tree.

## Large inputs and search coverage

For \(N\ge16\) the first relevant band is \(m=4k-1\). For each
successive integer \(m\), integer Newton iteration with explicit
two-sided power checks yields the least even \(N\ge16\) with
\(N^k>2^m\). An empty band must have no record. Otherwise its first
record must use precisely this \(N\). For fixed \(w<1\),
\(G_N(w)/N\) decreases with \(N\) as the average of a decreasing
sequence. An unsuccessful first test thus excludes a whole band.
At the first success the checker requires successive even counts up
to the next failure, or the boundary if the band ends first. Gaps,
duplicates, reordered rows and trailing data are rejected.

For \(w\le1/2\), an upper bound for the normalized finite objective
\(G_N(w)/[N((1+t^k)/2)^{m/k}]\) uses \(G_\infty(w)=1/(1-w)\).
The derivative of the infinite objective has the sign of
\[
 A(t)=d(1+t^k)-mt(1-t^d).
\]
This convex polynomial starts positive. Its value at \(t=2^{-1/d}\)
is negative because \((m-d)^d>2(2d)^d\), checked in every record.
Thus it has exactly one zero in the cut interval. The supplied
dyadics \(l/b,(l+1)/b\) must both be in that interval with \(l>0\)
and signs \(+,\,\le0\).

A record with \(r=0\) requires the increasing factor \(1/(1-w)\)
at the right endpoint times the decreasing reciprocal normalization
at the left to be strictly below one. A record with \(2\le r\le N\)
requires the normalized \(G_r\) at the left endpoint to be at least
one. The checker scales by binary shifts, uses exponentiation by
squaring, and constructs the truncated sum by integer Horner
recursion with no division by \(1-w\).

For \(1/2\le w<1\), the program checks a separate positive chart for
\((1+w^2)^4-G_{16}(w)\) on that half interval. The following ordinary
argument extends it to every \(N\ge16\). For positive real \(N\) use
\(G_N=(1-w^N)/(1-w)\). With \(s=-N\log w>0\),
\[
 \frac{d\log G_N(w)}{d\log N}=\frac{s}{e^s-1}
 < e^{-s/2}=w^{N/2}\le w^2\le \log_2(1+w^2).
\]
The strict inequality follows from \(2\sinh(s/2)>s\), and the last
one by concavity on \([0,1]\). Thus \(G_N(w)<(1+w^2)^{\log_2 N}\).
Since \(t^k=w^{k/d}\ge w^2\) and \(m/k<\log_2 N\), this upper bound
is below \(N((1+t^k)/2)^{m/k}\). The code verifies the polynomial
base case. The comparison for real \(N\) is an analytic proof.

## Finite stationary points

The three designated brackets must correspond to the first successful
large cases for \(k=2,3,4\). Both endpoints satisfy \(0<t^d\le1/2\).
Independently of \(A\), the verifier evaluates the sign of
\[
 d(1+t^k)\sum_{j<N}j w^j - m t^k\sum_{j<N}w^j
\]
by splitting the full finite sum into two blocks recursively, retaining
the ordinary and first moments as integers with a common power-of-two
denominator. The signs must be positive at the left and nonpositive
at the right.

For uniqueness in the cut interval, the derivative has equivalently
the sign of \(A(t)-dNw^{N-1}(1+t^k)/G_N(w)\). The subtracted term
is positive and strictly increasing since
\(G_N(w)/w^{N-1}=\sum_{j=0}^{N-1}w^{-j}\) is strictly decreasing.
Convexity and negativity at the cut force \(A\) to decrease as long
as it is nonnegative there. After its first zero no further change
back to positive is possible in the cut. The upper-domain argument
and successful lower certificate then make this the global optimum
for each designated case.

## Controls and limits

Twenty in-memory corruptions exercise coverage, inequalities, cut
membership, endpoint handling, finite derivatives and input parsing.
The log records each rejection and the hash of the bytes actually
checked. This is a deterministic integer replay of a finite search.
The incidence theorem, analytic comparison arguments and any assertion
of mathematical priority have separate proof obligations.
