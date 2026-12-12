# O8 — necessary finite rank tests for arbitrary mixed switching

Assume the class, fixed cap $R$ and sufficiently small fixed
step of [the quadratic approach theorem](MIXED-QUADRATIC-APPROACH.md).
The endpoints are positive multiples $r,u$ of the two rays in
[the mixed calculation](MIXED-WEAK-RETURN.md#1-realizing-the-coefficients).
All claims about almost every trajectory are for absolutely
continuous initialization. In particular we do not posit a
density for the distribution of endpoints.

**Result.** If this class has positive measure then almost
every trajectory in it satisfies both of the following necessary
conditions at its own endpoint.

1. For every integer $k\ge6$ there is a segment of at most
   $\lceil 2k/h\rceil$ steps in the limiting linear dynamics
   with at least $k$ simultaneous contact constraints on the
   same nonzero initial vector. Here $h>0$ is any fixed lower
   bound strictly below the frequency in (1) of the cited
   theorem. The stack of the $k$ observation rows in §1 has
   rank at most five.
2. For every integer $B\ge1$ there is a finite word $w$
   of length at least $B$ with a nonzero subspace
   $V\subset\ker H$ satisfying $M_w V=V$, where $H$ reads
   the first normal and $M_w$ is the derivative product.
   The space contains a vector with both readouts strictly
   positive in magnitude coordinates. In particular
   \[
     \det \begin{pmatrix}
       H\\ H M_w\\ H M_w^2\\ H M_w^3\\ H M_w^4\\ H M_w^5
     \end{pmatrix}=0 .                                        \tag{1}
   \]
   A finite upper bound on the required length depends only
   on $B,h$. The word itself occurs between two contacts
   on a weak limiting trajectory. We do not assert that
   repeating it is an admissible trajectory.

The conditions also hold pointwise without the measure
qualification for every trajectory satisfying the estimates
and frequency used below. In particular they are not
restrictions to eventually periodic masks.

## 1. The six-dimensional linear system

Use $t=\eta\varepsilon/50$. In this section remove the data
factor $\varepsilon/50$ from $w_j$ and use $w_j$ in these
units. Let $\xi_j$ be displacement from the actual hidden
endpoint. In the coordinates
\[
 (U,V,E,F,Y,Z)=
 (-a_1,-a_2,-w_1\cdot\xi_1,-w_2\cdot\xi_2,
       X_1\cdot\xi_1/5,X_2\cdot\xi_2/21)
\]
write $H=(0,0,0,0,1,0)$. The letter $V$ in these coordinates
is a scalar, distinct from the invariant subspace in the
statement. With $s=\pm1$ the first sign and $q=2/3,-1/3$
on the negative and positive second sides respectively,
the derivative $M_{s,q}$ is
\[
\begin{aligned}
 U'&=U-t(1184r^2 U+4273ru V+E+(5/2)sY),\\
 V'&=V-t(4273ru U+19803u^2 V+F-21q Z),\\
 E'&=E-(517/2)t U,\qquad F'=F-(2090/3)t V,\\
 Y'&=Y-ts U,\qquad Z'=Z+tq V .
\end{aligned}                                                   \tag{2}
\]
Indeed the Gram entries in $t$ units are half the three
activation sums of products, with their respective ray
scalings. The transverse squared lengths are $517/2$ and
$2090/3$. The other two hidden coordinates do not feed
these six at first order by orthogonality to all mask
gradients. The matrices are uniformly invertible at the
fixed cap for sufficiently small step. Products act
chronologically with the first matrix on the right.

For a finite word and times $0\le i_1<\cdots<i_k$, let
$P_i$ be the product through the first $i$ steps, $P_0=I$.
A contact list means
\[
                    H P_{i_j} v=0\quad(1\le j\le k)            \tag{3}
\]
for a common nonzero vector $v$. The coefficients of both
the six-row minors of (3) and the determinant in (1)
are rational polynomials in $(t,r,u)$.

## 2. Passing actual contacts to the derivative

After a late reset normalize the actual six-vector by
$U+V$. The resulting vectors belong to a compact set by
the [individual scales](UNIFORM-TWO-BOUNDED-ROWS.md#3-two-individual-scales).
Both normalized readouts are bounded below by a positive
constant for this **one** trajectory, since the fixed
endpoint has positive overlap. Each full displacement is
$O(U+V)$ including the discarded coordinates. The update
on the six-vector is therefore (2) plus $O((U+V)^2)$
by Taylor expansion of the respective mask extension.
The one-step normalization ratios are bounded above and
away from zero. Mark a step exactly at the close approaches
counted in (1) of the quadratic approach theorem. At marks
the normalized first normal tends to zero.

Every finite block occurring arbitrarily late with common
signs and marks thus has a limiting trajectory of (2)
through that block, after taking a subsequence and dividing
by the initial $U+V$. Signs are weak at zeros. This gives
(3) on every marked index. Taking disjoint windows of
$\lceil 2k/h\rceil$ steps gives arbitrarily late windows
with at least $k$ marks by the density bound, and there
are only finitely many patterns for a fixed window. This
proves the first assertion.

For the second assertion it is convenient to have one
infinite weak trajectory with positive upper density of
exact zeros. Here is an elementary construction. Let $b_i$
be the zero-one marks. The partial sums of $b_i-h$ tend
to positive infinity. On each infinite tail choose an
index minimizing the partial sum **before** that index.
Every interval starting there has at least $h$ times its
length in marks. Take a sequence of such starts tending
to infinity. By compactness pass to a convergent initial
normalized vector and, by successive subsequences, constant
signs and marks on each finite prefix. The derivative
trajectory starting at this vector has both readouts
positive at every finite time by the ratio bounds.
It has exact first-normal zeros on a set of lower density
at least $h$. Nothing here assumes uniform positive
overlap over different trajectories.

## 3. A returning subspace in at most five reductions

Suppose at a set of times of upper density at least $d>0$
our infinite trajectory belongs to a linear subspace
$S\subset\ker H$. Initially $S=\ker H$ and $d=h$.
Set
\[
                D=\lceil 4 B/d\rceil,\qquad
                A_D=\sum_{i=B}^D 4^i .
\]
In arbitrarily long prefixes of length $n$, at least
$3dn/4$ times are in this set. For each such time look
$B$ visits later in the ordered list (so at least $B$
steps later). Discard the last $B$ visits. The sum of
the resulting gaps is at most $Bn$ by telescoping, so
at most $dn/4$ gaps exceed $D$. For arbitrarily large
$n$ at least $dn/4$ starting visits remain. There are
at most $A_D$ intervening mask words. One fixed word $w$
occurs this way on starting visits of upper density at
least $d/(4 A_D)$, by the finite pigeonhole principle.

The state at each such visit lies in
$S'=S\cap M_w^{-1}S$. If $S'=S$, invertibility gives
$M_w S=S$, and (1) follows. Otherwise replace $S$ by
$S'$ and $d$ by $d/(4 A_D)$ and repeat with just these
starting visits. Every new subspace contains a vector
with positive readouts. Thus its dimension cannot drop
below one. Starting at dimension five, at most five word
selections suffice, proving the second assertion. Iterating
the displayed bounds gives a finite, very large ceiling
on the length. It is not a practical enumeration method.

This argument also supplies a common invariant space for
all positive-density returns of the resulting visit set
if one chooses a subspace of **least dimension** visited
in $\ker H$ with positive upper density. Indeed any one
fixed returning word with positive upper density of starts
in that set would otherwise give the smaller intersection
just used. This last variant has no specified density for
the minimal space.

## 4. Exact tests and limits

For a concrete illustration put $W_1=(+1)$ and
$W_{2m}=(W_m,-W_m)$. Take any three successive signed
copies of $W_m$, with $m=2,4,8,16,32$, and any phase of
the period-three second sequence $(2/3,-1/3,-1/3)$.
The 120 descriptions include the word of
[the tuned example](MIXED-WEAK-RETURN.md). For every
one, the polynomial (1) is nonzero as a polynomial.
Also choose independently on each of five successive
blocks whether to complement all its first signs, and
impose (3) at the six block boundaries. The resulting
six-row determinant is a nonzero polynomial in each of
these 3,840 descriptions.

Indeed run `python -B verify_o8_contact_rank.py`.
The script evaluates at
$(t,r,u)=(10^{-6},1/8,1/16)$ modulo $1000000007$.
All rational denominators are units there, and elimination
gives six pivots in each case. This certifies nonvanishing
over the rationals. The constant-second-mask control has
deficient rank since a nonzero stationary combination of
$F,Z$ is invisible. The tested parameters are used for
an algebraic evaluation only. No physical realization of
these signs at those parameters is assumed.

Consequently these particular descriptions can occur
with the indicated exact constraints only on proper
algebraic subsets of the three-parameter space. This is
consistent with a specially tuned derivative return.
For other words one must check the rank conditions
separately. We have neither a proof that all relevant
polynomials are nonzero nor a result making algebraic
endpoint sets null for the original initial law. The
frequency condition and rank tests leave the general
mixed case open.

An independent AI review checked the derivative coefficients,
normalization, density selection and the exact rank replay.
