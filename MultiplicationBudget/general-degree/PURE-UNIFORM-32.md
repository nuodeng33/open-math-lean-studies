# One set of exceptional directions for all centered real quartic powers

This is a six-product theorem in ordinary degree 32. There are no
bounds on the coefficients of the quartic. Write
$$
 E=\langle1,X,X^2,X^4\rangle,\qquad
 I=\{3,5,6,\ldots,30\},\qquad J=\{3,7,11,15,19,23,27\}.
$$
For $z\in[-1,1]^7$ in the indicated order and
$w\in[-1,1]^{20}$ on $I\setminus J$ put
$$
       D(z,w)=\sum_{i\in J}z_iX^i+\sum_{i\in I\setminus J}w_iX^i .
$$
In particular $|I|=27$. A regular program here means a real
six-product program giving a local analytic section in all
33 coefficients at its exact output. No uniform bound on the
program weights is required.

**Theorem.** There are a nonzero polynomial $H$ in seven variables
and constants $C,\beta,r_0>0$ such that
$$
 0<|r|<r_0,\qquad |H(z)|> C |r|^\beta
 \quad\Longrightarrow\quad
 (X^4+aX^2+bX+c)^8+rD(z,w)+e
 \text{ has a regular program} .                                \tag{1}
$$
The implication holds **simultaneously** for every
$(a,b,c)\in\mathbb R^3$, every $w$ in the box and every $e\in E$.
The choice of program can depend on all this data.
The exponent and constants are existential.

Here is a consequence with the quantifiers made explicit. For a
given $r$, collect a vector $z$ into the bad set if *some*
quartic, *some* other twenty entries, and *some* free readout fail
to have a regular program. The seven-dimensional measure of this
union of exceptions is $O(|r|^\gamma)$ for some $\gamma>0$.
Moreover, there is a single rational direction $v$ in the
seven-dimensional space such that on **every** parallel line the
bad set is covered by a bounded number of intervals of total
length $O(|r|^\gamma)$. All these bounds remain valid if one takes
the union over perturbation sizes $0<|r'|\le |r|$.

Consequently any point of an ordinary centered monic box of radius
$r$ around any $Q^8+E$ can be made regularly attainable by an
adjustment of order $O(r^{1+\gamma})$ along one fixed polynomial
$\sum_{i\in J}v_iX^i$. Every other coefficient can be kept **exactly**
as given. This estimate allows nonzero errors at fixed radius.

## 1. A compactness argument with a moving center

Take $Q=X^4+aX^2+bX+c$ and
$\rho=\max(|a|^{1/2},|b|^{1/3},|c|^{1/4})$. It suffices to
set $e=0$ in the program constructions. Both the B chart of
[the physical power theorem](PURE-CENTER-32.md) and the A chart
of [the negative branch](NEGATIVE-A-32.md) have the four free
readouts in centered coordinates. The nearby program for a general
uncentered input is obtained by first normalizing and centering
that input. One adds the required four linear coordinates before
undoing this normalization.

For $|r|<2^{-256}$ the [explicit B radius](PURE-RADIUS-32.md)
already gives all targets with $\rho\ge1$. For $0<\rho<1$
it gives every target with $|r|\le 2^{-256}\rho^{29}$.
It follows that in any sequence of failures with $r\to0$,
$$
                    \rho\le(2^{256}|r|)^{1/29}\longrightarrow0.   \tag{2}
$$

In the algebra $U^4=0$ consider the A equations for
$$
 Z^8+U^3(3Z^6+p Z^5+m Z^4+w_3 Z^3+w_2 Z^2+w_1 Z+w_0).
$$
By [the simple-root result, §§3–7](NEGATIVE-A-32.md), outside a
proper algebraic subset of the six labels there is a simple
solution with all the required strict guards. Here the scale is
one of the unknowns in the seven-row test. Take a nonzero polynomial
vanishing on that exceptional set. Substitute
$$
 (p,m,w_3,w_2,w_1,w_0)=
      3(z_{23},z_{19},z_{15},z_{11},z_7,z_3)/z_{27},
$$
clear denominators and multiply by $z_{27}$. Call the resulting
polynomial $H$. The ratios vary freely, so $H$ is nonzero. We can
and do use a homogeneous $H$ of positive degree $d$.

Suppose in (2) that $z\to z_*$ and $H(z_*)\ne0$. Expand $D$ in
the basis $Q^iX^j$, $0\le j<4$. This triangular change is
polynomial in $a,b,c$ and equals the identity at the limiting
quartic $X^4$. Hence the cubic-layer entries $D_i$ on $Q^iX^3$
tend to $(z_*)_{4i+3}$ for $0\le i\le6$, uniformly in the other
twenty entries. For small $r$ use $Z=Q$ and the signed real root
$\epsilon^3=rD_6/3$ with $U=\epsilon X$. The identity
$$
             U^4=\epsilon^4(Z-c)-a\epsilon^2 U^2-b\epsilon^3 U
$$
shows convergence to the required table. The changes to the
lower layers are $O(|r|),O(|r|^{2/3}),O(|r|^{1/3})$. The cubic
layer tends to the displayed six-label expression. Since the
top cubic slot 31 is zero, matching drops two and three as in
[§1 of the A construction](NEGATIVE-A-32.md) changes the limiting
data by zero. The simple solution therefore gives a regular exact
program for all sufficiently late terms. This contradicts failure.

## 2. Uniform power and length estimates

For clarity one can use the union of just two open sets of
centered outputs. Use those with a simple solution of the guarded
A equations in that construction (allowing any real frame and
positive adjustable scale as there), or of the physical B chart
with nonsingular active derivative and nonzero pivot. All the
conditions are semialgebraic. The frame changes involve polynomial
operations, divisions with nonzero denominators and real roots
with specified signs. Simple solutions persist with the same
guards. Restoring the four readouts and normalizing give regular
programs in full coefficient space.

For $0<r<2^{-256}$ let $\psi(r)$ be the supremum of $|H(z)|$
over failures of both sufficient tests at perturbation sizes
$0<|r'|\le r$. Use zero for an empty set. This is semialgebraic
by projection and by expressing a bounded supremum with real
quantifiers. The proof of (2) and the subsequent argument applied
to convergent subsequences of $z$ give $\psi(r)\to0$. A nonzero
polynomial $F(r,\psi(r))$ vanishes on this graph, since a
quantifier-free description of a graph with empty interior must
at every point have at least one vanishing nontrivial polynomial
test. Divide out common powers of $r$. Then $F(0,t)$ is nonzero
as a polynomial and vanishes at zero, say to order $l\ge1$.
Thus for small $r$
$$
             \psi(r)^l\lesssim |F(0,\psi(r))|\lesssim r.
$$
This proves (1) with $\beta=1/l$.

Choose a rational $v$ with $H(v)\ne0$. On every line $z=z_0+tv$
the leading coefficient in $t$ is $H(v)$. At a point where the
absolute value is at most $Cr^\beta$, one of the $d$ complex
roots is at distance at most $(Cr^\beta/|H(v)|)^{1/d}$. The
real parts of the roots give $d$ intervals of this radius.
This proves the uniform length estimate and, by integration over a
bounded projection of the cube, the volume estimate with
$\gamma=\beta/d$. For the adjustment statement first use a box
of radius $2r$, so each starting point lies in its half-sized
box. A segment longer than the total interval bound contains an
admissible choice. Restoring the scale gives $O(r^{1+\gamma})$.

In fact, fix $L>2(C/|H(v)|)^{1/d}$ and put $R=2r$. The same
finite list of $d+1$ corrections
$$
        j L R^{1+\gamma}\sum_{i\in J} v_i X^i,\qquad 0\le j\le d ,
$$
works for every radius-$r$ box in the statement, for sufficiently
small $r$. All the corrected points lie in the enlarged box.
Each bad interval on the line can contain at most one of these
choices in the enlarged direction coordinates. For a fixed
seven-coordinate direction, at least one index works simultaneously
for all quartics, the other twenty entries and the four readouts.
Equivalently, maximizing the absolute polynomial test at the $d+1$
candidate directions is sufficient. This finite-choice assertion
is existential, with no degree or size optimization of $H$.

This controls the joint projection onto **seven** coefficients,
using both A and B. Projecting all the way to the scalar cubic
coefficient while allowing every other coefficient to vary is a
different test. See [the exact moving-line reduction](PURE-MOVING-32.md).
Neither assertion proves that every target is in the closure.
