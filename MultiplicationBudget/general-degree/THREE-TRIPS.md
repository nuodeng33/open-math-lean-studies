# At most three trips to a regular output

This is a finite constructive consequence of [the gap argument](GAP-RIGIDITY.md).
It holds **without any assumption** on the existence of a gap, or
that a single test map preserves anything about programs. The
consequence in §4 is an estimate for the full worst errors.

Work on monic polynomials in binomial coordinates at each degree
$a$, so $P=\sum_{j=0}^a\binom aj x_j X^{a-j}$ and $x_0=1$.
Use the free changes $T_bP=P(X+b)$ and
$\delta_sP=s^aP(X/s)$ for any nonzero real $s$. A normalized
map is any real affine map of monic coefficient vectors, between
the indicated degrees, with
$$
    y_1=x_1,\qquad y_2=x_2+h,\qquad y_3=x_3+3h x_1                 \tag{1}
$$
for some fixed real $h$. We use its linear extension to the full
coefficient space, with constants multiplied by $x_0$.
A regular output in this note has an actual real program on a
full-rank chart with an open image in the full coefficient space.

**Theorem.** Fix $n=44$ or $56$. Take *any* two normalized maps
$A$ from 32 to $n$ and $D$ from $n$ back to 32. Start at any
monic real polynomial of degree 32 whose centered entries $x_2,x_3$
are nonzero. Allow arbitrary free changes before the first map,
between maps, and at the end. There is a path to a regular output
of one of the two budgets of one of the following forms.

* One application of $A$, also allowing a freely chosen centered
  quartic readout at the start.
* At most three trips in the order $A,D$, using only $T,\delta$
  in addition to those maps. The number of trips is between one
  and three. The endpoint has a regular six-product program.

The first option is reserved for $A(\Pi_4)\not\subset\Pi_4$.
The centered quartic adjustment is allowed on every dominant
six-product chart. We account separately for the other histories
in §4. In particular these are paths in **coefficient spaces**.
We are not claiming that one can pull the program at the endpoint
back through an arbitrary coefficient map in the same budget.
This distinction matters even at an arbitrarily small number of steps.

## 1. A finite version of the cubic obstruction

Let $C$ be any normalized map from 32 to itself.
Take a fixed centered monic input $y$ with $y_2y_3\ne0$.
If no word of length one, two or three in $C$, allowing free
changes as above, gives a regular output, then, through row 29,
$$
             (C x)_j=\sum_{\substack{d\le j\\d\text{ even}}}
                          \binom jd p_d x_{j-d},\qquad p_0=1.     \tag{2}
$$
In particular the coefficient from $X^3$ to $X^3$ is one.

Here is the length count, since the full semigroup in
GAP-RIGIDITY could contain arbitrarily long words. Use its
notations $P_j^B(b)=(T_{-b} B T_b)_{j0}$ and the matrix identity
(6) there. Start with **only** affine conjugates of $C$.
Find the first odd indices $j_0,j_2\ge5$ of nonvanishing in
columns zero and two on this class, among rows through 29.
If both are absent, the column-two formula
$B^{[b]}_{j,2}=j(P_{j-1}^B)'(b)$ for odd $j$ shows that all
the even $P_h$ through 28 are constant. This gives (2).

Otherwise the two endpoint dilations of GAP-RIGIDITY §2 use
the given $y$ with its two nonzero entries. If only one of
$3/(j_0-3)$ and $1/(j_2-3)$ is present or maximizes strictly,
the resulting directional limit lies in one of the verified
regular neighborhoods. All sufficiently small **nonzero**
scales work. The remaining possibility is
$$
                   j_0=3l,\qquad j_2=l+2,\qquad l=3,5,7,9 .
$$
Put $i=l+1$. On each one-letter conjugate, all rows strictly
before $i$ are already even convolutions as in (2), by the same
formula (6). In particular none of those rows reads a later
entry. Their products preserve this property. Thus the first
odd position of column two in the tested range cannot be earlier
than $i+1$ in any word. A pure odd entry earlier than $3l$ in
column zero of a two- or three-letter word would now give a
strictly larger exponent and a regular output by that word.
So all such entries vanish.

Set $Z(B)=B_{3l,0}$ and $D_0(B)=B_{i+1,2}$.
The same endpoint dilations and (3) of GAP-RIGIDITY give
$$
                     |Z(B)|\asymp |D_0(B)|^3                     \tag{3}
$$
uniformly over the words in the three allowed lengths, with the
fixed $y$. Indeed if a ratio degenerates choose the scale separately
for each word to normalize the dominant entry and then make the
remaining errors tend to zero. This uses no further letter.
The comparison is also valid at zero, where either entry forces
both to vanish.

The calculation of $D_0(BC)=D_0(B)+D_0(C)$ only uses words of
length at most three when adjoining one letter on the right.
More explicitly, for a left block of length one or two and
a one-letter conjugate $C'$ compare the powers of $s$ in
$(B\delta_s C'\delta_s^{-1})_{i+1,0}=0$. This gives
$B_{i+1,h}=0$ whenever a one-letter pure image has nonzero
coordinate $h$. Taking $h=i$ is possible because the one-letter
witness in column two makes some $P_i$ nonconstant. Applying
the same conclusion to all translates of $B$ gives
$\deg P_i^B\le i-2$ as in GAP-RIGIDITY §3. For even
$4\le k<i$, the only potentially nonzero entry $C'_{k2}$
requires $C'_{k-2,0}\ne0$. The vanishing just proved at $k-2$
and its translates then kill $B_{i+1,k}$. The diagonal terms
of the product give exactly the two summands of additivity.
Thus this step needs the bound for a two-letter left block,
never a three-letter left block.

Choose a one-letter conjugate $B$ with $D_0(B)=1$. The products
$B_s B_t B_u$, with subscripts denoting dilation conjugation,
have $D_0=s^l+t^l+u^l$. Their $Z$ must be a nonzero constant
times $(s^l+t^l+u^l)^3$ by (3) and the polynomial argument of
GAP-RIGIDITY §4. But the $s^{2l}u^l$ term is absent, since
$B_{l,0}=0$. The tie is impossible. This proves (2).
No iterated exponential limit or compactness of a family of
circuit weights is used in this length bound.

## 2. Applying the bound

Suppose $A(\Pi_4)\subseteq\Pi_4$. Choose $s>0$ and use
$$
                  C_s=\delta_{1/s}^{32}D\delta_s^n A.
$$
The superscripts indicate degrees. These are normalized, because
the leading block is preserved by composing (1) and conjugating
with a common dilation. The cubic-to-cubic coefficient of $C_s$
is a linear combination of $s^{n-j-29}$ for $0\le j\le4$.
All these powers are positive. Choose any sufficiently small
positive $s$, fixed independently of $y$, so this coefficient
is different from one. The finite bound supplies the second
alternative. The same $s$ can be used on every trip.

Otherwise choose $b$ with $A((X+b)^4)$ of degree at least five.
This is possible by spanning. The first three drops and leading
entry of this direction are zero, by (1). Thus the entire line
$$
                    A\big(T_b(y+tX^4)\big)
$$
has fixed center, with a nonzero active direction. Its two tails
are regular by [ALL-LINES](ALL-LINES.md). This proves the first
alternative with no condition on $D$.

## 3. A comparison with a uniform defect

Measure all distances $e_a$ in the original full coefficient
Euclidean spaces to the full real cone $K_a$, as in
[WORST-ERROR](WORST-ERROR.md). Define $\mathcal E_a$ to be their
unit-sphere maxima. For a fixed $L\ge0$ and a linear map
$G$ between the two spaces put
$$
 \eta(G)=\max_{\|p\|=1}\big(e_{\rm source}(p)
                      -L e_{\rm destination}(Gp)\big)_+,
 \qquad \eta=\max(\eta(A),\eta(D)).
$$
This is the additive defect of an attempted pair of pointwise
estimates. There are constants $C<\infty,\ \theta>0$ determined
by $A,D,L$, the verified regular regions and the lower-dimensional
exceptional histories, such that
$$
      \boxed{\displaystyle
      \eta\le\max(\mathcal E_{32},\mathcal E_n)
                                       \le C\eta^\theta .}       \tag{4}
$$
In particular if either gap exists, then **every** such pair,
at any prescribed finite comparison factor, has a quantitatively
positive defect. The constants are obtained from an independent
family of finite chains below. They are not chosen by dividing
the unknown errors. The defects need not vanish. This is not
one of the three conjectured inequalities between the errors.

## 4. Proof, including thin histories

Use the full sphere of degree-32 coefficient vectors. For a test
with nonzero leading term make it monic by output scaling and
center it. This is a free invertible linear operation for the
chosen vector. The tests with $y_2y_3\ne0$ after this change
are dense. The paths of §2 use at most six arrows and a bounded
number of invertible free operations independent of the target
or of $A,D$. For definiteness combine consecutive input affine
changes and output scalings into a single linear operation.
There are then at most seven such operations in addition to the
arrows, or at most four in the one-arrow case with a quartic shear.

For the second alternative, all free operations preserve the full
cones in both directions. If every free operation and its inverse
have norm at most $R\ge2$, use homogeneity at each arrow and the
inverse norm bound at each free operation. Starting from zero
endpoint error gives
$$
                        e_{32}(p)\le C_1 R^{20}\eta .               \tag{5}
$$
Indeed the norms of intermediate vectors grow by at most $R^7$
times a fixed bound from at most six arrows, and reverse
propagation of an additive error costs at most another $R^7$
times $\max(1,L)^6$.

For the first alternative the shear on centered data is realized
by the invertible linear operation
$$
                 S_t= I + t(4!/32!)\partial_X^{28} .
$$
It and its inverse preserve the three dominant closures together.
To see this use the centered quartic and degree-drop argument in
[GAP-RIGIDITY](GAP-RIGIDITY.md). Let $U$ be the union of the
remaining closed images at 32, a nowhere dense semialgebraic set.
Only use witnesses for which $z$, the vector **just before**
applying $A$, has distance at least $1/R$ from $U$.
One can use $U\cup\{0\}$ to avoid any empty-set convention.
Such tests for some finite $R$ are dense. Indeed for every
eligible starting vector there is a fixed invertible composite
$T$ of the free operations and the shear for which $ATp$ is
regular on an open neighborhood. On this neighborhood keep the
actual linear $T$ fixed, without recentering nearby inputs.
Avoiding $U$ then deletes only a nowhere dense set. The full
regular region is open, so nearby outputs still have true programs.
When using this observation allow the intermediate polynomials
of the chain to have arbitrary nonzero leading coefficients.

Now $e_{32}(z)\le\eta\|z\|$ with $\|z\|\le R^4$.
If $\eta R^4<1/R$ a closest point is in a dominant closure,
so the inverse of $T$ gives $e_{32}(p)\le R^8\eta$.
If $\eta R^4\ge1/R$ the unit bound suffices in (5).
In particular no uniform bound on program parameters or
replacement of a full positive error by a dominant-list error
was used.

Finally let $S_R$ consist of all starting unit vectors admitting
the applicable chains above with these bounds, using only
the regular regions supplied by the axis and angular proofs
as endpoints. For the latter use the **open** boxes of
[GAP-RIGIDITY §6](GAP-RIGIDITY.md) in ordinary ambient coordinates
after the specified reversible normalizations. The sets are
semialgebraic by the finite length and grow with $R$. Their
union is dense by the preceding paragraphs. Hence
$$
                         g(R)=\sup_{\|p\|=1}\operatorname{dist}(p,S_R)
                              \longrightarrow0 .
$$
The limit follows from a finite net and monotonicity. The
function is semialgebraic for large $R$. As in
[the power bound](../../StructureCompetition/MOMENT-COMPARISON.md)
its graph satisfies a nonzero polynomial relation. Use $1/R$
as the independent variable and remove any common power of
$1/R$ from that relation. At zero the remaining polynomial
in the dependent variable is nonzero and vanishes at zero.
If its order there is $a\ge1$, then $g(R)^a\le C_2/R$ for
large $R$, by subtracting the limiting polynomial and bounding
the other coefficients. This argument includes $g$ eventually zero.

By (5) and the Lipschitz bound for distance,
$\mathcal E_{32}\le C_1 R^{20}\eta+C_3 R^{-1/a}$.
For small positive $\eta$ choose $R=\eta^{-a/(20a+1)}$.
Use a limit for zero and the fixed large-$R$ threshold for
larger $\eta$. Finally
$\mathcal E_n\le\eta+L\|D\|\mathcal E_{32}$ directly.
The left inequality in (4) holds by definition. This proves
(4) with $\theta=1/(20a+1)$. The argument requires no
continuity in the choice of the arrows along a path beyond their
given linear actions.
