# A readout separates history 39 from the entire eight-product list

Use the real same-degree model and the complete [EIGHT-FLAGS](EIGHT-FLAGS.md)
classification. We work first over the complex numbers, with
centered monic outputs, at an ordinary point of every chart.
General means off a proper algebraic subset of *targets*.
The comparison is simultaneous over the finitely many normalized
flags above such a target. A flag records the consecutive spaces
of available polynomials, with a free final readout. Multiplication
by a nonzero scalar, choice of basis and exchange of factors do not
change a space.

Fix a geometric inverse $i$ of history 39, modulo the order of
the two marks and the exchanges of their respective inputs. Put
$u_i=H_{6,i}$, with $H$ the octic. Write $du_i$ for its derivative
with respect to the degree-56 target $N$. It is meaningful even
over a real point where the chosen inverse is not a real program.

**Theorem.** For every flag $j$ producing a general $N$ set
$U_j=W_j\cap\Pi_8$, where $W_j$ is its entire final space.
Then
$$
  du_i|_{U_j}=0 \quad\Longleftrightarrow\quad
               j\text{ comes from the unlabelled program }i.      \tag{1}
$$
This includes **all 32 dominant histories**, with no choice of a
distinguished chronological order for the two parallel products
in 39. More precisely, for 11 histories the quartic direction
changes the label. For every other competitor the centered octic
direction changes it. The statement holds for all competing
sheets of 39 as well.

Consequently $u_i$ cannot be algebraic over the data of another
flag **even with the target entries above degree eight supplied**.
All such information stays fixed on its low readout, whereas the
distinguished label moves. In particular no competitor can give
the same label identically by an arbitrary rational function of
these data. The conclusion also holds against a prescribed
finite family of algebraic rules by shrinking the ordinary set.

There is a version for a single genuine probe of each competitor
without differentiating any inverse. Section 5 uses it to put the
full eight-product list in the sending test of [ONE-LABEL](ONE-LABEL.md).
No assertion that the 31 other histories can be discarded for
**unlabelled** approximation follows from (1).

## 1. Four derivatives determine the octic direction

Here use either the unique dominant history at 44 or history 39
at 56. Use $k=4,5$ respectively. Let $Z$ denote an output,
$E=\langle 1,X,X^2,X^4\rangle$ and $V=E+\langle H,T\rangle$
with
$$
       T=HL,\quad L=X^4+dX^2+eX,\quad
       H=X^8+uX^6+vX^5+wX^3\bmod E .
$$
Use the actual representative with its three free lower entries
and zero constant for products. We write $[P]$ for the logarithmic
drops $2,3,5$. On this chart
$$
      [Z]=k[H]+(k-1)[L],\qquad [L]=(d,e,-de)                       \tag{2}
$$
by [READOUT-MOMENTS §1](READOUT-MOMENTS.md). On a regular inverse at a general target
all parameters on a chosen ordered lift are analytic functions
locally, and algebraic over the target field. Write $u$ for this
single scalar function. It is constant under addition of $E$.
Let $B$ be the four-space with basis $X^8,X^6,X^5,X^3$ and put
$H_*=X^8+uX^6+vX^5+wX^3$.

**Line test.** For $b\in B$ the simultaneous equations
$$
                [t^j]\,u(Z+t b)=0,\qquad 1\le j\le4               \tag{3}
$$
hold exactly on $\langle H_*\rangle$. Moreover the projective
solution on the plane of the first equation has a nonzero
infinitesimal tangent. Only set-theoretic uniqueness is asserted.

The first equation cuts a three-space $B_0$, since
$du(X^3)\ne0$ by [ONE-LABEL §2](ONE-LABEL.md). The octic line solves all
the equations by changing the free readout. There is also a
direction $b_0\in B_0$ independent of $H_*$ in the joint kernel
of $du,dv$. Indeed the dimension of that kernel in $B$ is
at least two and it contains $H_*$. By (2) we also have
$dH_*(b_0)=0$, since $d,e,w$ are functions of $u,v$ and the
three high entries. Differentiate
$$
                  u(Z+t H_*(Z))=u(Z)
$$
with respect to $Z$ along $b_0$. This gives
$du_{Z+tH_*}(b_0)=0$ as an identity in $t$. Thus every form
in (3) on $B_0$ vanishes at $H_*$ with derivative zero in
the $b_0$ direction.

Take the forms of degrees two, three, four on $B_0$, multiply
by all monomials to reach degree six and collect coefficients.
This gives $15+10+6=31$ rows on 28 columns. The value at $H_*$
and the derivative there in direction $b_0$ are independent
constraints on these rows. The rank is **26** by the exact
specialization in §6. Hence the rows span *every* sextic
satisfying those two constraints. In particular they contain
$\ell^2 L_0^4$ for each linear form $\ell$ killing $H_*$
and arbitrary linear $L_0$. No second projective point can
annihilate them all. This proves the line test.

**Sharp conditioning.** On compact subsets of the indicated
ordinary inverse charts, for unit $b\in B$,
$$
 \operatorname{dist}(b,\langle H_*\rangle)
          \le C\sqrt{\max_{1\le j\le4}|[t^j]\,u(Z+t b)|}.          \tag{4}
$$
Project first onto $B_0$ with cost bounded by a constant
times the first residual. The other residuals on the projected
vector stay bounded by a constant times the displayed maximum.
For small residual its norm is at least $1/2$. Evaluate the
sextics just obtained with $L_0$ a unit linear functional
attaining that norm, and $\ell$ running over unit forms
annihilating the octic. The coefficients used to express these
sextics in the rows are uniformly bounded by the nonzero singular
values on the compact set. This proves (4), with large residuals
handled by the unit bound. The exponent cannot be increased
even locally at one ordinary real program. Normalize $H_*+s b_0$
to unit length. All residuals are $O(s^2)$ and the distance is
of exact order $|s|$.

## 2. A product-space test for the final multiplier

Work at 56 in program $i$. Let $\mathcal D_i$ be the kernel
of the differential of the first eight parameters
$(d,e,H_6,H_5,H_4,H_3,H_2,H_1)$. By [POLAR-LIFT §1](POLAR-LIFT.md)
these parameters and the fourth space $V$ determine each other
rationally on the open guard $h\ne0$. Use the normalized
outer multiplier $D\in T+E+\mathbb R H$ of (5) of [INVERSE-JET](INVERSE-JET.md),
complexifying as needed. Then
$$
 \{B'\in\Pi_{24}: B'V\subseteq\mathcal D_i\}
                       =\langle1,D\rangle .                         \tag{5}
$$
Indeed adding a free final readout gives the first direction.
For $D V$ change the intermediate readout before multiplying
by $D$ and absorb a constant correction into the final readout.
Neither operation changes the fourth space. For the reverse
bound, evaluate the eight differential rows on each of
the six products of an unknown $B'$ with a basis element
of $V$. On the **entire** 25-column coefficient space the
resulting matrix has rank 23 by §6.

## 3. Comparison with every other history

The histories and their numbering are those of
[eight-flags-replay.txt](eight-flags-replay.txt). Three steps cut the list down
to the single possible coincidence.

**The quartic.** For each of
$$
              32,45,47,48,49,52,53,54,55,56,57
$$
the coefficient of $X^3$ in the centered monic target's
monic quartic register is generically nonzero, as checked
in §6. Hence $du_i$ does not kill this register, since
$du_i(X^4)=0$ and $du_i(X^3)\ne0$. In the other 21 histories
the third gate makes eight. Either the quartic already
excludes the flag, or the quartic slope vanishes. In the latter
case the eight is centered as well.

**The octic.** Take a competing flag in the second case with
reduced octic $H'_*$. Suppose $du_i(H'_*)=0$ identically over
some component of the joint inverse data dominating the target.
These data consist of the chosen 39 sheet and the competing
flag over the same $N$. Along $N+sH'_*$ keep the competing
flag fixed by varying its last readout and continue the 39
sheet locally. The derivative identity persists. Indeed we
can work outside the proper subsets of intersections and
ramification of the finite covers, where the continued pair
stays on that component. Equivalently one may pull the finite
cover back to a general point of the competing ordered raw
chart and make the readout variation there. The direction
$H'_*$ is unchanged on this variation. Thus the label $u_i$
is constant on the line near $N$, and §1 gives
$$
                            H'_* = H_* .
$$
This is now a generic identity on the joint component.

In particular, writing $(a,b,c)=[N]-5[H'_*]$, (2) requires
$$
                            4c+ab=0 .                              \tag{6}
$$
The 14 nonzero specializations in §6 rule out the identity for
$$
             17,18,22,23,24,25,28,29,30,31,37,43,44,46 .
$$

**The twelve and the last multiplication.** The seven remaining
histories all begin with degrees $2,4,8,12$. They all satisfy
$[N]=5[H']+4[L']$ with the actual first quartic multiplier
$L'=X^4+d'X^2+e'X$, using [PREFIX-56 §2](PREFIX-56.md) and the
[squared ending at 35](SQUARE-35.md). This also follows by
adding the logarithmic triples, since the centered corrections
at the fourth drop do not affect the three entries. Thus
$L'=L$ and the competing twelve can be chosen
$T'=(H_*+\Delta')L$ with $\Delta'\in E^+=\langle X^4,X^2,X\rangle$.
The competing readout changes by any multiple of $T'$.
Along this line $H_*$ stays fixed by the generic octic identity
just proved. Hence the first and second directional derivatives
of $(u_i,v_i)$ along $T'$ vanish. By the curvature test of
[INVERSE-JET §3](INVERSE-JET.md) there is a unique such $\Delta'$. Briefly,
the two first derivatives restrict it to a line and the two
quadratic equations there have independent linear and quadratic
coefficient vectors when expanded at the true point. Thus the
actual $V'=V$ on the whole generic component.

Now keep only the first seven gates of a competing program
fixed, with normalized terminal product $A'B'$ of degrees
as follows.
$$
 \begin{array}{c|rrrrrrr}
  \text{history}&35&36&38&39&40&41&42\\ \hline
  \deg A'&48&32&48&44&36&32&32\\
  \deg B'&8&24&8&12&20&24&24
 \end{array}
$$
Replace $A'$ by $A'+tP$ for any $P\in V'$. The old
readout need not change. Here we allow the **last** space
of the flag to change. This is an admissible variation of
the competing program. Its output remains centered and
monic since $\deg P+\deg B'\le36$. As the equality of
fourth spaces holds identically on the continued pair,
we obtain $B' V\subseteq\mathcal D_i$. Equation (5) excludes
every column of the table except 39. In that history, equality
of octics gives equality of $u$ and hence of the whole
unlabelled program by [INVERSE-JET](INVERSE-JET.md). Conversely its low
readout consists of $E$ and the octic, which are killed.
This proves (1).

In this argument a nonzero specialization within a competing
history excludes an identity on **any** dominating joint
component. Indeed the normalized raw chart for that history is
irreducible and accounts for all its general flags by [EIGHT-FLAGS §5](EIGHT-FLAGS.md).
One may introduce the free leading scale and translation and
center back. Its image closure in targets with flags is
irreducible, dominant and generically finite over the target
by [EIGHT-FLAGS §6](EIGHT-FLAGS.md). The projections of a dominating joint
component to each factor must therefore be dominant.
After removing proper algebraic subsets of the targets all
the conclusions hold simultaneously. Algebraicity over the
data stated after (1) would force constancy under each
variation with those data fixed, proving the field assertion.

## 4. Testing a whole flag without identifying its history

The result has a version using the entire real image, including
all competing readouts. At an ordinary real $N$ let $\lambda$
be a real label of a geometric 39 inverse. This does not
require either input pair to descend to the reals.
Let $q$ be the monic quartic reduced modulo $\Pi_2$ of
any true program above $N$. When the quartic is centered take
$r$ to be its reduced octic $H'_*$. Otherwise use $r=q$.

Continue the geometric labels over a neighborhood of $N$.
For every sufficiently small $s\ne0$, the two lists of
geometric 39 values at $N$ and $N+sr$ share $\lambda$
if and only if the chosen true program corresponds to
that 39 inverse. In the forward direction all the other
labels stay separated from $\lambda$ by continuity. The
branch at $\lambda$ has nonzero derivative in the stated
direction for any competing program. In the reverse
direction use the exact free readout. Thus, for example, at
an ordinary $N$ with no true 39 program but a genuine program
of another history, **each** genuine program supplies a line
of true outputs along which **all** geometric 39 labels move
to first order.

Uniformly on compact ordinary sets, a competing program
gives a displacement in the nearest geometric label to
$\lambda$ bounded below by $c|s|$ for sufficiently small
$|s|$, for some $c>0$. Use the finite local continuations,
the nonzero derivatives and a uniform second derivative
bound. This concerns the prescribed displacement of the
target, not its distance to the full union.

## 5. The full sending list at 56

Choose any finite set of algebraic labels of each alternative
flag defined on a general open set using only its spaces
and the target above row eight. For example the quartic slope
for the first group and the sixth coefficient of the octic
for the second suffice. Keep $u$ itself on history 39.
Use the union of the true labelled graphs of **all 32** families.
Do not distinguish copies carrying the same value.

In the incidence of [DOUBLE-C-TRANSFER](DOUBLE-C-TRANSFER.md) pair $N(t)$ with
$Y(s)$ for an independently variable time $s$. At general
incident data the only common geometric value remains the
original $u$. For a hypothetical matching pair, varying $s$
with $N(t)$ fixed forces the primary 44 sheet by the $G^2$
test of [ONE-LABEL §2](ONE-LABEL.md). Consequently the matching value at
56 is $u_i$ for the primary 39 sheet. By (1) it cannot
be supplied by any other program.

As a result the pair penalty in (2)–(4) of [ONE-LABEL §4](ONE-LABEL.md) may
use the 44 list and the **whole** 56 list for these probes.
One may use the same construction for two different times at
56 provided one probe is restricted to 39. In this version
vary the time of that probe and use the $DG^2$ test.
Only cross-list separations from the unique common pair are
needed for the radius, so duplicate values confined to a single
list do not matter. Take the minimum separation over the other
cross pairs and the speed bound on each label cover separately.
Taking the closure of all ordinary labelled responses still
permits unbounded programs. At ordinary probes the finite
normalized flag covers suffice, exactly as in ONE-LABEL.

The proof with a 44 probe does not require selecting the same
inverse at two output degrees. All true alternatives at 56
compete. It does require testing a **common value**. In fact
the wrong-sign open sets of [DOUBLE-C-TRANSFER §5](DOUBLE-C-TRANSFER.md) remain
counterexamples to deletion of this requirement even for the
enlarged lists. This does not rule out a new presentation or
prove failure of any comparison of the full scalar errors.

## 6. Reproduction

[Label separation](label_separation_56.py) uses the polynomial
maps of [inverse_jet.py](inverse_jet.py) in 43 and 55 variables. The arithmetic
is in the prime field of order 1009. A nonzero minor proves
generic nonvanishing in characteristic zero because only
integer polynomials and inversions with nonzero reductions
enter the test. Use the parameter recurrence of INVERSE-JET
with seed one. The target rows are in ascending degree order.
Let $R$ be the inverse Jacobian at this specialization.
For (3) choose the basis of $B_0$ consisting of $H_*$ and
$$
 X^j-\frac{du(X^j)}{du(X^3)} X^3,\qquad j=6,5 .
$$
One can use $H$ in place of $H_*$ since the omitted entries
are free.

For a trial direction start the inverse series with $z$ and
$Rb$. Given the coefficients through order $j-1$, take the
order-$j$ coefficient after evaluating the truncated series
in the forward polynomial map, then multiply it by $-R$.
The maps have total degree at most 11, so $11(j-1)+1$ values
suffice here. Use the two-variable grid of nonnegative integer
pairs of sum at most four for the free coordinates of the
direction, keeping the first basis coefficient one. These
values determine all the forms by interpolation and homogenization.
The last-rank test uses the first eight rows of $R$ directly.

For the competing histories evaluate the full ordered charts of
[EIGHT-FLAGS §5](EIGHT-FLAGS.md) with seed 42 reset to 271 at the fifth gate.
After centering the output and the old registers together, first
test the quartic slope and then (6). A zero at a sample is used
only to **keep** a history. The remaining seven cases were
treated symbolically in §3. The quartic slope claim for the
other histories also follows from [PREFIX-56 §1](PREFIX-56.md), since
$N_{55}=14\nu_4$ before centering.

The independent check [scalar_jet39.py](scalar_jet39.py) works with simultaneous
three-variable formal series truncated after total order four,
without the interpolation and chart routines. It repeats the
56 rank tests and the second-order twelve check. The additional
[scalar_sieve39.py](scalar_sieve39.py) uses direct integer polynomial convolution
modulo 1009 with successive elimination of the high rows at
a cancellation. See [label-separation-56-replay.txt](label-separation-56-replay.txt). The scripts
need Python with assertions enabled. The first also uses NumPy
and python-flint. These are proofs of rank by exact specialization,
not approximate inverse counts or a real density test.
