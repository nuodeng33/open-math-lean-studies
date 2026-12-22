# A two-output obstruction and a factor-distance comparison at 44

Let $V=E+\langle H,T\rangle$ with $E=\langle1,X,X^2,X^4\rangle$,
$T=HL$, $L=X^4+dX^2+eX$. The centered monic octic $H$ has constant
zero, $u=H_6,v=H_5,w=H_3$ and $h=w-ue-vd+2de$.
Write $F,G\in V^2$ for centered monic polynomials of degrees 24 and
20, with $V^2$ the linear span of products. In particular
$$
       [F]=2[H]+2[L],\qquad [G]=2[H]+[L]
$$
for the three [logarithmic drops](HEAD-RECOVERY.md) $2,3,5$. Let $W=V+\langle F,G\rangle$.
For a pair of polynomials let $\rho_{24}$ denote the infimum, over
six-product programs, of the larger of the two distances to the
**same** readout space intersected with $\Pi_{24}$. No degree
bound is placed on intermediate products. Both approximating
readouts must have degree at most 24 before taking a limit.

**Result.** Throughout the certified branch of [ONE-DIRECTION](ONE-DIRECTION.md), any
two members of $W$ independent modulo $V$ have strictly positive
$\rho_{24}$. Thus it is unnecessary to demand the other six members
of a basis of $W$. Sections 1–4 give a proof. Sections 5–6 compare
the intrinsic two-output distance to the **single** degree-44
program problem when the weak factorization is varied. There is
an exact penalty formula for the closed dominant chart, a one-sided
bound using only exact weak factorizations, and equivalence for
vanishing worst error. No failure of density at either budget follows
from the obstruction for a single factorization. For the individual
attainability of every linear combination and simultaneous retention
of the high parts see [PENCIL-SELECTION](PENCIL-SELECTION.md).

**Important point in the degree argument.** A monic quartic in the
second space can use independent $X^2,X$ inputs. A $20+4$ product
therefore does not force $d=0$. Nor does a $16+4$ product have
logarithmic triple twice that of the earlier octic. The tests below
replace these two potential shortcuts. There is also a mixed
$16,20,24$ case in which the degree-20 operand can shift by the
sixteen before multiplication. It needs more than a test of the
first negative entries of $F/G$.

## 1. Which programs can approximate both vectors?

By a fixed real invertible change of the two outputs the targets
can be written
$$
                     F+v_1,\qquad G+v_2,\qquad v_i\in V .
$$
Use this normalization throughout. At every sufficiently close
pair of readouts the projection to rows $24,20$ has rank two.
No product among the first four has degree above 16. Consequently
the last two products project to two independent vectors modulo
$\Pi_{16}$. Both products actually have degree at most 24:
the two given readouts have an invertible matrix of coefficients
on them, and neither contains a term above 24. At least one of the
products has degree 24.

Let $p$ be the largest degree available after four products and
$a$ the largest after three. Necessarily $p\ge9$, so $a\ge5$,
the maximum after two products is three or four, and each of the first four
products strictly increases the maximum. The possible $a$ are
$5,6,8$. Adding two available degrees in the fourth product gives
$$
                          p\in\{9,10,12,16\}.
$$
In particular $p=11$ cannot occur, since the eight requires a
quartic second product, which precludes an independent cubic.

The fifth product is above 16. If it is below 24, the sixth has
degree 24, and the fifth degree must be at least 20 by the
two-row rank. The only resulting possibilities are
$20=10+10,12+8,16+4$. If the fifth has degree 24, the sixth
cannot use it in an effective product. The only possibilities
for the second high direction are a product of degree 20, or a
difference of two products of degree 24. In fact for $p=12$ a
repeated product of two twelves cancels to at most $12+a$,
and for $p=16$ two products of degree $16+8$ cancel to at most
$16+4$. The rank requires degree 20 in each surviving case.
Thus in the entire problem the high pivots are exactly $24,20$,
and when $p=12$ the third product must have degree eight.

Subtract a multiple of the first output from the second to kill
row 24, normalize their leading entries, and write $F',G'$ for
the resulting monic pair of degrees 24 and 20. Translate to center
$F'$. All these operations on approximating pairs converge to the
identity at the prescribed pair. For $p=12,16$ the translation
centers the quartic of the second space too. Indeed if the quartic
has cubic coefficient $\tau$, the eight has next coefficient
$2\tau$, the twelve or sixteen has $3\tau$ or $4\tau$, and both
high directions have next entries $5\tau,6\tau$. In the case
of a difference of two like products the twenty is the twelve
times an octic plus terms of degree at most 16, or the sixteen
times a quartic plus terms of degree at most 16. These also
give the asserted next entry. For $p=10$ we need no assertion
about the center.

## 2. The competing degree patterns

For the limiting pair use
$$
 R=F/G=L+c+A X^{-2}+B X^{-3}+C X^{-4}
                 +D X^{-5}+I X^{-6}+J X^{-7}+O(X^{-8}).
$$
The missing $-1$ follows from $[F]-[G]=[L]$. Use the same notation
for a centered pair in an admissible competing pattern where the
same missing coefficient is automatic. We require
$$
          h\ne0,\qquad A B\ne0,\qquad 2w+h-uv\ne0 .               \tag{1}
$$
The $A,B$ are unchanged on replacing $F,G$ by $F+v_1,G+v_2$.

If the sixth product uses degree 20 with a quartic, and $p\le12$,
then $F'-G'D_4$ has degree at most $p+4\le16$ for a monic
quartic $D_4$. A possible readout on $G'$ is absorbed in its
constant. Thus the Laurent coefficient $A$ must vanish, also at
the limit.

Suppose $p=16$ and the 24 uses the sixteen and the eight.
With $H'$ the centered eighth-degree register and $Q$ some monic
centered quartic, one necessarily has
$$
               [F']=3[H'],\qquad [G']=2[H']+[Q].
$$
Indeed the sixteen is a product of two octics with the same
triple. In the repeated case the difference after factoring the
sixteen has a quartic as second factor, up to a centered correction
of degree at most 16. This proves the same identities for either
order and also for any addition of the twenty to the twenty-four.
The centered corrections four rows down have zero next slot.
Hence in the limit $[Q]=[G]-2[F]/3=(2[H]-[L])/3$. For a quartic
the third coordinate of its triple is minus the product of the
first two. Substitution gives
$$
           3(2(w-uv)+de)+(2u-d)(2v-e)=2(2w+h-uv)=0.
$$
This contradicts (1).

## 3. A sixteen followed by $16+4$ and then $20+4$

In this case write $S$ for the monic sixteen. The two readouts
satisfy
$$
 \begin{split}
       G'&=S(Q+s)+O(X^{12}),\\
       F'&=G'(L+c')+S(\gamma L+b')+O(X^{12}),
                 \qquad Q=X^4+\alpha X^2+\beta X .
 \end{split}                                                       \tag{2}
$$
Here $L$ is the monic quartic with constant removed determined by
the polynomial part of $F'/G'$, converging to the previously fixed
$L$. The constant of each quartic is absorbed in the indicated
scalar. The errors arise from multiplying an octic or lower
readout by a quartic, with the terms on $S,G'$ displayed separately.
In particular $\gamma$ is unrestricted, since the twenty can shift
by the sixteen in its use as an operand.

For the following formulas first use the data of the approximating
pair. The quotient $F'/G'$ has its $-1$ entry zero since the
correction to a polynomial in (2) is centered of degree at most zero.
Multiply its negative part by $Q+s$. Up to terms of degree at most
$-4$ one gets $\gamma(L-Q)$ plus a constant. Thus
$$
   A=\gamma(d-\alpha),\quad B=\gamma(e-\beta),\quad
   D+\alpha B+\beta A=0,
$$
$$
    I+\alpha C+\beta B+sA=0,\qquad J+\alpha D+\beta C+sB=0.          \tag{3}
$$
Since $AB\ne0$ these determine
$$
      \alpha=d-\frac{D+dB+eA}{2B},\qquad
      \beta =e-\frac{D+dB+eA}{2A}.                                 \tag{4}
$$
No lower bound on $|\gamma|$ is used in taking a limit.

There is a second restriction on $s$. The sixteen is the product of
two shifted copies of the earlier octic, up to an old readout.
Its deviation from the square of their mean has degree at most
eight and zero seventh row. Consequently
$\operatorname{res}\sqrt{S}=0$. The same holds on replacing
$S$ by $G'/(Q+s)$, since the correction has degree at most
eight and zero seventh row. Therefore
$$
    k+s m=0,\qquad k=\operatorname{res}\sqrt{G'/Q},\qquad
             m=-\tfrac12\operatorname{res}\big(\sqrt{G'/Q}/Q\big).
                                                                    \tag{5}
$$
This is exact: the second correction from $s$ starts at degree zero
and has zero next entry.

Equations (3),(5) force the determinant of the three columns
$$
 \begin{pmatrix} A\\B\\m\end{pmatrix},\qquad
 \begin{pmatrix}u-d-\alpha\\v-e-\beta\\0\end{pmatrix},\qquad
 \begin{pmatrix}I+\alpha C+\beta B\\ J+\alpha D+\beta C\\k\end{pmatrix}
                                                                    \tag{6}
$$
to vanish. In (6) the middle column is a deliberate extra column.
Take the $u,v$ there from the first two entries of
$[G']-[F']/2$, so they converge to the prescribed values.

The determinant (6) in the limit is independent of $v_1,v_2$.
Indeed adding $\lambda T$ to $G$ changes $R$ through the required
orders by $-\lambda FT/G^2$, whose leading degree is $-4$
and whose logarithmic triple is $[L]-[H]$. Thus it leaves
$A,B,D$ unchanged, and changes $(C,I,J)$ by
$-\lambda(1,d-u,e-v)$. The last column changes by exactly
$\lambda$ times the middle one. The fixed $k,m$ do not change:
the perturbation in $G/(Q+s)$ has cap eight with zero seventh
entry. Lower shifts have no effect, and changing $F$ by a vector
of $V$ begins at $-8$ in the ratio. Adding a multiple of $G$ to
$F$ is immaterial as well. Hence nonvanishing of (6) at the
original pair excludes this case even with unbounded old shifts
inside an approximating program. In particular there is no
assumption that the $s$ or $S$ from (2) converge.

## 4. Recovery of the common prefix

Only $p=12$ and products coming from two pairs of twelves, or
one pair of twelves and one $12+8$, remain. All these products
use the first four spaces directly. Every centered prefix here
is $V'=E+\langle H',H'L'\rangle$, allowing a suitable octic
representative and removing its constant. The fourth gate itself
gives this form. The two triples force
$$
             [L']=[F']-[G'],\qquad [H']=[G']-[F']/2.
$$
In particular $u',v',w',d',e'$ converge. For simplicity remove
primes in the recovery calculation. Write
$$
    H_*=X^8+u X^6+v X^5+w X^3,\qquad H=H_*+Z,\qquad Z\in E^+.
$$
The monic twenty-four in $V^2$ has the form
$$
         F=T^2+T(aH+f)+M,\qquad f\in E,\ M\in(E+\langle H\rangle)^2 .
$$
Division by $H L^2$ gives $H+aH/L+f/L+M/(H L^2)$.
The last two terms have cap zero with missing next entry.
Replacing $H$ in the denominator by $H_*$ adds
$Z F/(HH_*L^2)$, whose positive part is $Z$ and residue zero
by its logarithmic drops. Thus, using only the given twenty-four,
$$
          a=\frac{\operatorname{res}(F/(H_*L^2))}{h},\qquad
 Z=\tfrac12\big([F/(H_*L^2)-aH_*/L]_{>0}-H_*\big).                 \tag{7}
$$
The reconstruction is continuous for $h\ne0$ and unchanged by
the relevant old readouts. This proves convergence of all the
prefixes to $V$. The two convergent outputs and these six
convergent basis vectors therefore give the entire limiting
$W$. This contradicts [ONE-DIRECTION-SHARED](ONE-DIRECTION-SHARED.md) for the certified branch.

Here is a division-free version for the space itself. In the
centered coordinates use its unique reduced basis above $E$
$$
 \begin{aligned}
 H_*&=X^8+uX^6+v X^5+w X^3,\\
 T_*&=X^{12}+s X^{10}+t X^9+k X^7+a X^6+b X^5+c X^3 .
 \end{aligned}
$$
Reduce the twelve first by the octic and then by $E$. In $V^2$,
$$
         F=T_*^2+jT_* H_*+O(X^{16}),\qquad
         G=T_* H_*+O(X^{16})
$$
where the two remainders miss row 15. The remaining terms
belong to the span of $H_*^2,T_* E,H_* E,E^2$. Subscripts on
polynomials now mean ordinary coefficients. Equating terms gives
$$
\begin{aligned}
 2s&=F_{22},\quad 2t=F_{21},\quad 2k=F_{19}-2st,\quad j=F_{20}-s^2,\\
 u&=G_{18}-s,\quad v=G_{17}-t,\quad w=G_{15}-k-sv-tu,\\
 2a&=F_{18}-t^2-j(s+u),\quad 2b=F_{17}-2sk-j(t+v),\\
 2c&=F_{15}-2sb-2ta-j(k+w+sv+tu).
\end{aligned}                                                       \tag{7a}
$$
Only the indicated ten entries are used. Adding old readouts to either
factor or a multiple of the twenty to the twenty-four leaves the
recovered space unchanged. These polynomials still work at $h=0$
on the specified prefix history. Recovering an actual *representative*
as in (7) and recovering the space are different tasks.

For clarity, the strict inequalities used for that branch at the
normalized monomial box are
$$
 |2w+h-uv|>0.9,\quad |A|>0.12,\quad |B|>0.06,\quad
                     |\det(6)|>0.0004 .
$$
They are checked by [pair_obstruction.py](pair_obstruction.py) over
the whole interval box from [one_direction.py](one_direction.py).
A symbolic check of the reconstruction and the rational guard example
is included in the [local replay](pair-obstruction-replay.txt). In particular they are automatic there and
persist after the inverse dilation by homogeneity. The four signs
are not asserted to follow from $d\ne0,2u\ne d$ in an arbitrary
weak pencil.

## 5. Two-output distance controls the cost of a variable weak inverse

The exclusions in §§1–3 concern only the two outputs and their
high rows. They apply to any pair with (1) and nonzero (6), with
no one-direction hypothesis. Call these the head guards.
An example from a **genuine** two-position program is
$$
 H=X^8+X^3,\quad L=X^4,\quad T=HL,\qquad
 F=T^2,\quad G=T(H+L+X^2+X).
$$
The two true products are $F$ and $F+G$. Here $h=1$,
$2w+h-uv=3$, $A=B=-1$, $(C,D,I,J)=(1,1,2,3)$,
$\alpha=\beta=1/2$, $k=-17/512$, $m=-31/32$,
and the determinant is $31/32$.
Thus the head guards hold on a dense open set of the ordinary
real seven-product chart. Regularity at this particular example
is not needed.

Use ordinary real coefficient norms. Allow arbitrary common
input translations and nonzero scalar multiples of the monic
$F,G$; call the raw pair $P,Q$. A weak pair is required to have
the representation over $V$ above after reversing these choices.
In particular a readout $z$ is allowed in the translated $V$,
and the weak output is $Y_0=PQ+z$. The guards are always tested
in centered monic normalization. Let $K_7^*$ denote the closure
of the real dominant chart at degree 44, restoring free readouts,
translations and scalings.

There is a finite positive semialgebraic function $\Lambda(P,Q)$
of the raw coefficients **alone**, on this guarded set, such that
$$
   \operatorname{dist}(Y_0,K_7^*)
     \ \le\ \Lambda(P,Q)(1+\|z\|)\rho_{24}(P,Q).                    \tag{8}
$$
It is bounded on compact subsets of the guarded pair domain.
In particular the same two-output infimum controls even a nonzero
terminal readout, without requiring that readout in the two-output
distance. The proof constructs $\Lambda$ without solving for any
competing real program.

Here are precise choices. In a neighborhood of the raw pair
$(P,Q)$ denote the trial pair by $(a,b)$. Normalize $a$ by its
row 24, subtract $b_{24}$ times that normalization from $b$, and
normalize the result by its row 20. To define rational expressions
on the whole ambient neighborhood, discard any entries 21,22,23
of that second normalized polynomial. Translate both normalized
polynomials by the unique shift centering the first one. Call
them $F',G'$. The discarding of three rows serves only to extend
the formulas off the actual incidence. For a simultaneously
attained nearby pair the rank proof of §1 forces all three rows
zero before any discarding. On the entire neighborhood define
the head entries $d,e,u,v,w$ by §4 from the two triples, using
the explicit three coefficient formulas even off the centered
locus. Define $H'$ by (7), taking just $X^4,X^2,X$ in $Z$.
All are rational functions.

Take an open set $\mathcal O$ of raw pairs given by nonzero
normalizing pivots and all head guards, using these rational
extensions, with one clarification. In extending the third guard
of (1) off the weak locus use the nonvanishing of
$$
 \chi=Q_5+Q_2Q_3,\qquad Q=[G']-\tfrac23[F'],
$$
where the subscripts label logarithmic drops. This equals
$2(2w+h-uv)/9$ on the weak locus and vanishes on the entire
competing pattern $16+8$. Away from the weak locus
$[F']-[G']$ need not be the triple of a quartic.
The proof in §§1–3 shows that **every** actual
simultaneous pair in this set has the standard prefix after
normalization. Indeed its nonstandard patterns would satisfy
one of the displayed equalities directly, with the pair
itself in place of the limit. In the $p=16$ serial pattern
the middle column of (6) still does not need to come from an
actual octic. At any such ordinary pair $(a,b)$ let $V(a,b)$
be the recovered prefix with the translation undone, and
$P_{V(a,b)}$ its coefficient orthogonal projector. The projector
is a smooth rational function on $\mathcal O$, using the
displayed recovered basis and its invertible Gram matrix. The
leading degrees of that basis stay distinct.

On the open set put
$$
    B(a,b)=a\,\big(b-b_{24}a/a_{24}\big),\qquad
    \mathcal L(a,b)z=P_{V(a,b)}z.
$$
For a simultaneous pair there, $B(a,b)+\mathcal L(a,b)z$
is a genuine seventh multiplication and readout, of degree exactly
44. It also belongs to $K_7^*$. In the case of a direct twenty
alongside a product of twelves, perturb the direct product
$(T+U)(H+D_0)$ to $(T+U)(H+D_0+\epsilon T)$.
For $\epsilon\ne0$ these are two degree-24 products and their
span contains the difference of the new product and $\epsilon$
times the unchanged twenty-four. This twenty tends to the original
one. The two leading directions stay independent. Applying the
same output coefficients in the converging basis proves the
closure claim. The case of two twelves directly uses the two
distinct positions.

Choose $b_0=\frac12\min(1,\operatorname{dist}((P,Q),\mathcal O^c))$
in the maximum of the two coefficient norms. Take $\Lambda$ at
least the sum of the maximum derivative norms of $B,\mathcal L$
on the closed $b_0$ ball, and at least $(1+\|PQ\|)/b_0$. These
are finite semialgebraic choices, locally bounded on $\mathcal O$.
For simultaneous errors below $b_0$ the mean value inequality
applies since $B(P,Q)=PQ$ and $\mathcal L(P,Q)z=z$. Otherwise
use $0\in K_7^*$ and the second bound. Taking the infimum gives (8).

## 6. Consequences for the full target error

One consequence with **exact** weak outputs uses only the pair
penalty. For unit targets define
$$
 D(Y)=\min\big(1,\inf_{PQ+z=Y}
         \Lambda(P,Q)(1+\|Y-PQ\|)\rho_{24}(P,Q)\big).
$$
The infimum is over all guarded weak pairs and the allowed readout.
It may also be restricted to those with at least one actual product
direction modulo the recovered $V$, permitting arbitrary choices
of the direction. All generic genuine seven-product outputs have
this property with the guards. ONE-DIRECTION supplies a guarded
weak pair even at every prescribed degree-44 target, with no
joint feasibility guarantee. By (8) and density of general data,
$$
 E_7\le\operatorname*{ess\,sup}_{\|Y\|=1}D(Y),\qquad
 E_7=0\quad\Longleftrightarrow\quad
       \operatorname*{ess\,sup}_{\|Y\|=1}D(Y)=0.                    \tag{9}
$$
Here $E_7$ uses the full real same-degree closure. In the reverse
implication from zero full error to zero penalty, generic targets
have genuine ordered lifts in the sole dominant chart. Its bad
guards cost a dimension by §5 and the square-chart dimensions.
The exceptional sets may be taken conical by keeping the leading
scaling and taking the tests in centered monic coordinates, so
they have measure zero on the unit sphere.

For a version with a linear comparison at both positive and zero
error one can let the target move as well. For **every** real $Y$
in $\Pi_{44}$,
$$
 \operatorname{dist}(Y,K_7^*)=
 \inf_{P,Q,z}
   \big(\|Y-PQ-z\|+
      \Lambda(P,Q)(1+\|z\|)\rho_{24}(P,Q)\big).                    \tag{10}
$$
One inequality is (8) and the triangle inequality. For the other,
guarded genuine chart parameters are dense in the ordinary
dominant chart. At these points $\rho_{24}=0$ exactly. This proves
the reverse inequality by closure. Taking the maximum on the unit
sphere gives a quantity between $E_7$ and a fixed constant times
$E_7$ by [SEVEN-COMPETITION](SEVEN-COMPETITION.md) §1, which accounts for nondominant
histories. Neither (8) nor (10) would permit substituting the distance
to two *independently chosen* six-product programs. The separation
in the first four sections is one reason this distinction matters.

For comparison, the [limiting flag proof](PAIR-TANGENT.md)
and [two-operand variations](MARKED-PAIR-TANGENT.md) give generic
positive distance for **just the pair** even if all rows through
degree 64 may be small and nonzero above the requested degrees.
Their statements use general data. The all-target proof here uses
the cap on both readouts before taking closure.
