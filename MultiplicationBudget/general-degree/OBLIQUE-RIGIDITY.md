# Which degree-seven limits can be shared by the tilted histories?

This is a necessity result for passing from one history to another
through the same **preterminal space**. It permits the first five
spaces, their pivot degrees and all representatives to change
along the approach. Neither the individual factors of the last
multiplication nor their high coefficients are required to
converge. The scope is the full list of 32 dominant histories in
[EIGHT-FLAGS](EIGHT-FLAGS.md).

Use centered monic degree 56. Take
$$
 \begin{aligned}
 Q&=X^4+tX^3,\qquad C=X^6+aX^5+bX^3,\qquad
 H=X^7+cX^5+dX^3,\\
 T&=X^{14}+\sum_{j\in\{12,11,10,9,8,5,3\}}T_jX^j .
 \end{aligned}
$$
Assume $t\ne0$. Unlike [OBLIQUE-JOIN](OBLIQUE-JOIN.md),
allow **arbitrary** $a$. Put
$$
 V=\langle1,X,X^2,Q,C,H\rangle,\qquad V_5^*=V+\langle T\rangle .
$$
Use the two genuine middle products of that note with this $T,V$
and positive squared spacing. Let $W$ be the nine-dimensional
space obtained by adjoining those products to $V_5^*$.
It has pivots
$$
                  0,1,2,4,6,7,14,21,28 .
$$
The statements about impossibility below need only this pivot
list and the first seven vectors, with no conditions on the
last two vectors. Use Grassmann limits in the full ambient
coefficient space. Denote by $\mathscr W_j$ the closed family
of the entire spaces just before the last multiplication in
history $j$.

**Theorem.** Exactly the following alternatives hold.

* The condition $a=-2t$ is necessary and sufficient for $W$ to
  belong to the union of $\mathscr W_j$ over the 31 histories
  other than 55. In this case it belongs to all three of
  $\mathscr W_{47},\mathscr W_{48},\mathscr W_{54}$.
  None of the other 28 histories can approach it.
* Membership in $\mathscr W_{55}$ is exactly the closure of the
  fifth-product condition for $(t,a,b,c,d,T)$ in
  [FIFTH-55 §1](FIFTH-55.md). In particular $T_{12}>2c$
  excludes it. So does a strictly negative remaining
  discriminant on the open set $T_{12}<2c$.
* At $a=-2t$ every sufficiently close approach of one of the
  three other histories to the **space after the fifth
  product** occurs on the corresponding analytic family of effective
  spaces in OBLIQUE-JOIN. The central parameters may move.
  There are two asymptotically different quartic multipliers in
  history 48, but they give exactly the same effective space.

In the last assertion for 47 and 48, and throughout the proof, only
the space after the fifth product is prescribed in the limit.
Matching $W$ forces this matching for free. The assertion concerns
the effective spaces, not boundedness of any raw program coefficients.

Thus for a general fixed high block, relaxing the fifth product
in the 55 chart and hoping to follow the resulting curve by
changing histories while keeping its preterminal spaces has
a sharp obstruction. The only additional locations contributed
by other histories are **finitely many points**, the oblique
locations, even when every change of earlier flag is allowed.
Section 6 describes an open set on which this issue arises with
actual attainable outputs.

## 1. The short part of the sieve

If the seven-product spaces of a given history tend to $W$,
pass to simultaneous limits of all earlier spaces. Inclusions
and dimensions persist. If a space with every pivot at most
$j$ has the same dimension as $W\cap\Pi_j$ its limit must be
that intersection.

The 21 horizontal histories always have a centered quartic, so
are excluded by $t\ne0$ and $W\cap\Pi_4=\Pi_2+\langle Q\rangle$.
The other histories all have a reduced quartic converging to
$Q$ by dimension. We use their same letters with varying
coefficients below, suppressing sequence indices. Histories 56
and 57 would give five independent columns in $\Pi_5$, and
52 and 53 would give eight in $\Pi_{20}$. Both are impossible.

In 32 the monic eight at the fourth gate has zero seventh
entry by the head table of [PREFIX-56](PREFIX-56.md). In 49
its seventh entry is minus the fifth entry of the monic
six. That fifth entry stays bounded since the third space
tends to the span through $C$. In either case the fourth
space tends to $V$, but a vector with a nonzero seventh entry
and zero eighth entry cannot be the limit of such vectors.
No lower column can change these two entries.

There remain 45, 47, 48, 54 and 55. Their fourth spaces all
tend to $V$. In 54 and 55 the third spaces tend to the span
through $C$ by dimension. In 45, 47 and 48 the third pivot
is eight, yet the same conclusion holds. Indeed its monic
representative has seventh coefficient $2t$. Hence that
third space can acquire no seventh pivot in the limit, and
the assertion follows by dimension. After reduction the
monic eight in these three cases is consequently
$$
                  C^*=X^8+2tX^7+m(X^6+aX^5+bX^3),
                       \qquad |m|\to\infty .                       \tag{1}
$$
The letters $t,a,b$ converge to the prescribed ones.

In 47, 48, 54 and 55 the fifth space must tend to $V_5^*$ by
dimension. We may choose a centered monic fourteen converging
to $T$, with the same seven variable rows, by eliminating
on rows $7,6,4,2,1,0$ using the convergent fourth spaces.
All these fourteens are centered by the last two squarings
and the absence of a pivot at 13 or 27. In 55 the usual
reduced basis converges and the assertion on fifth-product
closure follows. The converse is by applying the given suffix
to any approximating sequence of fifth spaces. In particular
the sign obstruction $T_{12}>2c$ follows by taking limits of
the actual inequality. For 54 the third pivot of degree six
has fifth coefficient $-2t$ by centering of the fourteen.

For 47, 48 and 54 sufficiency of $a=-2t$ follows directly
from OBLIQUE-JOIN, whose approaching bases converge and give
two product directions with the required distinct pivots
at the limit. We next prove necessity and the local
completeness statements without assuming the approach rates.

## 2. The ten of 48 already forces the slope

Reduce a monic ten $P$ by the third space at rows $6,4,2,1,0$.
Use $P_9=-t$ from centering the fourteen, and write the
remaining four coefficients as
$$
                     P_8=V_8,\quad P_7=p,\quad
                           P_5=cp,\quad P_3=dp .
$$
Convergence of the fourth space implies $|p|\to\infty$,
$V_8=o(|p|)$ and convergence of $c,d$. The ten uses a shifted
$C^*$ times $X^2-3tX$, with an additional scalar multiple
$\rho C^*$ and old readouts. The rows $8,7,6,5$ give
$$
 \begin{split}
 \rho&=V_8+6t^2-m,\qquad
 p=m(a-5t)+2t V_8+12t^3,\\
 b&=cp/m+6t^2a-(a+2t)\rho .                                       \tag{2}
 \end{split}
$$
For example in $(C^*+uQ+\dots)(X^2-3tX)$ the correction on
row six is $u$, and that on row five is $-2tu$.
From (2) we have $p=O(|m|)$ and $\rho/m\to-1$.
Thus $a+2t=O(1/|m|)$, proving the necessary slope with no
assumption on the fifth product. Also $p/m\to-7t_*$, where
$t_*$ is the limiting slope.

## 3. The entire fifth-space approaches in 48 and 54

Let $f=T_{12},g=T_{11}$ in the bounded moving fourteen.
For either history use raw letters $A,B,\lambda$ for the
multiplier coefficients and put
$$
   W_0=X^4+tX^3+A X^2+B X+\lambda,\qquad
   Z=[T/W_0]_{>0}.
$$
The actual product may also use old readouts. These are
accounted for by absorbing the ten into $\lambda$ and
subtracting a multiple of the old eight (or six) before
division. The corresponding change to $Z$ is in
$\Pi_2+\langle Q\rangle$, since in 48 the quotient of
$C^*$ has fourth and third coefficients $1,t$. Thus it has
no effect on the two rows below or on the reduced eighth
and seventh entries.

For 54 put $p=Z_7$, $V_8=Z_8$, $a=-2t$. For 48 use (2) and
$$
             V_8=Z_8-Z_6/m,\qquad p=Z_7-2t Z_6/m .
$$
In either case we must have
$$
           Z_5-a Z_6=cp,\qquad Z_3-tZ_4-b Z_6=dp .                \tag{3}
$$
In 54, $|p|\to\infty$ and $Z_8=o(|p|)$ give
$|B|\to\infty$, $A=o(|B|)$ from
$$
               Z_8=f-A+t^2,\quad Z_7=2At-B-ft+g-t^3 .
$$
The first equation in (3) has left side
$B(2A-f+t^2)-tA^2+O(1+|A|)$. Hence $A$ is bounded and
$A\to(f_*-c_*-t_*^2)/2$. In the second equation the coefficient
of $\lambda$ is $2B+O(1)$, and the remaining leading term
is $-4t B^2$. Consequently $\lambda/B\to2t_*$.
Local uniqueness now follows from the nonsingular solve in
OBLIQUE-JOIN §2 with parameter $1/B$.

For 48, set $y=m(a+2t)$ and $A=m\xi$. The exact assignments are
$$
 \begin{aligned}
 p&=m(a-5t)+2tV_8+12t^3,\qquad a=-2t+y/m,\\
 B&=4tA-3tf+g-15t^3-m(a-5t),\\
 \lambda&=Z_6|_{\lambda=0}-m(Z_8-V_8).
 \end{aligned}                                                     \tag{4}
$$
The expression for $B$ uses $Z_7-2tZ_8=p-2tV_8$.
Define
$$
 \begin{aligned}
 F&=Z_5-a Z_6-cp,\quad G=Z_3-tZ_4-b Z_6-dp,\\
 R&=cp/m+6t^2a-(a+2t)(V_8+6t^2-m)-b .
 \end{aligned}
$$
Then $F=G=R=0$. After (4) one has the exact elimination
$$
             J=G-m(1-\xi) F+2t^2 F+\xi m^2 R
                   \quad\text{independent of }\xi .               \tag{5}
$$
Both $F,J$ are affine in $V_8$. For bounded $y$,
$$
 \begin{aligned}
 F&=7t m^2 \xi(\xi+2)
        +O\bigl(|m|(1+|\xi|+|V_8|)\bigr),\\
 J&=7t m^2(2V_8-c-f-3t^2)+O\bigl(|m|(1+|V_8|)\bigr).
 \end{aligned}
$$
These identities follow by ordinary polynomial division.
Section 7 supplies a short symbolic check. Since $t_*\ne0$,
$J=0$ bounds $V_8$, with limit $(c_*+f_*+3t_*^2)/2$.
The two equations $J/m^2=R=0$ have a nonsingular limiting
solve for $V_8,y$ at $1/m=0$. In fact the second tends to
$y-b-7ct-12t^3$. Thus for each small $1/m$ the effective
basis of the fourth space is **unique** near this limit.
The remaining equation $F/m^2=0$ gives two simple real
choices near $\xi=0,-2$, both with this same basis. For the
second choice $A/m\to-2,\ B/m\to-t_*,\ \lambda/m^2\to2$.
For the first $B/m\to7t_*$. The OBLIQUE-JOIN parameter
$\epsilon$ has $1/m=\epsilon k$ with $k\to7t_*$, so it
already parameterizes the effective spaces on both sides.
The possible second solves for the multiplier do not supply
a second curve of spaces.

For both algebraic choices of $\xi$, the coefficient for the
remaining old $C^*$ readout in the cubic remainder equation
is nonzero. In fact
$$
        (C^*\bmod W_0)_3=7t m^2(\xi^2+2\xi-1)+O(|m|)
$$
for bounded $\xi,V_8,y$, giving the same nonzero leading term
at both roots. Thus even the two multipliers can be completed.

## 4. The twelve of 47 and the absence of other scales

Write
$$
 P=[(T-\nu C^*)/(X^2-3tX+\lambda)]_{>0},\quad
 p=P_7-2tP_6/m,\qquad s=P_8-P_6/m .
$$
The constant $\lambda$ absorbs the readout on the twelve and
$\nu$ accounts for the readout on the octic. Any remaining
readout has degree at most four, so has quotient of degree
at most two. These formulas are therefore exact in the entries
needed below. One has $|p|\to\infty$,
$s,P_{10},P_9=o(|p|)$ and
$$
                       P_5-aP_6=cp .
$$
The fourth multiplication uses the shifted octic times
$Q+iX^2+jX$, modulo old readouts, giving
$$
 \begin{split}
 i&=P_{10}-m-2t^2,\qquad j=P_9-m(a+t)-2ti,\\
 0&=P_7-m(b+j+ai)-2t(P_8-m(ta+i)-2tj).
 \end{split}                                                       \tag{6}
$$
There are no bounds assumed on $m,\nu,\lambda$.

By division,
$$
       p-2ts=P_7-2tP_8=7t\lambda^2+O(1+|\lambda|).
$$
Thus $|\lambda|\to\infty$, $p/\lambda^2\to7t_*$. Also
$$
 P_8=\lambda^2+O(|\lambda|),\qquad
 P_6=-\lambda^3-\nu+O(|\lambda|^2) .
$$
Consequently
$$
      \nu=-m\lambda^2-\lambda^3+o(|m|\lambda^2)+O(|\lambda|^2).
$$
The last equation in (6) and the fifth-row equation give
$$
 \begin{aligned}
 (2a-3t)m^2+(a+2t)m\lambda+7t\lambda^2
                                &=O(|m|+|\lambda|),\\
 (a-5t)\nu+(a-12t)\lambda^3&=O(|\lambda|^2).
 \end{aligned}                                                     \tag{7}
$$
If $|m/\lambda|$ were unbounded, pass to a subsequence tending
to infinity in magnitude. The two equations would respectively
give $a_*=3t_*/2$ and $a_*=5t_*$, impossible. At any finite
limit $r$ of $m/\lambda$, the second equation gives
$(a_*-5t_*)r=-7t_*$. Substitution in the first gives
$7t_*r(r-1)=0$. Hence
$$
             m/\lambda\to1,\qquad \nu/\lambda^3\to-2,\qquad
                            a\to-2t_* .
$$
Together with the remaining exact cubic row, these limits
are exactly the nonsingular system of OBLIQUE-JOIN §3.
Its local uniqueness proves the complete description in
this case. In particular the additional limiting solution
with $r=-1$ in the three formal leading residuals of that
note cannot approach this seven, because it fails $s=o(|p|)$.

## 5. The earlier 24 of 45 cannot approach the same space

The sixth space has dimension eight and cap 24, so must
converge to the span through the degree-21 pivot of $W$.
In particular there would be polynomials tending to a monic
21 in the square of the **moving fourth space**. Indeed
both products at the fifth and sixth gates use pairs of
twelves, with lower shifts using only the fourth space.
We prove this impossible even allowing the full linear
span of products there.

Use (1) and reduce the monic twelve by degrees $6,4,2,1,0$
of the third space. It now has the form
$$
  P=X^{12}+3t X^{11}+pX^{10}+qX^9+sX^8
                                 +r(X^7+cX^5+dX^3) .
$$
Here $|r|\to\infty$ and $p,q,s=o(|r|)$ by convergence to the
specified fourth space. The only products with degree above
16 are $P^2,PC^*$. The only other products above 14 are
$PQ,(C^*)^2$, both with row 15 equal to $4t$ times row 16.
Consequently for an approximant of a monic 21 the part of
the first two products has the form
$$
                         \mu P(P+\alpha C^*),\qquad \mu\ne0.
$$
Entry 24 gives $\mu\to0$, entry 22 gives $\mu p\to0$ and
entry 21 gives $2\mu q\to1$. In particular $|q|\to\infty$
and $p=o(|q|)$. Write $R=P(P+\alpha C^*)$. Then
$$
                    R_{20},R_{19},R_{18},R_{17},
                         R_{15}-4tR_{16}=O(|q|).                   \tag{8}
$$
Ordinary multiplication at 20 and 19 gives
$$
  \alpha=-2s-p^2+O(|q|),\qquad
               r=-pq+O(|s|+|p|^2+|q|).
$$
It follows that $|p|\to\infty$, since $q,s=o(|r|)$, and
$r\sim-pq$ since $p=o(|q|)$. Thus $s,\alpha=o(|pq|)$.
At 18 one has
$$
          6tr+2ps+q^2+\alpha(m+p+6t^2)=O(|q|),
$$
and hence $\alpha m=p^3-q^2+O(|pq|)$. At 17 one has
$$
        2cr+2pr+2qs+\alpha(m(a+3t)+q+2tp)=O(|q|).
$$
Substituting the preceding two estimates gives
$$
               -3p^2q+o(|p|^2|q|)=O(|q|^2).
$$
For example $2pr=-2p^2q+o(|p|^2|q|)$ and
$2qs+\alpha q=-p^2q+O(|q|^2)$, while $p^3$ and
$\alpha p$ are both $o(|p|^2|q|)$. Therefore
$|p|^2=O(|q|)$ and $\alpha m\sim-q^2$.

Now $r=O(|q|^{3/2})$ and $s,\alpha=o(|q|^{3/2})$.
The final two rows in question are
$$
 \begin{aligned}
 R_{16}&=6tcr+2qr+s^2+\alpha\big(m(p+3ta)+s+2tq\big),\\
 R_{15}&=2dr+2cpr+2sr+\alpha\big(m(q+pa+b)+r+2ts\big).
 \end{aligned}
$$
All terms are $o(|q|^3)$ except $\alpha m q\sim-q^3$.
This contradicts (8). No bound on any earlier product
coefficient or on cancellations in the last two gates
has been used.

## 6. Consequences for a curve at fixed high block

Use $h=N_{5,\ldots,54}$ as in OBLIQUE-JOIN. The relaxed
degree-seven family, with $a$ free and with both actual middle
products, has 51 parameters before the quartic and smaller
readouts. Its ordinary fibers over general $h$ are curves
since even the 50-parameter subfamily $a=-2t$ is dominant.
Over each such $h$ the latter cut consists only of finitely
many ordinary real points or is empty. At a general point of
that cut, $a+2t$ serves as a local parameter on the full
relaxed curve by the invertible restricted derivative.

On any arc with $T_{12}>2c$ the three tilted switches and
all other histories together can supply **only these isolated
points** if the entire preterminal space of the arc is kept.
In particular no continuation on this arc across the bad
sign, even by repeatedly changing histories and using
unbounded coefficients, gives a curve of such spaces.
The same conclusion applies with a strict failure of the
second fifth-product inequality. This concerns the specified
curve in the Grassmannian. In contrast, continuity of the
actual band of OBLIQUE-JOIN proves that near any of its
ordinary wrong-sign centers the **outputs** on that relaxed
curve may all be covered by other programs. The slope and
intercept of a nearby line move by at most a small constant
times $1+|A|$, exactly the uniform margin in (2) of that note.
Thus the obstruction is compatible with actual alternative
realizations. It gives no scalar hole.

For every point excluded by the theorem the distance of $W$
to the union of the 32 closed families is strictly positive.
The same is true uniformly on compact subsets of such points,
since these are closed subsets of a compact Grassmannian.
Equivalently the maximum on the unit sphere of $W$ of the
distance to one competing preterminal space, minimized over
the spaces, is strictly positive. This follows by continuity
and equality of their dimensions.

## 7. Arithmetic and scope

[oblique_rigidity.py](oblique_rigidity.py) checks the identities
used in §§3–5 by symbolic polynomial division in SymPy. It
requires no numerical example. Terms of $T$ below degree
eight cannot enter the quotients at the rows used in that
script. In 47 it checks the residual at degree five and the
higher relation, leaving the lower cubic to the nonsingular
solve of OBLIQUE-JOIN. In 48 the variable $i0$ denotes $\xi$.
The proof of 45 uses ordinary products only. See
[the replay](oblique-rigidity-replay.txt).

This analysis leaves open the existence of a connected real
curve joining opposite poles while using **different**
preterminal spaces at the same low line. It also does not rule
out any such path through additional points in the projective
closures of earlier lower-degree spaces. Its force is that
the obvious enlargement of the common seven by freeing $a$
does not provide that path.
