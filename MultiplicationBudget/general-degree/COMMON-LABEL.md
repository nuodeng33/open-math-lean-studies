# The same pair of degree-44 outputs gives all three lower charts and history 39

Use monic centered targets with all four final readouts
$E=\langle 1,X,X^2,X^4\rangle$. For an ordinary target $Z$
at 44 write $\Lambda(Z)$ for the finite set of values of
$H_6$ on the genuine dominant real programs, forgetting
input and mark exchanges. As in [ONE-LABEL](ONE-LABEL.md) a point real
only on the exchange quotient does not count.

## 1. One incidence and one test

We give a 49-dimensional incidence $\mathcal J$ of two
complete degree-44 targets $Y,Y'$ and use the single test
$$
                   \Lambda(Y)\cap\Lambda(Y')\ne\varnothing .       \tag{3}
$$
It can also be evaluated on $Y$ alone with the scalar in (5)
specified by the two targets. On the ordinary incidence this
test exactly decides the joint true program condition.
From the matched set one obtains

* the full dominant seven-product closure by the first projection,
* each of the A, B, C closures by rational formulas with no
  additional continuous choice, and
* the history-39 closure by adjoining six scalars.

Here and below recover the cone closures by restoring nonzero
output scaling and input translation before taking limits.
The selection of $\mathcal J$ is independent of which budget
will receive the output. The maps can be used with different
matched pairs at the different budgets. The dimension 49 here
retains a marked product and a free constant in $Y$. In
[JOINT-44-24](JOINT-44-24.md) the constant is removed and the monic second
readout can have an arbitrary twentieth position.

## 2. The marked pair at degree 44

Use $H,L,T,V,h,E^+$ as in [DOUBLE-C-TRANSFER §1](DOUBLE-C-TRANSFER.md), with
$h\ne0$, and two
monic products modulo $V$
$$
 P_j=(T+m_j)^2-K_j(H+n_j)^2,\quad
 m_j\in\langle H,L,X^2,X\rangle,\quad n_j\in E^+,\quad K_j\ne0 .
$$
These are the unlabelled coordinates, allowing either sign.
Let $\tau=[X^{20}]\,(P_2-P_1)\ne0,\ G=(P_2-P_1)/\tau$.
Use the two scalar outputs
$$
 \begin{aligned}
 Y&=(P_1+bG+I)(G+J)+w,\qquad I,J,w\in V,\\
 S&=P_1+v_0,\qquad v_0\in V,\qquad Y'=Y+S .
 \end{aligned}                                                     \tag{4}
$$
Denote the Zariski closure of these scalar pairs by $\mathcal J$.
This time **no constant row is removed from $Y$**.
The source has dimension $43+6=49$.
The first projection is dominant and the second is as well. Indeed,
to add $S$ change the second terminal operand by $+1$,
the first by $-b$, and use the appropriate old readout.
The new product minus the old one is
$P_1+I-bJ-b$. This is an invertible triangular change.
The first five products and both positions have not changed.
Over a fixed general first target there are only finitely many
programs and the extra six directions of $S$ vary freely.
Thus $\dim\mathcal J=49$. For the first infinitesimal variation
of [ONE-LABEL §3](ONE-LABEL.md) add $H$ to $w$ and subtract it from $v_0$.
For the second add $H$ to $v_0$ alone.

Consequently on an ordinary open of $\mathcal J$, (3) using
the two degree-44 targets is equivalent to the existence of
a true real realization of (4). In fact the two distinguished
programs have the same prefix and the same marked plane, and
one true ordered realization at the distinguished value already
gives the other using the displayed changes of constants.
At a real ordinary pair the value being tested has the prescribed value
$$
           u=Y_{42}-\tfrac32 S_{22},\qquad S=Y'-Y .                \tag{5}
$$
This follows from the logarithmic triples in [JOINT-44-24](JOINT-44-24.md).
Hence on $\mathcal J$ it suffices to test (5) on the real
ordered list of the first target alone, or one can use the
symmetric two-list test (3).

Crucially the first mark, modulo its input exchange, can be
reconstructed from the two scalar outputs **without either
terminal inverse**. Recover $V$ polynomially from $Y,S$
as in JOINT-44-24 §1, then recover $H,L$ with $T=HL$
on $h\ne0$. In the [PENCIL-44](PENCIL-44.md) basis the cross entries of
$S$ are $2m_1$. Its square data give $4K_1 q(H+n_1)$.
The first five square coordinates recover $K_1,n_1$
rationally by the nonzero determinant of DOUBLE-C-TRANSFER §2.
Finally $v_0=S-P_1$. The next section uses just these data,
a few coefficients of $Y$, and test (3).

There is a useful further fact. All the unlabelled data in
(4) are rational on a smaller ordinary open set of $\mathcal J$.
The seven-product orbit is recovered over the field generated
by $Y,u$ by [INVERSE-JET](INVERSE-JET.md), with $u$ given by (5). The position
specified by $S$ distinguishes the first mark among the two
different positions since the twentieth coordinates differ
modulo $V$. The corresponding two input exchanges do not
change $m_j,n_j,K_j$ on their guards. Thus the ordered list
of unlabelled marks, the divided difference $G$, and all the
shifts are fixed by every automorphism over the pair. For the
shifts one may use the unique normalized factors and then
subtract the known terms. This proves rationality in characteristic
zero. In particular over a real ordinary pair the positions are
real and distinct, and the two $K_j$ are real. Compatibility
is equivalent to $K_1,K_2>0$. A point with conjugate nonreal
positions cannot supply such a real ordinary marked pair.

## 3. Three descending charts, with no auxiliary continuous variables

At a fixed prefix with the two marks and all six entries of
$v_0$ fixed, the following nine entries of $Y$ can be prescribed
freely.
$$
       (y_1,\ldots,y_9)=(Y_{36},Y_{32},Y_{28},Y_{26},Y_{25},
                             Y_{24},Y_{12},Y_8,Y_1).
$$
For the first six use the coefficients of $J$ on
$T,H,X^4,X^2,X,1$, in order, against a monic degree-24 operand.
Use the entries of $w$ on $T,H,X$ in order for the last
three. Every pivot is one. The only odd-weight entries in
this list are $y_5,y_9$.

Write $m=m_1,\ n=n_1,\ K=K_1$ from the recovery of (4).
The following assignments are rational in the scalar pair, on
the additional ordinary guard $u=H_6\ne0$. For readability a
symbol $y_i$ assigned to a coefficient of desired weight $k$
means
$$
                  u^{(k-\mathrm{wt}(y_i))/2}\, y_i .
$$
The weight of $Y_j$ is $44-j$, and a coefficient of a
degree-$a$ basis element in a degree-$b$ operator has
weight $b-a$. Each exponent used is integral by parity.
These rescalings merely ensure equivariance under signed
dilation. They can all be omitted if only invertibility
on the corresponding open set is wanted.

**C.** Put $Z_C=S D+w_C$.
Take $D-H$ on $X^4,X^2,X,1$ from $y_1,y_2,y_5,y_3$.
Take $w_C$ on $T,X^4,X^2,X,1$ from $y_4,y_6,y_7,y_9,y_8$.
These are the exact 23 suffix coordinates of (1) of
DOUBLE-C-TRANSFER.

**B.** Put
$$
              Z_B=((T+m)(H+n)+U_B)P_B+K v_0 .
$$
Take $P_B-T$ on $H,X^4,X^2,X,1$ from
$\pm K/u^2,y_1,y_2,y_5,y_3$, using both discrete signs.
Take $U_B$ on $T,H,X^4,X^2,X$ from $y_4,y_6,y_7,y_8,y_9$.
Here $K$ has weight eight and $K/u^2$ has weight four.
The two signs cover both nonzero choices of the corresponding
ordinary B coefficient. That coefficient is unrestricted in
the true B chart.

**A.** Expand $n=n_L L+n_2 X^2+n_1^x X$. Put
$$
 \phi=X^4+(n_L/u)X^2+(n_1^x/u^2)X,\qquad
 Z_A=(\phi(T+m)+C_A)^2-K(T+B_A)^2+K v_0 .
$$
Take $B_A$ on $H,X^4,X^2,X$ from
$n_2/u,y_4,y_6,y_9$. Take $C_A$ on
$T,H,X^4,X^2,X,1$ from $y_1,y_2,y_3,y_7,y_5,y_8$.
This uses the standard mean form of A. After an opposite
constant shift the half-difference has zero constant, and
generically a nonzero $T$ entry, whose square is $K$.
The effect of that shift on the final old readout is free.
The square difference represents one final product when $K>0$.

In each case the lower 23 parameters following the prefix
are independent. Indeed $m,n,K,v_0$ supply 14 of them
by an invertible change for the indicated guards and signs,
and the nine entries just listed supply the rest. Conversely
choose these entries to realize arbitrary ordinary lower
parameters. The second mark at the upper level may be any
other true mark with different twentieth position, and the
nine rows can always be set by the linear pivots. These
choices amount to genuine ordered data whenever the two true
upper signs hold. There is no claim of a continuous selection
of the second mark over all scalar targets.

Let $\mathcal J_{\rm match}$ be the real ordinary pairs
of (4) satisfying (3). For $i=A,B,C$, the Euclidean closure
of the image of $Z_i$ on this set, using the two choices
in B, is exactly the centered monic lower chart closure.
One inclusion follows from genuineness on the matched set.
For the other, ordinary upper points are dense in the open
positive-sign parameter set. The preceding arbitrary
coordinate assignment gives every lower program with the
specified generic guards before shrinking the upper open.
Approximate such a lift by points of the smaller upper open,
using the continuity of the descending construction.
The remaining ordinary lower exclusions are themselves
proper algebraic conditions and may be approached by true
ordinary parameters. The same reasoning gives actual lifts
over a general lower program by dimension of the 18 unused
free coordinates.

Thus for example the distance in the original raw norm to
the closure of the full dominant lower chart list is
$$
       \inf_{\substack{(Y,Y')\in\mathcal J_{\rm match},\
                i=A,B,C,\ \lambda\ne0,\ t\in\mathbb R}}
                \|Z-\lambda Z_i(Y,Y')(X+t)\| .
$$
Its maximum over the unit sphere is comparable to the full
six-product error by [SEVEN-COMPETITION §1](SEVEN-COMPETITION.md). This reverse
formula uses two constrained upper scalar values sharing one
coefficient label, and has no lower inverse test. The common
label restriction remains an extra condition beyond separate
scalar coverage by seven products.

## 4. A global obstruction to deletion of the one label test

In every prescribed pair of sign chambers for $K_1,K_2$
there is a relatively open set of real ordinary pairs in
$\mathcal J$ on which the **entire real line**
$$
                                 Y+tS,\qquad t\in\mathbb R
$$
has regular seven-product programs, and all four descending
polynomials of §3 (counting both B signs) have regular
programs in all of A, B and C individually.
In a wrong-sign chamber even the two endpoints of (4)
fail the common-label test in closure.

For the proof choose $H=X^8+X^6+X^3,\ L=X^4$, arbitrary
nonzero signed $K_i$, and $n_1^x=0$ in the first mark.
Take distinct positions and bounded remaining parameters.
Here $u=1,h=1$. The upper ordinary third and fifth drops
are $0,4$ throughout the line, because $S$ has degree 24.
The four lower third drops are all zero and the fifth drops
are $2,3,3,3$ respectively, by the A and B,C head formulas.
This starting point need not satisfy the later open conditions.
On a compact parameter neighborhood both upper tails are
uniformly regular by [ALL-LINES](ALL-LINES.md), since the varying row 24
has slope one and the lower varying rows are bounded by a
constant times $1+|t|$. On the remaining compact interval,
as well as on the four lower polynomials, all coefficients
stay bounded and all fifth drops stay bounded away from zero.
Make $v,e,n_1^x$ small so that the upper and lower third drops
are tiny and nonzero. These drops are $4v+3e,\ 3v+2e,$
and $2(v+e+n_1^x/u^2)$. The resulting nonempty real open
set satisfies [THIRD-DROP](THIRD-DROP.md) simultaneously for the indicated
charts. Intersect further with the ordinary open conditions
using dominance and irreducibility, as in DOUBLE-C-TRANSFER.
The scalar tests therefore hold, whereas a negative $K_i$
prevents (3).

In particular this compares individual open real scalar conditions
on a full joint incidence and still leaves a genuine joint
obstruction. It does not give an implication between the two
unconstrained scalar errors. Different matched upper pairs can
lead to the same descending target.

## 5. Ascending from exactly the same pair

Write $c=Y_0$ for the constant coefficient. Put
$$
 D\in T+\langle H,E\rangle,\qquad
 N=D(Y-c)+\alpha S+\frac{c}{u^4}G .                               \tag{6}
$$
These are just six new scalars, the five lower coefficients
of $D$ in the given basis and $\alpha$. The weight of $c/u^4$
is $44-8=36$, the correct shift from 20 to 56. By §2 the
formula is rational on the pair, although using the program
coordinates avoids the expense of recovering $G$ from scalar data.

For any matched ordinary pair, both $S$ and $G$ are in
the same six-product space and $D$ in the four-product space.
Hence (6) has a real program. In the opposite direction take
a general history-39 program in the form $D\widetilde Y+W$
of [JOINT-44-24 §1](JOINT-44-24.md), where $\widetilde Y$ has degree 44 and
zero constant. Choose either of the two marks to come first,
and expand the completely free last readout as
$$
              W=\alpha P_1+\beta G+v,\qquad v\in V .
$$
For $\alpha u\ne0$ set $v_0=v/\alpha$, $c=\beta u^4$,
$Y=\widetilde Y+c$ and $Y'=Y+P_1+v_0$. This gives (4) and
recovers $N$ exactly in (6). No residual constraint was imposed
on the seven-product coefficients. In particular the free
constant and the free twentieth coefficient are exchanged
by an invertible change on the indicated open set.
The source has $49+6=55$ parameters as required. The eighth
readout can use $\widetilde Y$, with no constant restriction
on the seven-product operand before the shift. Varying all
true ordered parameters permits the excluded guards to be
approached by general true data, which gives equality in closure.

The first projection itself gives the seven-product closure,
by adding an arbitrary marked readout. Consequently all the
distance formulas in §§1–5 can use **one common penalty**.
Let $K_i$ now denote a receiving cone closure with index
$i=6,7,39$, using all dominant charts at six and seven. To
avoid any ambiguity, here $K_i$ with a budget or history
subscript is unrelated to the mark coefficients $K_1,K_2$.
Let $P$ range over $Z_A,Z_{B,+},Z_{B,-},Z_C$ for 6, $Y$ for 7,
or (6) for 39. Take $a\ne0,b\in\mathbb R$ and $R=aP(X+b)$.
Then
$$
 \operatorname{dist}(f,K_i)=
  \inf_{\mathcal J,\,P,\,a,b}
  \left(\|f-R\|+\|R\|\frac{B(Y,Y')}{r(Y,Y')}\right).                \tag{7}
$$
The infimum uses the whole ordinary **real** incidence, including
wrong signs. Include the six free controls in (6) when used.
Here $B,r$ are (2),(3) of [ONE-LABEL §4](ONE-LABEL.md). The proof there
applies verbatim, since the ordered geometric comparison over
the pair in (4) has exactly the same unique common label by
the two variations of §2. In particular arbitrarily ill-conditioned
sequences cannot lower the cost in (7) by a false match.

One may even replace $B/r$ by a quantity using only the first
probe and the number in (5). In the notation of ONE-LABEL,
take $L_{44}(Y,[1:u])$ divided by the smaller of the ordinary
ball radius at $Y$ and $\delta_1/(1+M)$, where $\delta_1$
is the minimum chordal distance of the prescribed value to
a **different geometric label** at $Y$. The same continuation
argument applies. Neither formula claims that scalar density
alone gives the prescribed label.

## 6. Supplementary check

[common_label.py](common_label.py) verifies the two endpoints, the nine pivots
and the head triples for every pair of mark signs at one rational
input. It also checks the readout conversion in (6) exactly.
See [common-label-replay.txt](common-label-replay.txt). The generic claims use the proofs
above and the geometric results cited there.
