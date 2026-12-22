# A signed intersection for the square of $Q^4+D$ at degree 32

This audit uses [NEGATIVE-A-32](NEGATIVE-A-32.md), in particular its
equations (4)–(9) and the physical recovery in §§1–2. The computation
starts with [the bivariate nilpotent check](negative_a32_check.py).
The [new script](square_signed32_check.py) and [replay](square-signed32-check.txt)
verify the change in the equations, the real cuts and the endpoint coefficients.

**Claim.** For any fixed $D\in\mathbb R$, at $(Q^4+D)^2$ with $Q$ a
real monic centered quartic, the six-product conclusion of NEGATIVE-A-32
holds. General directions admit a neighborhood and a two-sided punctured
radial interval of interior points. For $D<0$ there are at least two
distinct regular choices in the A chart. The proof uses no other budget.

## 1. The constant shift

Use $l=Q$, $U^4=0$ and the labels $(b,c,w,x,y,z)$, with no factors of
two in b and c beyond the displayed formulas. Put
$$
 \begin{aligned}
 S&=l^4+\rho+U^3(3l^2/2+bt l+ct^2),\qquad \rho=Dt^4,\\
 R&=U^3(wt^3l^3+xt^4l^2+yt^5l+zt^6).
 \end{aligned}
$$
In (4), adding $\rho$ to $S$ leaves the quotients by $e,e^2$ and the
specified high remainders unchanged. Thus P and $Q_*=[P^2/S]_+$
are unchanged. In fact $Q_*-Z$ belongs to $\langle1,U,U^2,l\rangle$
by taking just the coefficients of $l^3,l^2,l$ in P. The term
$-\rho Q_*$ in $D_2$ does not reach slots 13 or 14, so N of (4) stays
unchanged while M gains $\rho$. Consequently
$$
 R_0(\rho)-R_0(0)=-\rho Q_*-2\rho(g-1/8).
$$
In the seven equations only the term involving $P_*$ changes.
It becomes $P_\rho=P_*-\rho$. Thus row two of (9) gains $\rho n$.

Set $G=fd,\ C=f^3$. On the negative branch of (7) one still has
$W=rf,\ A=rd+\nu f^2$ and (8) for the unshifted quantities. In these
coordinates
$$
 n=-(2+4\nu)C-(12j+8r)G-3j/2-(bt+wt^3)/2 .
$$
Use rows one and three of (9) to solve for $C,G$. Denote the determinant
of these rows in these columns by K. Write $B,A_0,N_0$ for the resulting
row four, **unshifted** row two, and n. We seek a common real zero of
$$
               B(j,t),\quad A_D(j,t)=A_0(j,t)+Dt^4N_0(j,t).
$$
The symbols $B,A_D,N_0$ here denote residuals after this elimination.
For $z\ne0$ the first has degree six in t with leading coefficient $rz$
nonzero for all $j>0$.

## 2. Exact finite cuts

K has no zero on the negative branch. The functions $B(j,0),A_D(j,0)$
have exactly one positive zero each. These fall respectively in
$(.133,.134)$ and $(.128,.129)$. These facts are independent of the labels.

Here are details of the sign certificate. Clear the rows of (9) by
$H^4,H^4,H^4,H^5$ and n by $H^3$, with $H=2g-2j^2-1$. Take the
two-row determinant and the two augmented three-row determinants for
the constant terms. Remove powers of H and j as in the script. For
each polynomial P obtained this way, the last two subresultants with
$F(j^2,g)$ are $a(j)g+b(j)$ and the resultant in j. At any positive
resultant root the leading coefficient of F in g is nonzero, so a
finite common root exists. The script isolates every positive resultant
root and checks that neither a nor b has a zero on its isolating interval.
The common g is negative precisely when $ab>0$.

| Quantity | Resultant degree | $\lfloor1000j\rfloor$ for $ab<0$ | For $ab>0$ |
|---|---:|---|---|
| K | 66 | 128, 248, 266 | none |
| $B(j,0)$ | 92 | 122, 249, 255, 566 | 133 |
| $A_D(j,0)$ | 82 | 64, 177, 249, 267 | 128 |

Each last-column entry gives an upper bound on the zeros of our
chosen branch. The endpoint terms in §3 give $B(j,0)>0$ near zero
and $B(j,0)<0$ near infinity. For $A_D(j,0)$ the signs are reversed.
Thus both candidate crossings occur. At the unique zero $j_B$ of
$B(j,0)$ one has $A_D(j_B,0)>0$.
In particular a common zero requires $t\ne0$.

## 3. The two ends

The replay gives the leading terms in the seven columns
$1,bt,ct^2,wt^3,xt^4,yt^5,zt^6$. After extracting a power of j,
each entry is analytic in $j^2$ or $j^{-2}$ at the corresponding end.
Only $g=-2j^2+O(j^4)$ and $g=-1+5/(4j^2)+O(j^{-4})$ are needed.
The script checks the first nonzero term by direct coefficient
extraction. In particular $K\to-3/2$ and $K\sim-4j^2$ respectively.

For each section with no common real zero and $B(j,0)\ne0$ use
$$
 I(j)=\sum_{B(j,t)=0,\ t\in\mathbb R}
         \deg_t(B)\operatorname{sgn}(tA_D(j,t)).
$$
Sum over distinct real roots with the local real mapping degree.
Throughout assume $byz\ne0$ and exclude the additional proper
algebraic conditions indicated below.

As $j\downarrow0$ the coefficientwise limits are
$$
 B/j\to3/16-ct^2/4-xt^4/2-3zt^6,\qquad
 A_D\to t(1-8Dt^4)(-3b/16+wt^2/16-yt^4).
$$
Assume the first polynomial is squarefree and coprime to the second.
For every fixed D these are proper exclusions by varying $c,x,z$.
Real roots occur in opposite pairs whose contributions cancel, so
$I(0+)=0$.

As $j\to\infty$ the six roots of B have the following scales. All
limiting nonzero roots in their scales are simple. The displayed
limits also hold at the converging scaled roots.

* At $t=u/j$, $B/j^3\to4bu-12$ and $A_D/j^3\to45/2-9bu$.
  The root near $u=3/b$ contributes $-1$.
* At $t=u\sqrt j$, $B/j^{9/2}\to4u(b-yu^4)$. The four roots of
  $u^4=b/y$ are treated by the cancellations
  $$
    (A_0+9B/4)/j^4\to (9/2)u^2(c-zu^4),\qquad
    (N_0+B/(2j^2))/j^2\to u^2(c-zu^4).
  $$
  On the roots of B, $A_D/j^4$ tends to
  $(9/2+Du^4)u^2(c-zu^4)$. Exclude
  $(9y+2Db)(cy-zb)=0$. The real roots, if present, occur in a pair
  with the same signs of $B_t,A_D$ and opposite t, hence cancel.
* At $t=uj$, $B/j^7\to-2u^5(2y+zu)$, $A_0/j^7\to9yu^5$,
  $N_0/j^5\to2yu^5$. At $u=-2y/z$ the derivative in u of the first
  limit has sign y. The last root contributes $\operatorname{sgn}D$
  for $D\ne0$ and $+1$ for $D=0$.

It follows that $I(+\infty)=0$ for $D\ge0$ and $-2$ for $D<0$.
For comparison the sign of the ordinary resultant of degrees nine
and six for $D\ne0$ is positive near zero and $-\operatorname{sgn}D$
near infinity. At zero the product of the limiting $A_D$ over the
six roots has the sign of $-1/(16z)$ by pairing opposite roots.
At infinity it has sign $D/z$ by the three groups above. The factor
$(rz)^9$ contributes the sign of $-z$ at both ends.

## 4. The forced jump and its signed multiplicity

If there is no common real zero, the only possible change of I is at
$j_B$. Indeed on compact positive j intervals no roots can escape,
and near any other real cluster the sign of $tA_D$ is constant.
The sum of the local degrees on a small interval with endpoints
nonzero for B is half the right endpoint sign minus half the left one.

Near $(j_B,0)$ choose a short interval $[-e,e]$ where $A_D>0$ and
with B nonzero at both ends. The contribution there is exactly
$$
 \tfrac12(\operatorname{sgn}B(j,e)+\operatorname{sgn}B(j,-e))
                   -\operatorname{sgn}B(j,0).
$$
It jumps by $+2$, even if the root in t is multiple.
This contradicts §3 for either sign and also for zero.

For the regular labels justified below, each real intersection contributes
a jump of
$$
      2\operatorname{sgn}
       \big[t(B_t(A_D)_j-B_j(A_D)_t)\big].
$$
At $B_t\ne0$ this follows by differentiating along $B=0$. If $B_t=0$,
add a sufficiently small multiple of $t-t_0$ to B locally at that
intersection. The determinant stays nonzero and the isolated zero
persists alone on a sufficiently small rectangle by the inverse function
theorem and compactness off a smaller neighborhood. On its two section
edges the signed counts are unchanged by conservation of local degree.
This proves the formula there as well. The same local argument separates
simultaneous jumps at different t. Thus the sum of the displayed signs is
$-1$ for $D\ge0$ and $-2$ for $D<0$.

## 5. Genericity and ordinary real programs

When $P_\rho\ne0$ use $j,t,C,G,b,c$ as in NEGATIVE-A-32 §6. Solve for
$w,x,y,z$ with pivots $P_\rho t^3/2,t^4,t^5,rt^6$.
When $P_\rho=0$ one must have $D>0$, and t is one of two choices at
each j. The second row requires $2\mu(r^2G+r\nu C)=0$ even for the
temporarily independent variables $C,G$. This follows by polynomial
identity, first for $C\ne0$. Hence G is determined by C, leaving
only $j,C,b,c,w$ before solving for $x,y,z$. This exceptional stratum
has image of dimension at most five.

On the first stratum exclude $C=0$, $r^2G+r\nu C=0$ and the two guard
zeros. Indeed $\lambda=\mu/P_\rho$,
$n=2\mu(r^2G+r\nu C)/P_\rho$, so both guards remain affine in $C,G$
with constant $3/2$. The critical values of the six-variable map and
these exceptional images lie in a proper algebraic subset by the same
semialgebraic argument as in NEGATIVE-A-32 §6. The invertible pivots
there and $K\ne0$ give regularity also in $(t,j)$. The regular preimage
is discrete and semialgebraic, hence finite. The sign change for
$t<0$ in §7 preserves $\rho=Dt^4$.

For the ordinary specialization let the direction be E. Write $e_i$ for
its coefficients of $X^3 l^i$ in the quartic basis. Making the perturbed
target monic and centered changes the seven entries to first order only
by replacing $e_3$ with $e_3-De_7$. Indeed
$((l^4+D)^2)'=8(l^7+Dl^3)l'$ and the centering shift to first order is
$-e_7/32$. With $\epsilon^3=\sigma e_6/3$ at radial parameter $\sigma$,
the limiting normalized six labels of $U^3$ below $3l^6$ are
$$
 (2b,2c,w,x+3D,y+2Db,z+2Dc)
       =3(e_5,e_4,e_3-De_7,e_2,e_1,e_0)/e_6 .
$$
They vary freely for $e_6\ne0$. This triangular change preserves
genericity. The persistence and density-one argument is now exactly that
of NEGATIVE-A-32 §§1–2. For distinct intersection pairs $(j,t)$ the
pure $l^3,l^2$ coefficients of the unscaled N at the limit, after fixing
the positive sign of its leading coefficient, are
$(1/|t|,\operatorname{sgn}(t)j/t^2)$. They distinguish the choices
even after exchange of the final factors and stay separated under small
perturbations.

Run `python -B square_signed32_check.py` beside
[negative_a32_check.py](negative_a32_check.py) with SymPy and python-flint.
The proof and the computation are classical. They do not establish
density at every polynomial of degree 32.
