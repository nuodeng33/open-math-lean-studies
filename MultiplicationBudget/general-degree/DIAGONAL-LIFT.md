# A real lift with prescribed upper coefficients from a pair of equal limiting factors

**Theorem.** For every integer $d\ge4$ use $d+2$ products and
degree $8d$. Give the monic centered coefficients from $8d-2$
through $2d-1$ general real values. Then every prescribed value of
the additional coefficient $2d-3$ occurs with those same high rows.
The coefficients in
$E=\langle1,X,\ldots,X^{d-2},X^d\rangle$ can also all be prescribed.
The solutions are actual real programs. They can be chosen regular
for this projection, with an arbitrarily large positive or negative
mean constant. General means outside a proper algebraic set of the
high data only.

In particular at six products and degree 32, **only the two
coefficients at 6 and 3 are left unspecified** in centered coordinates.
The real construction uses the A history. No bounded choice of all
the parameters is required. This is a projection of the exact image.
It does not supply either density or a two-coefficient error bound
for the full image. In fact the construction below can send the
unspecified coefficients to infinity.

## 1. Producing the input space

Write $E_+=E\cap X\mathbb R[X]$. Prepare E in $d-2$ gates by forming
the powers through $d-2$ and multiplying $X^{d-2}$ by $X^2$.
Any monic degree-$2d$ polynomial H with slot $2d-1$ zero is obtainable
in one further product modulo E. To see this, take
$D=X^{d-2}+sX$ and $J_0=[\sqrt{H+D^2}]_+$. This monic polynomial
belongs to E and is independent of s, since the s-dependent terms
first occur at $d-1$. Choose s so that $H+D^2-J_0^2$ has zero slot
$d-1$, possible with multiplier 2. Now $(J_0-D)(J_0+D)$ gives H
modulo E. A further product $T=HL$ for monic $L\in E_+$ supplies
the required space $\mathcal V=E+\langle H,T\rangle$. The final
two gates will be the A ending of [the conditioned transition](CONDITIONED-TAIL.md).

## 2. A coordinate choice that includes the diagonal

Let $Y=S^2+R$, with $S=[\sqrt Y]_+$ the polynomial part of the
monic Laurent root and $\deg R\le4d-1$. Set $\tau=R_{4d-1}$.
Giving the high data is equivalent to giving the centered monic S
and the coefficients of R from $4d-1$ through $2d-1$.
The residue is always the coefficient at $X^{-1}$.

Choose monic $L,e\in E_+$, allowing equality. Take
$$
 h=\operatorname{res}(S/(L^2e)),\quad
 h_e=\operatorname{res}(S/(Le^2)),\quad
 \gamma=\frac{\operatorname{res}(S/(Le))-\omega h}{h_e}
$$
with $h h_e\ne0$ and $\omega$ free. Put
$$
 J=(L+\omega)(e+\gamma),\qquad H=[S/J]_{>0},\qquad G=HJ .
$$
The positive part omits the constant. In the inverse expansion of
$S/J$, the second-order terms have degree zero and a missing next
slot, and higher terms have degree at most $-d$. Consequently the
definition of $\gamma$ gives $\operatorname{res}(S/J)=0$.
Similarly $\operatorname{res}(H/L)=h$ and
$\operatorname{res}(H/e)=h_e$. This solves the high equations
without dividing by a coefficient of $e-L$.

With $K>0$ use $T,\mu,\delta,V,F,D,M_0$ of
[CONDITIONED-TAIL §2](CONDITIONED-TAIL.md#2-a-without-choosing-roots-of-a-preliminary-factorization)
and put $M_*=G+V$. Set
$$
 b_i=\psi_i\big(D-(L+\delta)M_0\big),\qquad
 \psi_i(f)=f_i-L_i f_d .
$$
Let $t=1/c$ be the inverse mean constant. The equations for the
high rows are exactly
$$
 \begin{split}
  2(\omega-\delta)(e_i-L_i)&=t b_i,\qquad 1\le i\le d-2,\\
  \operatorname{res}(F/T)&=0,\qquad \operatorname{res}(F/H)=0 .
 \end{split}                                                       \tag{1}
$$
For nonzero t the first line and the T residue are the previous
quotient equations with the T readout removed. They match through
degree $2d+1$. The H readout fixes degree $2d$, and the H residue
then fixes $2d-1$, since all terms on the right of (2) in that
note have zero residue after division by H. In particular (1) uses
only the high data.

Let $\mathcal P$ subtract the T and H coordinates at their pivots
and take the rows $2d-2,\ldots,d+1,d-1$. Compute with those target
rows temporarily zero. Put
$$
 m=t M_0-2e,\qquad
 g=\mathcal P\left(t^2F-2t M_*-1-tH(L+\delta)m+\frac{m^2}{4K}\right).
                                                                    \tag{2}
$$
This is the scaled target minus output. On the high equations
the generated low entries therefore equal $-g/t^2$.
Every expression is regular at $t=0$ under the stated nonzero
conditions. For $t\ne0$ the last product has mean $M_*+1/t$ and
half-difference $\sqrt K(T+\delta H-m/(2Kt))$. The preceding
degree-$4d$ product is available by the linear recovery with $h_e\ne0$
in [SHARED-PREFIX §6](SHARED-PREFIX.md#6-a-generic-separating-label-across-the-three-endings).

## 3. The central identity

At $e=L$ introduce the quantities
$$
 h=\operatorname{res}(S/L^3),\quad B=\operatorname{res}(S/L^2),\quad
 C=\operatorname{res}(S/L),\qquad R_j=\operatorname{res}(R L^j/S)
 \quad(j=1,2).
$$
Here $R_j$ means a residue, not an ordinary coefficient.
The last two equations of (1) simplify to
$$
 \begin{aligned}
 h\,\operatorname{res}(F/H)&=\Gamma=hR_2+B R_1+\tau C,\\
 4Kh\,\operatorname{res}(F/T)&=\mathcal Q
    =-h^2K^3+(B^2-4hC)K^2+(4hR_1+2B\tau)K+\tau^2 .
 \end{aligned}                                                       \tag{3}
$$
In particular $\Gamma$ is independent of both K and $\omega$.

For the calculation put $s=B/h$, $Z=[H/L]_{>0}$, $u=\tau/h$,
$D'=S-G$. Then $\omega+\gamma=s$, and
$$
     \mu=u-sK,\qquad M_*=S-S(0)+(KH-uZ)/2 .
$$
Indeed $\operatorname{res}(Y/G)=\tau$ since $(D')^2/G$ has the
missing next slot, and $T^2/G=H-sH/L$ up to degree zero with
no residue in the error. Division now gives
$$
 \operatorname{res}(F/T)=R_1+s\tau-KC+hK\delta^2-hK^2/4.
$$
Here $R/(HL)=(R/S)(J/L+D'/(HL))$ and
$\operatorname{res}(SZ/(HL))=0$ by the gaps of $D'$ and Z.
Likewise
$$
 \begin{aligned}
 \operatorname{res}(F/H)
    &=\operatorname{res}(R/H)+u\operatorname{res}(D'Z/H),\\
 \operatorname{res}(R/H)
    &=R_2+sR_1+\tau(\omega\gamma+D'_{2d}),\\
 C&=\omega\gamma h+\operatorname{res}(D'/L)
    =\omega\gamma h+\operatorname{res}(D'Z/H)+hD'_{2d}.
 \end{aligned}
$$
Combining proves (3).

At $t=0$ and $e=L$ the row $2d-3$ of (2) is
$$
               g_{2d-3}=(4L_{d-3}-S_{4d-3})/K .                   \tag{4}
$$
In fact $g=\mathcal P(L^2)/K$, and the first two lower slots of H
come from $S/L^2$ before taking its positive part.

## 4. A simple real zero of the central equations

Put $y=S_{4d-3}$, assume $\tau\ne0$ and impose $L_{d-3}=y/4$
to kill (4). Take one more variable as follows.

* For $d=4$ set $L=X^4+kX^2+(y/4)X$. Then h is the constant
  $S_{11}-3S_{14}y/4$. The polynomial $\Gamma$ in k has degree
  five and leading coefficient $\tau y/2$ for general data. Indeed
  B has degree at most three in k, $R_1,R_2$ at most one and two,
  and $[k^5]C=6(y/4)-y$ by the reciprocal expansion.
* For $d\ge6$ set
  $L=X^d+(y/4)X^{d-3}+\ell X$.
  The degrees of $h,B,C$ in $\ell$ are at most $1,2,3$ respectively,
  by taking coefficients at drops $d+1,2d+1,3d+1$ in the three
  reciprocals. The leading coefficient of $\Gamma$ at degree
  three has slope $-\tau$ in $S_{4d-4}$. Indeed the cubic term
  of C is $-\operatorname{res}(S X^3/(X^d+(y/4)X^{d-3})^4)$,
  whereas the linear term of h and the quadratic term of B
  involve only drops two and three. In $R_1,R_2$ the leading
  coefficients in $\ell$ involve drops at most two of S. Hence
  the degree is three for general data.
* For $d=5$ take
  $L=X^5+kX^3+(y/4)X^2+v k^2 X$ with k large positive.
  The coefficient of $k^8$ in $\Gamma$ is
  $\tau(1-7v+15v^2-10v^3+v^4)$. This follows by taking the
  coefficient of $z^8$ in $1/(1+z+vz^2)$. All other terms
  have lower k-degree: $h,B$ have degrees at most three and
  five, and $R_1,R_2$ at most two and four. At $v=0,1/3$ the
  parenthesis has opposite signs. Thus for large enough k
  there is a real zero between those endpoints.

In the odd-degree cases existence follows immediately. Here are
the genericity checks in all cases. In the one-variable polynomial
$\Gamma$, the coefficient $S_{d-1}$ is present only as the additive
term $\tau S_{d-1}$. This uses that $R_1,R_2$ only use the highest
$2d+1$ slots of S. Therefore for general data the roots are simple
and avoid every zero of h, which is not identically zero (its
constant part in the coefficient $S_{3d-1}$ has slope one).
At d equal to five the same statements hold for general k.
For general data only finitely many k must be avoided, since a
nonzero polynomial in the data and k remains nonzero as a polynomial
in k off a proper algebraic subset of the data.

The cubic $\mathcal Q$ can also be taken simple at all these roots.
The incidence $\Gamma=0$ on the indicated open is irreducible by
solving for $S_{d-1}$. Keeping the other data fixed, vary the
ordinary coefficient of R at $3d-1$ to change $R_1$, then the one
at $2d-1$ to change $R_2$, adjusting $S_{d-1}$ by the equation
$\Gamma=0$. These do not affect h or B. Thus $R_1,C$ are free
and the two middle coefficients of $\mathcal Q$ can be varied
independently. Its discriminant does not vanish identically, since
both can be set to zero. The failure locus projects to a proper
algebraic subset by generic finiteness of the root calculation.
For d equal to five one includes k in that base as above.

Choose such a real intersection. The value $\mathcal Q(0)=\tau^2$
is positive and the leading coefficient is $-h^2<0$, so an odd
number of positive roots occur. Choose one. Put
$\delta=(B-\tau/K)/(2h)$, then choose a finite
$\omega\ne\delta$.

## 5. Actual finite programs

Use as variables the $d-2$ coefficients of $e-L$, the two selected
coefficients of L (use v for the last one at $d=5$), and K.
Consider (1) together with $g_{2d-3}+t^2\eta=0$, where $\eta$ is
the prescribed coefficient. At $t=0$ we have a solution. The
first $d-2$ pivots of the linearization are $2(\omega-\delta)$.
On the diagonal the other three equations are (4), $\Gamma=0$
and $\mathcal Q=0$ up to nonzero factors. They are triangular
in this order with nonzero derivatives just proved. The implicit
function theorem provides actual solutions for every sufficiently
small nonzero t of either sign, for each real $\eta$. The permitted
size of t may depend on $\eta$. The same argument gives smooth
dependence on the prescribed target coordinates locally, proving
regularity of the projected map. The four-gate prefix in degree
32 is a particular case of §1.

At the central solution $h\ne0$, so $L^2-H$ cannot belong to E,
since division by L would then give zero residue. Hence some
unmatched coordinate diverges as $t^{-2}$ along this particular
limit. It cannot itself prove full density by taking $t\to0$.

For an exact check of (3) and the coefficient extractions in §4,
run [diagonal_check.py](diagonal_check.py) with SymPy 1.14.
The [replay](diagonal-replay.txt) samples the three cases. The
argument above proves the result for all d without interpolation
in d. The case $d=4$ admits more general projections through
the projective curve of directions.
