# One rational divisor for three simultaneous plane tests

This verifies the three regular intersections used in
[the uniform divisor theorem](UNIVERSAL-DIVISOR.md). It uses
[the real weak lift](LOG-CONE-44.md), [the first marking](LOG-MARK-44.md),
[the second position](LOG-PAIR-44.md) and
[the eight-product test](DOUBLE-CROSSING.md).
The standard-library verification is [rational_multiplier.py](rational_multiplier.py).
A separate calculation in [universal_divisor.py](universal_divisor.py)
uses python-flint. The [replay](universal-replay.txt) runs the former
as the first step of [the second-order check](multiplier_second.py)
and the latter independently. Assertions must be enabled.

## 1. Systems and the three results

The fixed polynomial is
$$
 D(X)=X^{12}+10^{-3}\sum_{j=0}^{10} d_jX^j,\qquad
 (d_{10},\ldots,d_0)=(-131,704,928,558,401,410,2305,459,-3633,3317,2693).
$$
Use $\operatorname{cen} F(X)=F(X-F_{n-1}/n)$ for monic degree $n$.
Work in the following row and variable orders.

* **two**, variables $(d,e,c,a,\lambda,t,u,k)$. Set
  $Y=\operatorname{cen}(D(X)(X+t)^{32})$ and
  $N=\operatorname{cen}(D(X)D(X+u)(X+t+u)^{32})$.
  Use the two cone rows, three marking rows, normalized plane, then
  both degree-56 rows below.
* **one44**, variables $(v,k)$. Use just the degree-56 rows with
  $N=\operatorname{cen}(D(X)(X+v)^{44})$.
* **one32**, variables $(d,e,c,a,\lambda,t,k)$. Use the two-system
  with $u=0$, first omitting its normalized plane. Then solve this
  plane by adding an independent quartic to the original input.

The exact center numerators are in the checker. Every coordinate has
denominator $2^{248}$. Some *strict* bounds on the Jacobian determinants
follow. All of them apply to whole cubes of radius $2^{-100}$.

| System | Full | First five by first five | Last two by last two |
|---|---:|---:|---:|
| two | $(-1067844.262664,-1067844.262663)$ | $(-6.354931,-6.354930)$ | $(-1031.910559,-1031.910558)$ |
| one44 | $(1988.163067,1988.163068)$ | — | $(1988.163067,1988.163068)$ |
| one32 | $(12268.299614,12268.299615)$ | $(-5.935877,-5.935876)$ | $(-2066.805232,-2066.805231)$ |

For **two** the six by six block, ending with $t$, is in
$(1034.822499,1034.822500)$. Both block triangular factorizations agree
with these signs. In **one32**, the initial plane value lies in
$(0.103499,0.103500)$. Set $c_Y=-32t/44$. Adding $b(X+t)^4$ in the
input changes $Y_{16},Y_{15}$ by $b,b(16c_Y+4t)$, respectively.
The first coefficient is invisible. The second one has plane weight one.
The entire added degree in $N$ is 28. Thus
$$
 b=\frac{11\mathfrak l}{84t}\in(290.689936,290.689937)
$$
imposes the normalized plane exactly. All first five and last two rows stay
unchanged. In differentiating the plane on the moving family the adjusted
target is held fixed. The checker discards the adjustment gradients and
also checks consistency with the initial five partial derivatives.

## 2. Arithmetic and row correspondence

All interval endpoints are multiples of $2^{-248}$. Addition is exact,
multiplication uses all four endpoint products with outward floor and
ceiling, and reciprocal first excludes zero then reverses the endpoints
with outward rounding. The first jets use the product and inverse rules.
The monic square-root coefficients at infinity are recovered by
$2s_i=f_i-\sum_{0<j<i}s_js_{i-j}$. Formal Laurent division and
ordinary Euclidean division always use monic divisors. The input leading
coefficient and the vanishing first drop are polynomial identities,
including after differentiation.

In each case let $F$ be its square system, $q$ the specified dyadic center
and $B$ its closed cube. Let $C$ be the **exact rational** inverse of
the midpoint matrix of the enclosure of $F'(q)$. The checker proves
$$
 \|CF(q)\|_\infty<2^{-180},\qquad
 \sup_B\|I-CF'\|_\infty<2^{-60}.
$$
The matrix norm takes maximum absolute row sum. Thus $x-CF(x)$ contracts
the cube strictly into itself. Its fixed point is the unique zero there.
All determinant tests use interval Gaussian elimination with nonzero
pivots. Printed bounds are obtained by integer floor and ceiling with one
additional unit before division, hence both endpoints are strict.

The first five rows in **g7** are LOG-CONE-44 (1) and LOG-MARK-44 (3).
The canonical $G$ is $[S]_+-\mathrm{res}(S)\psi/h$. To get the two
vectors $p,q$ subtract $H^2(L+n)$, then the multiple of $HL$ and
the multiples of $HX^2,HX,H$. The residual row seven vanishes on the
cone. Its coefficients at six and five give $q=(i,j)$. The three
coordinates after LOG-MARK-44 (2) are read at $6,5,3$ after reducing
by $H$ and subtracting $e B_1+d B_2$ at the third. This defines analytic
extensions off the cone, sufficient for the implicit equations. The
last row is exactly LOG-PAIR-44 (2), including $h/\det((U,D),q)$.
Only $Y_{44},\ldots,Y_{15}$ are required. The vector-row determinant
in $(a,\lambda)$, the marked determinant, $h,\Phi,a_0,\lambda$,
$\lambda^2-a,\det((U,D),q)$ and the first component of $w_*$ all
exclude zero. The limiting second-position parameters are
$$
 \alpha=\tau_0(\rho U-A_2)/w_{*,1},\quad
 a_\infty=-\alpha/2,\qquad
 b_\infty=-2(\tau_0\rho+\alpha q_3/h).
$$
The intervals for $a_\infty,b_\infty$ are strictly negative at both
centers. The moving-plane derivative in §3 excludes zero as well.
These local checks supply the smooth curve, simple mark and all three
line exclusions directly. No genericity assumption on the chosen target
is used in place of those checks.

In **g8** we use the internal names $R,A,B,C,D,E$ of DOUBLE-CROSSING,
where its internal $D$ differs from the fixed multiplier of §1. Obtain
$R=[N^{1/8}]_+$, divide $(N-R^8)/4$ by $R^4$, and successively divide
its quotient by $R$ twice. This gives $AR^2+BR+C$. Euclidean division of
$A^2$ by $R$ gives quotient $D$ and remainder $E$ without padding either
polynomial at its low end. Use $D_B=[AB/R]_+$ and $D_D=[AD/R]_+$.
The two equations are
$$
 r(k)-r=0,\qquad
 \sigma C-r\sigma E+u_B(k)\sigma D_B+u_D(k)\sigma D_D=0.
$$
The projections are DOUBLE-CROSSING §4, and the rational functions are
§§5 and 10 there. The determinant of (26), $A_6,\kappa,\Delta$ exclude
zero. Also $0<k<1/8,\ r<1/3,\ \sigma D_D/\Delta>1/2,\ r'(k)>0$.
The derivative sign and the single turning point proved in §10 select the
smallest root. The required data stop at degree 31. In particular changes
below degree 31 are invisible in these two equations.

## 3. Actual derivative of the normalized plane

Here $D$ in $(U,D)$ is the scalar of LOG-MARK-44. Put
$\epsilon=\tau z$ and freeze the moving foot
$\theta=(d,e,c^\flat,a,\lambda)$ temporarily. The actual quartic
denominator is $W+\epsilon$ with $W$ the foot denominator. Through
first order in $\epsilon$, LOG-PAIR-44 (9) and the canonical choices
of rows 8 and 0 of LOG-CONE-44 §5 yield
$$
 \widehat G=G+\epsilon G_1,\qquad
 G_1=\tfrac12\left(-H^2+
     ([X^8]H^2-[X^8]\,(S/W))H-[X^0]\,(S/W)\right).
$$
Indeed the triangular solve gives the derivative modulo
$\langle H,1\rangle$, and the two required rows of
$\sqrt{Y/(W+\epsilon)}$ have derivatives $-[X^j]\,(S/W)/2$.
Use $P=[YH/\widehat G^2]_+$, $\widehat F=[Y/\widehat G]_+$,
$B=\widehat G-HP$, $C=\widehat F H-\widehat G P$, and
$\ell(Q)=\mathrm{res}(HQ/\widehat G)$. With $C^-$ truncated to
degree 18, LOG-CONE-44 (9) and LOG-PAIR-44 (4) give the first jets
$$
 \tau=-\frac{\mathrm{res}(Y/\widehat G)}
                 {\ell(B)+(\epsilon/\tau_0)\ell(C^-)},\qquad
 \Psi=\mathcal T\left(\frac{Y+\tau H B+\epsilon H C}{\widehat G}\right).
$$
Insert $\Psi$ for $(A_2,A_3,A_5)$ in LOG-PAIR-44 (2), obtaining the
held-foot derivative $L_\epsilon$. At fixed foot the new $H^2$ term
does not vary $q,q_3,(U,D)$.

For the movement along the foot let $m=q/\lambda$,
$r_1=a_0/\lambda-1/2,\ r_2=1-a_0/\lambda$ and
$m'=-(r_2p+(r_2-r_1)m)/\lambda$. If $M$ is the derivative of the
six rows at the **fixed target**, solve
$$
 M_{1:5,1:5}\,\theta'=-
 (0,0,a m'_1,a m'_2,(p_1+2m_1)m'_2+(p_2+2m_2)m'_1)^T .
$$
The prime on the left is per unit $\epsilon$. In LOG-PAIR-44 the
independent parameter is $z$, giving
$$
 \dot{\mathfrak l}=\tau_0(L_\epsilon+M_{6,1:5}\theta').
$$
The checker obtains $(2.082568,2.082569)$ in **two** and
$(6.293401,6.293402)$ in **one32** after the quartic correction.
All targets with the same rows down to 15 have the same first-jet
test. The calculations use only the real local reconstruction.


## 4. Independent real-ball calculation

The second implementation uses 480-bit real balls and different
coefficient recurrences. It forms powers by logarithmic differentiation
of a unit series, obtains $A,B,C$ by long divisions against
$R^6,R^5,R^4$ in that order, and uses series of length two for
differentiation. The second system at 56 has the first row
$D_5(r-r(k))$ with $D_5=A_6^2$ and the second row divided by
$A_6$, using the trial $r(k)$ instead of $r$ in the subtraction.
This is a nonsingular row change at the common roots, so the last
block determinants are scaled by $-A_6$ relative to §1.
Each root box has radius $2^{-100}$, the constant step is less
than $2^{-180}$ and the derivative bound is $2^{-40}$.
No decimal proposal is used as a verified value.

For the plane speed an independent reduction is useful. Hold the
moving foot fixed as in §3. Put $J=Y/G^2$, $U_0=WH^3/S$,
$U_1=WH^5/S^2$. The partial derivative with respect to $\epsilon$
at the fixed foot has
$$
 \begin{split}
 \tau_\epsilon
      &=\frac{3}{2h a_0}\mathrm{res}(JH^2-\tau_0 U_1),\\
 \Psi_\epsilon
      &=\mathcal T\!\left(\tfrac32(JH^2-\tau_0 U_1)
                              -\tau_\epsilon U_0\right).
 \end{split}                                                       \tag{6}
$$
Here are details of the cancellations. At zero $P=WH$,
$\mathrm{res}(Y/G)=2\Phi$ and $C$ has degree at most 16 since
$\widehat F-WG$ has degree at most eight.
Write $G_1=-H^2/2+\alpha H+\beta$.
We have $J-W=O(X^{-12})$ and $G-S=O(X^4)$. Consequently
$P_\epsilon=[U_0]_++\text{constant}$, by differentiating
$[YH/\widehat G^2]_+$. In taking the residue and the slots
$-2,-3,-5$ of $H B/\widehat G=H-H^2P/\widehat G$, differentiation
thus gives $-3U_1/2$ up to a correction at slot $-5$ of
$\mathrm{res}(U_0)=h a_0$. Indeed $H^2/G$ starts at degree
$-4$ and misses $-5$, as does $WH^4/G^2$. The negative part of
$U_0$ contributes just this correction. The $\alpha,\beta$
terms of $G_1$ have no other effect. Replacement of $G$ by $S$
in these expressions changes no tested slot by the order bound.

The term $HC/G$ contributes $JH^2$ with a correction at $-5$
of $-2\Phi$ from the negative part of $Y/G$. The term $HP$ is
polynomial. Also $(Y/\widehat G)_\epsilon=-JG_1$ contributes
$JH^2/2$ in the tested slots since $JH-WH$ begins at degree
$-4$ and misses $-5$ by centering of $\widehat F-WG$ at degree
eight. The corrections at $-5$ cancel by $\tau_0 h a_0=2\Phi$.
Taking the residues in the scalar equation for $\tau$ gives the
first formula in (6), and the other slots give the second.
The independence from target rows below 15 and from row 16
is also visible here. Both implementations return the same
nonzero total derivatives.

An earlier exploratory calculation subtracted two coefficient arrays
with different leading-degree offsets. Its remainder $E$ was wrong and its candidate centers
were discarded. Here both implementations recompute $E$ by monic
division. Likewise the derivative at the adjusted target is taken
with the target fixed, without differentiating the choice of quartic.
