# Independent checks of the unbounded readouts at degree 44

This note uses the bounded-prefix and general cubic-transverse hypotheses of
[LOW-READOUT-44](LOW-READOUT-44.md). It gives a separate rational test of
the angular restrictions and an alternative derivation of the expansions
in [TEN-ORBIT-44](TEN-ORBIT-44.md) and
[SECOND-SCALE-44](SECOND-SCALE-44.md). The computations below use
coefficient equations for coprime monic factors throughout. In particular,
the two upper tests in the octic case come directly from the degree-24
factor.

For reproduction use Python 3.10 or later with python-flint and assertions
enabled. Run the four linked programs with `python -B`.
See the [replay](readout-audit44-replay.txt).

## 1. Angular systems

The odd system (7) of LOW-READOUT-44 has a short direct check.
At all four specializations over the field of 103 elements and all six
over the field of 127 elements, the two monic factors are coprime.
For the right side $A$ of the product equation the only possible odd
corrections are
$$
 U=AQ^{-1}\bmod P,\qquad V=AP^{-1}\bmod Q.
$$
Indeed the identity after substitution holds modulo both monic factors
and its degree is less than 44. The odd symmetry follows by uniqueness.
The [division test](readout_odd44.py) finds rank three on the remaining
three variables $m,v,\xi$ at every specialization. The extension and
reduction arguments for the field elements are as in LOW-READOUT-44 §2.
For the tenfold case choose the sign and scale giving $j=2,c=2$.
The same calculation now over the rationals gives
$U_{21}=6m+2v+\beta/2$ and $V_7=5m+2v-\beta/2$.

For the quartet case, one useful detail of the proof of (9) is that
the centered entries at 23 and 19 vanish identically in the respective
factors. The next two entries in the cubic component come from slots
19 and 15 of the first factor, and 15 and 11 of the second.
In obtaining the last of these bounds, use the product at drop nine.
In the scaled ordinary variable, centering removes the terms containing
drop one. All other intermediate products are of drops $2+7,3+6,4+5$
in either order, hence are $O(t^5)$. The bounds at drops six and
seven on the second factor follow first from those same product rows.
The first factor at drop nine has the bound from $T^2,TH$ and the
missing next row of $H^2$. Thus the second factor at drop nine is
$O(t^5)$ even though $HX^3$ is available in its direct basis.
The monic triangular change to $z_t$ preserves these bounds.

Here is an alternative to the graded calculation of §4.
[The direct computation](readout_direct44.py) uses the full monomial
presentation and two elementary rank bounds. It solves the first
product rows successively for $r_2,r_3,r_4$, with the last entry
$r_5=\theta p_5$ already inserted, and uses the five remaining
linear equations at indices 5 through 9. Their products by the four
vector coordinates, the five mixed equations, and the ten scalar
relations on the symmetric products give 35 equations.
For quadratic monomials we read the coefficient of $\psi_i\psi_j$
as the coefficient of $Z_{ij}$, so evaluation at the symmetric
product of two vectors gives the prescribed polarization.

In each row of the table, let $A$ be the full rational matrix and
$B$ its restriction to the columns outside the indicated monomial ideal.

| ring and weight | ideal | dimensions of $A$ | rank mod 65521 | columns of $B$ | rank of $B$ over $\mathbb Q$ |
|---|---|---|---|---|---|
| five variables, 25 | $(a^3)$ | $4064\times2800$ | 2790 | 962 | 952 |
| $a=0$, 32 | $(b^2)$ | $1381\times680$ | 674 | 200 | 194 |

The modular rank gives an upper bound on the nullity over the rationals.
The rational kernel of $B$ extends by zeros to a subspace of the kernel
of $A$ of exactly that dimension. Hence every vector in the full kernel
vanishes on all omitted columns. This conclusion holds after any
characteristic-zero field extension. In the first calculation a nonzero
evaluated generator can be multiplied up to weight 25 by $a$ alone,
contradicting $a\ne0$. In the second calculation, some generator of
weight zero is nonzero since the form $h_*-7U^2/11$ uses only the last
two vector coordinates. Multiplication by $b^{16}$ now forces $b=0$.

Finally $de=0$. At $d=0,\ e\ne0$, writing $t=\theta-2U$ in this
paragraph only, three successive equations are
$$
 -2e X_1=0,\quad -2e X_2-2f X_1=0,\quad
             -2e^2t-3e^2U-2f X_2=0 .
$$
Thus $\theta=U/2$ and $-f\theta=0$. If $f\ne0$ the whole vector
would vanish. At $e=0,\ f\ne0$ one has $-2fX_1=0$ and
$-2dX_1-f\theta=0$. This recovers the two restrictions on $h$
without the normalization $b=1$.

## 2. Coprime factor lifting

For monic $P_0,Q_0$ of positive degrees with product of degree 44
and $\gcd(P_0,Q_0)=1$, the derivative of monic factor multiplication
has inverse
$$
 A\longmapsto
 \left(AQ_0^{-1}\bmod P_0,\ AP_0^{-1}\bmod Q_0\right).
$$
At each positive Taylor order, subtract from the prescribed coefficient
all products of previously computed terms and apply this inverse.
The same rule works for several Taylor variables in total degree order.
It proves uniqueness, and the analytic implicit function theorem gives
convergence with locally uniform bounds when auxiliary data vary in
a compact set. This only needs separation **between** the two groups.
Repeated roots inside a group do not cause any problem.

### 2.1 The tenfold factors

Use the notation of TEN-ORBIT-44. The limiting factors are
$P_0=x^{24}-2x^{14}+2x^4,\ Q_0=x^{20}+2x^{10}+2$.
The [symbolic factor lift](orbit_lift44.py) checks the two pivots
$1/8$ and the coefficient $5/16$ of the quadratic change in the
constant perturbation of §1. Once $z,\eta,w$ are bounded, write
$Y=H^4L^3+\sum y_iX^{44-i}$ where $y_1=y_2=y_3=y_5=0$.
The program factors
$$
 t^{44}Y(x/t)+4t^4K(x/t)-4t^{14}(\eta T+wH)(x/t)
$$
through order 17 with all the remaining labels through $y_{17}$
independent. Because the limiting factors respect rotation by a tenth
root of unity, a term $t^n x^j$ in the scaled factor of degree $d$
satisfies $n+j\equiv d\bmod10$. Equivalently, undoing the scale gives
the coefficient of $X^j\epsilon^i$ at $n=d-j+10i$.
This is valid for real $\epsilon$ of either sign, using any complex
tenth root for $t$.

The first two orders of $\kappa=G(0)/(2s^2)$ suffice in the tested
rows. Higher corrections in $\kappa F$ at order zero multiply a
quartic, and at order one multiply terms of degrees at most fourteen.
The corresponding omitted order-zero change in $G/\kappa$ is constant.
Thus the calculation reaches the residue of $F_2/H$ and the entire
test of $F_3$ at slot 17. For the latter slot the required order is
exactly $24-17+10=17$.

For clarity, compute the log drops of $G$ at infinity directly from
the polynomial coefficients. At order zero their differences from
the prescribed values at drops $1,2,3,5$ are
$$
 0,\quad -(\alpha+\eta)/2,\quad -\beta/2,\quad
 \big(l\beta+\alpha m+\alpha\beta+
                     \eta(m/2+3\beta/4)\big)/2 .
$$
At first order the coefficient at drop $i$ has slope $-1/4$
on $y_{10+i}$ and involves no subsequent labels.
The residue of $P/H$ is $m-\beta/2$, and the next residue on
the $G$ side is independent of $y_{13}$ and subsequent labels.
These give exactly the three rates in TEN-ORBIT-44 §2.
One can use $y_{10},y_{12},y_{13},y_{14},y_{16}$ for the last
five free labels of (12) there.

The variables $d,e,r_3,x,y$ of (9) there have successive pivots
$1/2$ on $y_4,y_6,y_7,y_8,y_9$. The program verifies the
redundancy of slot 17 with arbitrary $h$, the two unit pivots on
$e,y$, and all the leading positions of (13).
At the next order the slot-17 remainder has derivative $1/4$
on $y_{17}$, whereas the residue and the rate correction in (11)
are independent of that label. This confirms the sixteen-parameter
count using just the ordinary polynomial factorization.

Two useful identities before imposing the limiting values are the
direct coefficients of $U$ on $HX^3,HX$:
$$
             m+3\beta/2,\qquad
       lm/2+3l\beta/4-3m\alpha/4-3\alpha\beta/8 .
$$
Both hold for arbitrary $h$. Increasing $y_{13}$ by four with
the previous labels fixed changes the rates of $m,\beta$ by
$-1,-2$. Including the contribution of $F_2$, the slopes of
$A_F,M_3$ are respectively $4,2l-\alpha$. These are also the slopes
on $B_3$ of TEN-ORBIT-44 since later labels do not enter.
In the line test of §5 there, if actual monic input factors have
additional constants, the product of their sum of constants and
the input motion is an old vector. One can subtract it in the
readout of that product before interpolation. Hence no bound on
these constants is required.

## 3. The second scale by direct lifting

Keep $x=X/R,\ \sigma=1/R$ from SECOND-SCALE-44.
For a degree-$n$ polynomial $P$ in $x$, write
$\widehat P(y)=q^nP(y/q)$. We apply this to monic factors and
to the readout terms with their respective reference degrees.
The two choices of $q$ below are unrelated.

The following uniformity point allows the calculation in
[readout_lift44.py](readout_lift44.py) to use only a small number
of symbolic variables. For powers of $y$ of residues $0,1,2,3$
modulo four, retain the first possible powers $0,3,2,5$ of
$\sigma$, respectively. These lower bounds hold for the given
rescaled input polynomials. In particular a centered high group
has no drop one. Products preserve the bounds, and either linear
inverse in the coprime lift respects the four residue classes
since the initial factors are polynomials in $y^4$.
All the required coefficients remain analytic after division
by their indicated power of $\sigma$. Indeed the auxiliary data
can be taken as independent bounded parameters, and the analytic
inverse at the fixed pair has the Taylor expansion from §2.
Coefficientwise divisibility follows inductively in that expansion.
There is no restriction on the relative rates of $q$ and $\sigma$.

Equivalently insert two marks for the terms of orders
$\sigma^2,\sigma^3$, set their squares to zero, and retain their product
at order $\sigma^5$. This recovers the four-component limit over $x^4$.
Passing to $z=L_R$ is triangular. With the notation of SECOND-SCALE-44,
the exact finite-scale conversion on the negative entries of a Laurent
series is
$$
 [x^{-2}]/\sigma^2=[I/z],\qquad
 [x^{-3}]/\sigma^3=[J/z]-l\sigma^4[N/z].
$$
The correction comes from the second term of
$N/z=\sigma^5 x^{-1}-l\sigma^7x^{-3}+\cdots$ and tends to zero
for bounded components. The residue divided by $\sigma^5$ is
exactly $[N/z]$.

### 3.1 Twelve first

Take $q^{32}=R^{32}/A$ and, if needed, rotate $q$ so the
degree-sixteen exterior group of $G$ is $y^{16}+1$. Its complementary
factor at $q=0$ is $y^{28}-y^{12}$. These are coprime, so the
monic degree-sixteen factor $B(y)$ lifts analytically from the product
$\widehat Y_R-\widehat S$, with $S=W(Rx)/(AR^{12})$.
The degree reference for $S$ is twelve. A term $q^i y^j$ of $B$
has $i+j\equiv0\bmod16$ by equivariance. In particular
$$
                    B(qx)=B(0)+q^{16}P(x)+O(q^{32})
$$
in the four components, where $P$ has zero constant.
The coefficients of $q^2y^{14}$ and $q^3y^{13}$ after dividing by their
respective powers of $\sigma$ are $4l+3u/2$ and $4m+3v/2$.
They are independent of the lower data, since the first extra term
of the readout is four drops down. For the first drop the coefficient
starts at $q^{17}$ and has the factor $\sigma^5$. These give precisely
the controls on the quartic $g$ used in SECOND-SCALE-44 §2, including
its cubic slot.

The bounded low factors converge in the four components by division
by the normalized outer polynomial with nonzero constant, followed
by monic division by $g$ as in that section. Its conormal comparison
gives $g\to Z$, $H_R\to Z^2$, $S\to Z^2z+EZ$ with
$Z=z+\Omega/2$. Here $Z=x^4+b_2 I+b_3 J$ for
$b_2=l+u/2,\ b_3=m+v/2$. Use the exact residue of $gB(qx)/H_R$.
The constant term times $g/H_R$ cannot contribute by degree, even
before passage to the limit. Dividing by $q^{16}\sigma^5$
therefore tests the mixed residue of $P/Z$.
Writing the marks as superscripts on ordinary coefficients of $P$,
the lift gives
$$
 P_3^{IJ}-b_2 P_5^J-b_3 P_6^I+2b_2 b_3 P_8^{0}
                         =3uvD^2/16 .
$$
This forces $D=0$ since $uv\ne0$.

### 3.2 Eight first

Set
$$
 q^{12}=\epsilon,\qquad w=\delta/q^4,\qquad
 \eta=w^3,\qquad \chi=w^2/q^4 .
$$
Here $q$ may be complex to account for the sign of $\epsilon$,
and $q,w\to0$. For a nonzero limit of $D$ use $\Theta$ as in
SECOND-SCALE-44 §3. The product of the scaled monic factors is
$$
            \widehat Y_R+\widehat S+w\widehat T_R .
$$
The reference degrees of $Y_R,S,T_R$ are respectively $44,8,12$.
At zero the degree-24 factor is $y^{24}-y^{12}+1$ and its
complement is $y^{20}+y^8$. These are coprime, so both factors
are analytic in $q,w$. Write $\Phi$ for the degree-24 factor.
For a term $q^i w^j y^n$ of $\Phi$ one has
$$
                    i+n-4j\equiv24\pmod{12}.
$$
This follows by taking $(q,w,y)\mapsto(\zeta q,\zeta^{-4}w,\zeta y)$
for a twelfth root of unity $\zeta$.

Here is the calculation for $k=2,3$, using respectively the triples
$(a,b,c)=(l,u,\Theta_1)$ and $(m,v,\Theta_2)$.
Let $F_R=q^{-24}\Phi(qx)$. In the coefficient
$[x^{24-k}]F_R/\sigma^k$, the three classes $j\bmod3$ begin with
$1,\delta,\delta^2$, each multiplied by an analytic series in
$\epsilon,\eta$. The constant term is exactly $6a+2b$ at every
$\sigma$, as also follows from the two high input terms.
Subtracting this required value, the script verifies
$$
\begin{aligned}
 0={}&-\tfrac23\delta D(b-c)+\tfrac5{81}\eta b\\
     &+\epsilon\left(\tfrac{D^3}{81}(28b-42c)
                             -\tfrac49 DM(b-c)\right)
        +o(|\delta|+|\eta|+|\epsilon|).                            \tag{1}
\end{aligned}
$$
The three terms arise from $(i,j)=(k+4,1),(k,3),(k+12,0)$.
These are precisely the four-component limits of the coefficients.
The analytic dependence allows all other parameters to vary.

For the remainder at $20-k$ after removing $T_R^2$ and the
$T_R H_R$ multiple, the three classes begin instead with
$1,\delta,\chi$. In fact the coefficient before the subtraction has
$q$ exponent $i-k-4$, and at $20$ the exponent is $i-4$.
The leading terms of $T_R^2$ in these rows, after division by
$\sigma^k$ at $20-k$, are $O(\sigma^4)$. The subtraction from
the row at 20 uses the multiplier $5a+2b$. For bounded $\chi$ this
gives the directly verified equation
$$
                     0=\tfrac23D(b-c)-\tfrac19\chi b+o(1).          \tag{2}
$$
Only $(i,j)=(k+4,0),(k,2)$ and their two counterparts
$(4,0),(0,2)$ from row 20 enter this calculation.
In particular no division by an uncontrolled small coefficient
of a lower row is needed.

For the conormal tests, $\Phi(qx)\to1$.
Its partner divided by $q^8$ in this same substitution tends to
$S$ by the product equation
$$
           \Phi(qx)\,q^{-8}\widehat G_R(qx)
                  =S+\delta T_R+\epsilon^3 Y_R ,
$$
where $\widehat G_R$ is the other monic factor.
Inversion at the constant term works in all four components.
If $|\delta/\epsilon|\to\infty$, the nonconstant part of
$\Phi(qx)$ divided by $\delta$ tends to $2z/3$.
Indeed the terms with $j\equiv0\bmod3$ and positive $x$ degree are
$O(\epsilon)$, those with $j\equiv2$ are $O(\delta^2)$, and the
remaining leading terms have $j=1,\ i+n=4$.
The script checks the leading quartic coefficient $2/3$ and the pair
$2(l,m)/3$. The cubic coefficient is zero since there is no term of
order $q^1$ in the input.

Thus if $|\delta/\epsilon|\to\infty$, the two conormal tests give
$h=0,\ uv\ne0,\ \Theta=0$. Unbounded $|\chi|$ would contradict (1)
after division by $\eta$. For bounded $\chi$, equations (1) and (2)
give $\chi\to54D/5$ and $\chi\to6D$ respectively.
If $\delta/\epsilon$ stays bounded, then $\chi\to0$, so (2)
gives $\Theta=\Omega$. The conormal identity again gives
$h=0,\ uv\ne0$. Equation (1) divided by $\epsilon$ would give
$-14D^3\Omega/81=0$. These contradictions exclude all nonzero
limits of $D$.

The direct checks establish the stated necessary restrictions
for the three papers. They do not decide whether a separating patch
or any of the remaining types of approach exists.
