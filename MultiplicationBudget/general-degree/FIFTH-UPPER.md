# Degree 56 after a fixed genuine fifth product

Use [the seven endings](SEVEN-ENDINGS.md) and
[their full inverses](FULL-ENDINGS.md), but fix only the first
**five** products. At the same cut the [degree-44 inverse](FIFTH-MARK.md)
uses a quadratic in one variable. Here we obtain a circle for
three of the orders and isolate the compensation by two other
orders including at that circle's failure. The result at the
leading block concerns the seven continuations after the second
parallel product. Other eight-product histories remain possible
in the [full density problem](TYPICAL-COST.md).
All series use the expansion at infinity, and $O(k)$ means order at most $k$.
Write
$$
 L=X^4+dX^2+eX,\quad T=HL,\quad E=\langle 1,X,X^2,X^4\rangle,\quad
 V=E+\langle H,T\rangle,\quad h=\mathrm{res}(H/L)\ne0 .
$$
Here $H$ is centered monic octic with constant removed. Fix a genuine
monic product $P=(T+U_1)(T+U_2)$ of degree 24, where the $U_i$ are
in $\langle H,L,X^2,X\rangle$. Shifts by $V$ are harmless.
Write $P=T^2+T(aH+e_0)+mH^2+\cdots$ as in SEVEN-ENDINGS §2,
where $e_0\in E^+$ and the dots lie in
$V+\langle HX^2,HX,LX^2,LX,X^3\rangle$.
In particular $p_0=a^2-4m\ge0$.
The sixth product must supply $W=V+\langle P,G\rangle$ with $G$ monic 20,
$G\in V^2$, by a second genuine product of degree 24 independent modulo $V$.
Call $G\in V^2$ alone the weak requirement.
Write $K=G/P$.

## 1. The exact circle

Let $Y$ be centered monic 56. Assume mixed logarithmic compatibility
$[Y]=5[H]+4[L]$, with brackets denoting logarithmic drops $2,3,5$.
This is necessary at all five mixed orders by SEVEN-ENDINGS §1.
Put
$$
 S=Y/P^2,\qquad t=\mathrm{res}(S)/h,\qquad \sigma=\mathrm{res}(SL)/h,\qquad
 \Omega=p_0-2at+2t^2-4\sigma .
$$
At **each** of 39, 40 and 42, take the three monic factors
$$
        P+bG,\qquad G,\qquad D=T+jH+f,\qquad f\in E
$$
before the lower corrections in FULL-ENDINGS (3). For every fixed real
$b,j,f$, rows 56 through 43 inclusive can be matched by a **genuine**
sixth product and this ending if and only if
$$
                  (2b-t)^2+(2(b+j)-a-t)^2=\Omega .                 \tag{1}
$$
Thus the free choice of $f$ is immaterial here. The real test allowing
all factors in this group is simply $\Omega\ge0$. This includes radius zero.

### Formal inversion and necessity

Set $\mathcal R=V+O(-1)$. We use the following facts for weak $G$.
By the basis of $V^2$ in FULL-ENDINGS (1),
$G=TH+O(16)$ with slot 15 of the correction zero, and similarly
$P=T^2+O(20)$ with slot 19 of the correction zero. Consequently
$K=1/L+O(-8)$ with slot $-9$ of the correction zero.
This gives $K\mathcal R\subset\mathcal R$, since $TK$ has polynomial
part in $H+E$, $HK$ in $E$, and $EK$ has at most a constant.
In particular all inverses of $1+cK$ preserve $\mathcal R$.

Define
$$
 Z=Y/(DP),\qquad
 \widehat G=\sum_{i=0}^5(-b)^i C_i Z^{i+1}/P^i,\qquad
 G_*=[\widehat G]_+ ,
$$
where $C_i=1,1,2,5,14,42$ and the subscript denotes polynomial part.
Then $\widehat G+b\widehat G^2/P=Z+O(-1)$ by the Catalan recurrence.
If the complete target comes from any of these three orders,
$$
                     Z-G-bG^2/P\in\mathcal R.                      \tag{2}
$$
Indeed the lower shifts of the main factors give $V,KV,V^2/P$.
The last readout divided by $DP$ has negative order. At 39 the inner
readout divided by $P$ has order at most zero. At 40 and 42 the
correction from the inner gate gives multiples of
$G^2/(DP)$ or $(P+bG)^2/(DP)$ plus terms in
$V/D, KV/D, V^2/(DP)$. Here $V/D$ has at most a constant.
The first square has centered quartic polynomial part. For the second
expand it using $P/D,G/D,G^2/(DP)$. The middle quotient has polynomial
part in $H+E$ by the agreement with $TH/T$ at drops $2,3,5$.
For $P/D$ divide $T^2=(T-J)D+J^2$, $J=jH+f$, and use
$T(aH+e_0)=(aH+e_0)D-J(aH+e_0)$. All remaining numerators
over $D$ have order at most 16 with slot 15 missing, so have
polynomial parts in $E$. This proves (2).

Subtract the quadratic equations. The difference $U=\widehat G-G$
has order at most 12, since its multiplier $1+b(\widehat G+G)/P$
is a unit with leading constant 1. Thus
$(1+2bK)U+bU^2/P\in\mathcal R$ with the last term of order at most
zero. This proves $G_*-G\in V$. If only rows through 43 match, replacing
the lower rows changes $G_*$ by a polynomial of degree at most 6.
Thus necessarily $\mathrm{res}(G_*/H)=0$, since every member of
$V^2$ has zero residue after division by $H$.

### The residue

For the calculation set
$$
 r_0=\mathrm{res}\frac{Y}{HPT},\qquad
 r_1=\mathrm{res}\frac{Y}{HPTL},\qquad
 r_2=\mathrm{res}\frac{Y^2}{HP^3T^2}.
$$
Expansion of $1/D$ around $1/T$ gives
$$
 \mathrm{res}(G_*/H)=r_0-jr_1-br_2+h(j^2+2bj+2b^2).                 \tag{3}
$$
Indeed the terms quadratic in $b,j$ have order four with the
logarithmic drops of $H/L$, before their scalar multipliers.
Cubic terms have order zero and missing next slot. The linear $f$
term uses $Y/(HPT^2)$ of order zero with zero logarithmic drops
$2,3,5$, hence no residue after multiplication by $E$.
Products of $f$ with $b,j$ have order at most zero with next slot absent.

We have
$$
           r_0/h=\sigma+at+m,\qquad r_1/h=t+a,\qquad r_2/h=2t+a.
$$
To check the first, write $Y/(HPT)=S P/(HT)$ and expand
$P/(HT)=L+a+e_0/H+m/L+\cdots$. The lower dots times $S$
have order at most zero with next slot absent at order zero,
$S/H=1+O(-4)$ with slot $-5$ missing, and
$\mathrm{res}(S/L)=h$. For the others use
$P/T^2=1+a/L+O(-8)$ with slot $-9$ missing in the error,
and $\mathrm{res}(S^2/H)=2th$ by expanding at $S=H$.
Substitution into (3) gives precisely (1).

### Genuine realization

Conversely $G_*$ is monic 20 with the logarithmic drops of $TH$
by compatibility and the form of the Catalan series. The basis
$$
                 V^2=\Pi_6+H\Pi_6+\langle H^2,TH,T^2\rangle
$$
shows that its only remaining condition for $V^2$ is
$\mathrm{res}(G_*/H)=0$. Indeed subtract $TH$, then a multiple
of $H^2$, leaving degree at most 14, where only the row 7 pivot is missing.

To obtain a genuine sixth product, write
$G_*=T R+nH^2+\cdots$ in the same basis as $P$ above, $R\in H+E^+$.
Choose any sufficiently large real $\ell\ne0$ so that
$p(\ell)=(a+\ell)^2-4(m+n\ell)>0$. Put $M=aH+e_0+\ell R$.
In $M^2-4(P+\ell G_*-T^2-TM)$ modulo $V$, match the three
coordinates $H^2,HX^2,HX$ by
$(AH+CX^2+DX)^2$, setting $A=\sqrt{p(\ell)}$ and solving
linearly for $C,D$ from $2AC,2AD$. (The symbol $D$ here is only a
scalar.) Remaining coordinates $LX^2,LX,X^3$ have degree at most 6.
Thus the real product with operands
$T+(M\pm(AH+CX^2+DX))/2$ differs from $P+\ell G_*$ by
$V+\Pi_6$. Subtract the old part and $P$, then divide by $\ell$.
This gives an available $G$ with $\deg(G-G_*)\le6$.
Consequently $D(P+bG)G$ agrees with $Y$ down to row 43,
since the change has degree at most $36+6=42$. Any of the three
orders implements it. This proves the full equivalence.

## 2. The other mixed pair and the union

For 38 and 41 write the degree-24 factors $P+\alpha G,P+\beta G$,
with shifts as in FULL-ENDINGS §3. Put $\mu=\alpha\beta$ and let
$D\in H+E$ be the octic, including its freely variable constant.
Then
$$
 S=D(1+(\alpha+\beta)K+\mu K^2)+O(-4),
$$
and the error has zero slot $-5$. This follows immediately from the
centered $V$ shifts and, at 41, the extra $\kappa G$ correction.
Taking residues and positive parts in this order gives
$$
        \alpha+\beta=t,\qquad D_+=[S-tH/L]_{>0},\qquad D=D_++z.       \tag{4}
$$
Here $D_+\in H+E$ by mixed compatibility. If $t=0$ then
$\sigma=\mu\le0$ by multiplying the display by $L$ and taking residues,
since $\mathrm{res}(D K^2 L)=h$. In fact at $t=0$ the exact test
for either order through 43 is the existence of $\mu\le0$ with
$$
             S_i=\mu(H/L^2)_i\qquad (i=-2,-3,-5).
$$
Indeed $D K^2-H/L^2$ has order at most $-4$ and slot $-5$ zero.
Take any genuine second product with separation at degree 20,
choose $z$ to match the constant and shift one degree-24 factor by
a multiple of $T$ to match $-4$ without changing $-5$.

Now assume $t\ne0$. For prescribed $z,\mu,\kappa$, with
$\kappa=0$ at 38, define
$$
 Q=(S-D_+)/D_+,\quad R=P(S-D)/D,\quad J=t+\kappa/D,\qquad
 G_*=\left[\sum_{i=0}^5\frac{(-\mu)^i C_i R^{i+1}}{P^i J^{2i+1}}\right]_+ .
$$
We have $Q=t/L+O(-8)$ with the correction missing slot $-9$
by (4), the residue definition of $t$, and $D_+-H\in E$.
Hence $G_*$ is monic of degree 20 with the logarithmic drops of $TH$.
As above every complete solution satisfies
$$
                    R-JG-\mu G^2/P\in\mathcal R,\qquad G_*-G\in V.
$$
For the first inclusion the new terms to check are
$V/D$, $KV/D$, $V^2/(DP)$ and $G^2/(DP)$ from the inner correction
at 41. Here $V/D\subset\mathcal R$ since $T/D$ has polynomial part
$L$ plus a constant. The last quotient has polynomial part in $H+E$
by its logarithmic drops. For the second inclusion use
$D^{-1}\mathcal R\subset\mathcal R$ and invert $J+2\mu K$
as a formal series with constant $t$.

Through row **43** no further test is needed for $t\ne0$.
Choose any $\mu\le t^2/4$ and take the real roots of sum $t$ and
product $\mu$. We may change row 7 of $G_*$ to impose the missing
residue condition, and apply the genuine realization in §1. The
change to the output has degree at most $32+7=39$.
This even gives every row through **40**.

Through row **39** the exact additional condition at fixed
$z,\mu,\kappa$ is
$$
  0=t\,\mathrm{res}(G_*/H)
    =\mathrm{res}(P Q/H)-z\,\mathrm{res}(P/(H D_+))
      -\frac{\mu}{t^2}\,\mathrm{res}(P Q^2/H)+\frac{2\mu^2}{t}h.       \tag{5}
$$
For necessity the unknown rows below 39 change $G_*$ only through
degree 6. For sufficiency use the same genuine realization with no
change to row 7, retaining the prescribed $\kappa G$ correction at
41. The extra term it produces after division by $DP$ besides
$\kappa G/D$ is $\kappa\beta G^2/(DP)$ of order 8. **This term must
be retained at row 40 if $\kappa\ne0$.** To remove it first replace
the constructed $G$ by $G-(\kappa\beta/t)H$ within $W$.
This corrects the coefficient at 40 and causes no change to row 39,
since all its factors at that order are centered.
Likewise use this correction for the through-40 assertion if a
nonzero $\kappa$ was prescribed.

To calculate (5) expand around $(S-D)/D=(Q-z/D_+)/(1+z/D_+)$.
Terms linear in $z$ or $\kappa$ multiplying $Q$ have residue
proportional to $\mathrm{res}(P Q/(H D_+))=0$, since this quartic
head has the logarithmic drops of $L$. Terms multiplying $Q^2$ and
containing $z$ or $\kappa$ are likewise zero in the residue if of
order zero with missing next slot or lower. The linear perturbation
of $Q^2$ by $-2zQ/D_+$ also vanishes by the same quartic calculation.
Finally $\mathrm{res}(P Q^3/H)=t^3 h$ and the terms in $Q^4$ have
order zero with absent next slot. This proves (5).

In particular when $\rho=\mathrm{res}(P/(H D_+))\ne0$ we can
choose any $\mu\le t^2/4$ and solve uniquely for $z$. This guard
holds generically, since varying the $X^2$ coefficient in $D_+$
changes $\rho$ with derivative $H_5-2e$.
At a complete inverse on this guard only $\alpha$ remains for
determining $W$ at 38 and only $(\alpha,\kappa)$ at 41, using
$\beta=t-\alpha$. These formulas are for selecting $W$.
The lower identities in FULL-ENDINGS must still be checked.

### Exact union on compatible heads through 43

The union over all seven orders with the same fixed fifth product
on the mixed-compatible locus is precisely
$$
                      t\ne0\quad\hbox{or}\quad \Omega\ge0.          \tag{6}
$$
The mixed cases prove sufficiency and give necessity except possibly
for the square orders. At 44 mixed compatibility is impossible when
$h\ne0$ by SEVEN-ENDINGS §3. At 43 that section gives
$$
 S=(\phi+m_0+(a_0\phi+n_0)K)^2-\lambda^2+cX^{-4}+O(-6)
$$
where $\phi$ is a centered monic quartic with no constant.
Compatibility forces $\phi^2-H\in E$. Hence $t=2a_0$ by taking
residues and using $\mathrm{res}(\phi^2 K)=h$.
If $t=0$ then $a_0=0$, and $\mathrm{res}(SL)=0$ because
$LK=1+O(-4)$ with correction missing $-5$. Thus $\Omega=p_0\ge0$.
This proves (6) including the exceptional square-octic coincidence.

There are compatible heads that fail (6), since $Y_{47}$ and
$Y_{43}$ can set $t=0$ and $\sigma>p_0/4$ successively.
The failure set at this truncation has empty relative interior,
even at fixed $V,P$. These claims concern only the compatible locus
and these seven histories.

## 3. Uniform finiteness of the weak inverse at genuine data

Fix $V,P$ as above, generically among genuine five-product choices.
A normalized monic weak $G$ ranges over an affine 9-space. Indeed
in $V^2$ fix the degree-24 coefficient to zero and the degree-20
coefficient to one, then quotient by $V$. A basis of variations is
$$
 H^2,\ HX^6,\ HX^5,\ HX^3,\ HX^2,\ HX,\ X^6,\ X^5,\ X^3
$$
modulo $V$. The suffix charts of FULL-ENDINGS §§2–5 each have 31
parameters, also for weak $G$. At 38/39 use the full $W$ for $w_1$
and suppress the $H$ (respectively $T$) column of $w_0$, since a
multiple of $D$ can be absorbed by the inner constant.
At 43/44 use $M=D(A+u)+w'$ with $u\in U,w'\in W$, since a constant
shift multiplies $D\in W$.

The following square projections have nonsingular weak Jacobian at a
genuine sixth product in **every** chart.

|Weak parameters kept|Coefficient rows used|Histories|Jacobian determinants mod 1009|
|---|---|---|---|
|all 40|0 through 39|38–44|843, 133, 329, 619, 747, 104, 47|
|27|25 through 50 and 52|38,39|484, 9|
|34|18 through 50 and 52|40,41,42,44|29, 500, 56, 297|
|34|18 through 51|43|671|

The last three lines omit precisely inactive coordinates at the indicated
lower cutoff. At 38 and 39 omit $w_0$ and the six $V$ coefficients of
$w_1$. At 40–44 omit the six $V$ coefficients of the final readout.
At the same point the eight genuine sixth-product variations have rank
eight in the nine-dimensional weak affine space.

For reproducibility, run fifth_upper.py with inverse_jet.py from
general-degree in the Python path, using only the standard library.
The complete pivot rows and output are in the [combined replay](fifth-upper-replay.txt).
Use newpoint(100) with default seed, the first eight coordinates for
$H,L$, then four consecutive lists of four for operands shifted by
$(H,L,X^2,X)$. The first two give $P$, the other two the genuine
second product $B$. We have $h=367$ and
$\delta=B_{20}-P_{20}=582$ modulo 1009. Use $G=(B-P)/\delta$
reduced by $V$ and the next 31 coordinates for each continuation.
The tangent rank check amounts to independence of the eight
derivatives of $B$ modulo $V+\langle G\rangle$, which quotients out
the derivative of normalization. All univariate perturbations of
the suffix map have degree at most 6 by direct inspection of the
products (the mean before squaring has degree at most 3).
Thus interpolation at steps 0 through 6 recovers exact first
derivatives. All divisions are by modular units, so the determinants
prove nonvanishing in characteristic zero.

For any one square projection with $m$ variables the weak map is
dominant between irreducible affine $m$-spaces. The output locus with
positive-dimensional complex fiber has closure of dimension at most
$m-2$. Indeed if such a constructible locus dominated a divisor, its
preimage would have dimension at least $m$ inside the preimage of a
proper closed set, impossible by dominance. The corresponding
genuine output projection has dimension $m-1$, since the differential
restricts injectively to the eight genuine directions and the
remaining suffix directions. Therefore at a general genuine incidence
the **entire weak fiber** is finite, including all competing weak
solutions. This argument excludes positive-dimensional competitors
away from the chosen point as well.

For the common low 40 rows this conclusion holds for all seven weak
charts simultaneously, regardless of which of the seven charts
supplied the general genuine target. The sharper high projections hold
at least in the chart supplying the genuine solution, and across
charts sharing the same projection. Once these finitely many
candidates are found, the suppressed coordinates enter linearly.
Check all rows and require a real second product by PENCIL-44 §3.
Equivalently one can impose the four real operand differences and
the nonzero separation directly. In this statement generality is
in the incidence with a true prefix. An arbitrary independently
fixed $V,P,Y$ usually has no exact solution. For a general full $Y$
every actual realization passes the incidence guards by the 55
source parameters and dominance in FULL-ENDINGS §6.

The proof also applies to any square system displaying these
projections, even if other rows are initially omitted. In particular
the finiteness claim does not require proving properness at infinity.

## 4. History 38 has a univariate detector of degree 14

Work on the open set $t\rho\ne0$ in §2. Use $\mu$ as the only
unknown and let $z=z(\mu)$ be the quadratic from (5). Set
$$
       q=(S-D)/D,\qquad tU+\mu U^2=q,\qquad U=1/L+O(-8),
       \qquad F=PU,\qquad G_*=[F]_+ .
$$
Here $U$ denotes a formal Laurent series. It is uniquely specified by
the leading condition, and its correction to $1/L$ misses slot $-9$.
For $A$ a Laurent series write $\tau(A)=(A_{-1},\ldots,A_{-7})^t$.
Define the seven by seven determinant
$$
 \mathcal D(\mu)=\det\left(
      (\tau(Uv))_{v=T,H,L,X^2,X,1},\
      \tau\big((t+2\mu U)(F-G_*)\big)
                        \right).                                    \tag{7}
$$
All inputs to this test come from rows 56 through 25.
Its degree is at most 14 and is exactly 14 at general genuine data.
Thus there are at most 14 unordered candidates for the coefficients and
the weak space, from those rows alone. The following tests specify
which real candidates survive.

### Why the determinant suffices up to linear tests

Use only $\mu<t^2/4$ and take either ordering of the two distinct
real roots with sum $t$ and product $\mu$. The coincident case
is exceptional in the genuine incidence. For any weak solution of
these high rows, §2 still gives $G_*-G\in V$ because dropping all
rows below 25 changes the Catalan series only in negative order.
Conversely (5) places $G_*$ in $V^2$, so assign $G=G_*$.
Matching through 25 amounts after division by $D$ to matching
through row 17. The final $W$ readout disappears. Since
$V^2\subseteq\Pi_{16}+\langle P,G\rangle$, the quadratic shift
$uv$ of the two factors can be absorbed by the inner readout
modulo $\Pi_{16}$. The linear shifts are
$P(u+v)+G(\alpha v+\beta u)$, independent in their two lists
since $\alpha\ne\beta$. Constants are supplied by the inner readout.
Thus the exact membership to test after division by $P$ is
$$
 C=Pq-tG-\mu G^2/P\ \in\
                 V+(G/P)V+O(-8).                                  \tag{8}
$$
Since $U-G/P=O(-25)$ and $V$ has order at most 12, use $U$ in
the second summand. We have
$C=(t+2\mu U)(F-G)-\mu(F-G)^2/P$, and the second term has order
at most $-26$. Also $[UV]_+\subset V$. Thus (8) holds precisely
if the last column of (7) is in the span of the first six.
At rank six this is a single determinant. At smaller rank check
linear membership as well. A valid candidate gives the two lower
shift lists by a linear solve, and the coefficients of $P,G$ in
the inner readout by subtracting $uv$. The rest is linear as in
§3. The genuine second product must still be tested. At a repeated
root require the original shift equations, or exclude this case
on the generic strong incidence.

### Degree bound without expansion of the determinant

Here all degrees in $\mu$ are at fixed data. We give row allowances
$$
             r=(-3,-2,-2,0,-2,0,0)
$$
and column allowances
$$
             c=(4,3,2,2,2,0,10)
$$
after replacing the first column by $\tau(U(T-\mu z L/t^2))$.
Every entry has degree at most $r_i+c_j$ (negative means zero).
Their sums give $-9+23=14$.

Here are details to verify those allowances. Each term of $q$ comes
from $(Q-z/D_+)/(1+z/D_+)$, with $Q=t/L+O(-8)$.
A factor of $Q$ costs four orders, and $z/D_+$ costs eight
orders with degree at most two. Both miss the next slot.
In the Catalan expansion of $U$ a term using $a$ factors of $Q$
and $b$ factors of $z/D_+$ has order at most $-4a-8b$, missing
the next slot at this bound. Its degree is at most
$a+3b-1$ since the exterior power of $\mu$ is at most $a+b-1$.
For any centered monic multiplier of degree $e$, in slot $-i$ put
$$
  m=\lfloor(e+i)/4\rfloor-{\bf 1}_{e+i\equiv1\bmod4}.
$$
The degree bound is $m+\lfloor m/2\rfloor-1$ if $m>0$,
and the slot vanishes otherwise. This follows by maximizing
$a+3b-1$ subject to $a+2b\le m$. The last column admits the
same bound with $e=24$: the extra product $\mu U(F-G_*)$ combines
two such series, adding one to their total degree. The missing
next slot persists, because if the leading order bound of $PU$
is nonnegative and that slot is removed, the immediately lower
slot was already zero. This gives all stated bounds for the last
five columns directly.

For $H$ the only excessive possibility is degree two at
$i=2,3,5$. It comes from $-zH/(tD_+)$, which has none of
these slots because $H/D_+=1+O(-4)$ with slot $-5$ absent.
For $T$ degree two at $i=1$ similarly disappears since
$\mathrm{res}(T/D_+)=0$. Degree three at $i=2,3,5$ can
come only from $2\mu z\,TQ/(t^3D_+)$, and these slots vanish
because $TQ/D_+=tH/D_++O(-4)$ with the correction missing $-5$.
The replacing multiple of $LU$ has none of the slots $-1,-2,-3,-5$.
Finally degree five at $i=4,6,7$ can come only from
$-\mu z^2 T/(t^3D_+^2)$ and the replacing
$+\mu z^2 L/(t^3D_+)$. They cancel there since $T/(L D_+)=H/D_+$
agrees with one through drop three. This proves the bound.

Run [upper38.py](upper38.py) alongside [fifth_upper.py](fifth_upper.py) for an independent recurrence
implementation of (7), with $X^4$ in place of $L$ by a determinant-one
column operation. It uses the same genuine sample with $t=794$,
$\rho=549$ modulo 1009. The determinant has leading coefficient
505 at degree 14. The genuine $\mu$ has rank six and zero
determinant. See the [combined replay](fifth-upper-replay.txt). In particular the degree bound
is attained on a nonempty genuine open set. This argument does not
assert that all 14 roots are admissible, real or distinct.

## 5. Four scalar equations on the circle times three affine coordinates

At 39, 40 and 42 retain $(b,j)$ on (1) and $f^+\in E^+$.
Take $D_0=T+jH+f^+$, $D=D_0+z$, and use
$$
      U+bU^2=Y/(D_0 P^2),\qquad U=1/L+O(-8),\qquad
      F=PU,\quad G=[F]_+,\quad K=G/P .
$$
In this section $V^+$ denotes the old space with constant removed.
The circle ensures $G\in V^2$. Every solution even to the high cut
in §3 uses this class of $G$ modulo $V$: dropping rows below the cut
does not affect the polynomial part, and varying the constant of $D$
does not change the class. More generally the class is **affine in**
$f^+$ at fixed $b,j$. Indeed the linear increment for a change $g\in E$
is
$$
    -g\;\frac{F(1+bU)}{D_0(1+2bU)} .
$$
The multiplier without $-g$ has polynomial part in $H+E$.
The quadratic correction before multiplication by $g^2$ starts at
order $-4$ with slot $-5$ absent, so its polynomial part after
multiplication is in $E$. Higher corrections have negative order.
The constant direction thus disappears. The $X^2,X$ directions
give the two $HX^2,HX$ pivots modulo $V+\Pi_6$. In the $L$
direction $HL=T$ disappears and only the three low coordinates
of degrees $6,5,3$ can change modulo $V$.

Likewise at 41 and fixed $\mu$ in (5) the class of $G_*$ is affine
in $\kappa$ and only its low three coordinates can change. The linear
multiplier is $-PU/(D(J+2\mu U))$, where $JU+\mu U^2=q$.
It is a multiple of $T$ plus a centered correction of order at most
eight, hence is in $V+\Pi_6+O(-1)$. The quadratic multiplier has
centered quartic head, and higher ones have negative order.
In these derivative arguments a centered correction of bounded order
means that its coefficient one below the indicated bound vanishes.

Here is a common procedure giving exactly four residual coordinates
after the circle and $f^+$ have been chosen. All rank assertions
refer to the open genuine incidence unless checked directly.
Use $A=P+bG,B=G$ and interchange them for 42.
Write the upper projection of FULL-ENDINGS (4) as
$$
 Y-D_0 AB\equiv z AB+\kappa B^2+D_0(Av+Bu)\pmod{V^3},
 \qquad u,v\in V^+.                                                 \tag{9}
$$
Omit $\kappa$ at 39. This uses 11 or 12 independent columns by
FULL-ENDINGS. Their rank is unchanged by old shifts in $A,B$,
since the changes are in $V^3$. Passage between two monic
representatives $P$ differing by a multiple of $G$ amounts to
changing $b$. The left side has degree at most 35 by formal inversion.

To see precisely how many equations remain in (9), divide by $D_0P$.
Polynomial parts of all columns belong to $V$, as in (2). The
polynomial part of the modulus spans only constants. The columns
of $D_0(P+bG)V^+$ already supply all five nonconstant coordinates
by triangularity. Set these five to zero. Any remaining constant
can be subtracted by the modulus. Thus (9) becomes a system in
$\Pi_{35}/(V^3\cap\Pi_{35})$ of dimension seven, with column
rank six at 39 or seven at 40 and 42. It contributes one residual
at 39 and none at the other two.

At 39 test the remainder of $Y-D(A+u)(B+v)$ through row 25.
By (9) it lies in $V^3$ there, a five-dimensional space on the
pivots $25,26,28,32,36$. The only surviving linear corrections
$DP,DG$ are independent at $36,32$. Thus there are **three**
further residuals. At 40 and 42 put $Z=D(A+u)+\kappa B$.
The remainder $Y-(B+v)Z$ through row 18 lies in $V^3$ of
dimension twelve there, with nine pivots from 18 through 26 and
three more at 28, 32 and 36. Its allowable linear corrections are
$$
             \langle P,G,Z\rangle+(B+v)V^+ .
$$
These have rank eight by the active Jacobian test in §3, since
they are precisely the eight remaining active independent suffix
directions after (9). This gives **four** residuals. In either case
the number of remaining tests is four in total. Check them in the
original rows to avoid spurious solutions of cleared denominators.

The guard on the linear column spaces is independent of the old
correction used to represent $G$. In (9) the changes on replacing
$G$ by $G+v_0$ with $v_0\in V$ are in $V^3$. The lower linear
solves use the same full factors after absorbing the shifts.

All these constructions are rational on pivot charts. For a circle of
positive radius use a rational one-parameter presentation over the
reals with the missing point checked separately, or simply keep (1).
The rank guards, including nonzero radius on actual generic data,
hold generically. In fact at an actual mixed incidence $b,j$ are free
suffix parameters and (1) can vanish in radius only if
$2b=t$ and $2j=a$ simultaneously. On the open guards the four
equations recover only finitely many weak candidates by §3, since
the chosen $(b,j,f^+)$ are themselves active suffix variables.
Real candidates then require the genuine product test and the
remaining linear correction test. No assertion that an arbitrary
target admits a suitable genuine prefix is made.

## 6. Two parameters and two equations at 41

Assume $t\rho\ne0$. Choose $\alpha,\kappa\in\mathbb R$, put
$\beta=t-\alpha\ne\alpha$, $\mu=\alpha\beta$, and use (5) to
compute $z$. Let $D=D_++z$, $G=G_*$ as in §2,
$A=P+\alpha G$, $B=P+\beta G$. This uses exactly the two free
real parameters. The inequality $\mu<t^2/4$ holds automatically.
As in §4 the class of $G$ is already determined by the high rows.
A change of representative of $G$ just adds old shifts and an old
inner correction. Constants in the latter can be absorbed into the
readout. The scalar $\kappa$ is preserved by this change.

Use the spaces of FULL-ENDINGS §3
$$
 I=\Pi_{34}+\langle T^3,DHT^2,DT^3\rangle,\qquad
 J=\Pi_{22}+\langle T^2,DHT,DT^2\rangle .
$$
The difference $Y-DAB-\kappa BG$ belongs to $I$. Indeed the Catalan
equation leaves degree at most 31 after multiplication by $DP$,
apart from $-\kappa\beta G^2$. Also $G^2$ agrees with $DHT^2$
above degree 36 and at 35, so belongs to $I$. Solve
$$
 Y-DAB-\kappa BG\equiv
       (DA+\kappa G)v+DBu+Bw\pmod J,\quad
 v\in V,\quad u,w\in V^+.                                         \tag{10}
$$
These 16 columns span $I/J$ of dimension 12 on the rank guard,
leaving four kernel parameters. We need only rows at least 18.
The remaining eight pivots in $J$ are $18,19,20,21,22,24,28,32$.
The last readout takes two of these dimensions via $P,G$.

For a kernel variation write $(\dot v,\dot u,\dot w)$.
The sole quadratic remainder is
$\dot v(D\dot u+\dot w)$. **Its span on these rows modulo
$\langle P,G\rangle$ has dimension at most two.** First, the
constant variation of $v$ and the variation of $w$ by $D-D(0)$
are kernel directions. Every quadratic polarization involving
either lies in $V+DV$, which is contained in
$\Pi_{17}+\langle G\rangle$ since $DT-G$ has degree at most 16.
Next suppose $\dot v_T=0$. In the kernel equation rows 44 and
40 respectively force $\dot u_T=0$ and $\dot u_H=-\dot v_H$.
Divide it by $PD$ and take residues. Members of $J/(PD)$ have
zero residue by the centered leading term at order zero.
The terms $\dot u+\dot v$ are polynomial. Also $\dot w/D$
has zero residue, by $T/D=L+O(0)$ with slot $-1$ absent and
$H/D=1+O(-4)$. The terms $K(\kappa\dot v+\beta\dot w)/D$
have order at most zero with absent next slot. Thus
$$
              0=\mathrm{res}\big(K(\alpha\dot v+\beta\dot u)\big)
                  =(\alpha-\beta)h\,\dot v_H.
$$
Therefore $\dot v,\dot u\in E$ and the quadratic remainder has
degree at most 16 on this subspace. After quotienting the two
directions above we have at most two variables, with the quadratic
vanishing on at least a line. This proves the asserted bound.

Discard the two readout columns and this quadratic span. The
four linear kernel columns are independent in the resulting
four-dimensional quotient. Solve them all. The quadratic span
and this linear rank do not depend on the particular solution
of (10), by polarization as in FULL-ENDINGS §1. Test the original
remainder in $\Pi_{17}+\langle P,G\rangle$. This leaves precisely
two scalar residuals. The ranks are attained at the same genuine
sample as in §3, checked by [upper41.py](upper41.py) with full_endings.py and
inverse_jet.py on the Python path. See the [combined replay](fifth-upper-replay.txt).
The check uses the reduced representative of $G$. Replacing it by
$G+v_0$ with $v_0\in V$ does not change the kernel in (10),
since the changes to its columns lie in $V^2+D V^2\subset J$.
Shift the factor coordinates to keep the same actual operands,
moving constants into the old readout. The kernel correction
directions then differ at most by readout terms and polarization
with a kernel displacement. Neither affects the projected
linear-rank test.
The two-parameter equations are rational on the indicated pivot
charts and have only finitely many solutions at the general
genuine incidence by the active Jacobian of §3.

## 7. Scope and boundary cases

|History|Sharp statement here|Additional generic guards|
|---|---|---|
|38|Through row 25, determinant (7) of degree 14, real root test and linear corrections|$t\rho\ne0$, distinct coefficients, six-column rank or direct membership|
|39|Through row 25, circle (1), three affine coordinates and four residual equations|Rank 11 in (9)|
|40,42|Through row 18, same circle and four scalar equations|Rank 12 in (9) and rank eight on remaining linear corrections|
|41|Through row 18, two scalar equations in $\alpha,\kappa$|$t\rho\ne0$, distinct coefficients, ranks in §6|
|43,44|Through row 18, finite weak candidates by the active square systems of §3|No circle imposed on these square charts|

All rows indicated are inclusive. In every row of the table the
omitted suffix coordinates can be restored linearly, but one must
still check the original target and genuine sixth product. A
general target admitting a genuine solution in that chart passes
the stated guards at every genuine realization, by the dimension
argument in §3. The sharper inversions are finite candidate tests,
not universal existence assertions. In particular an excluded
rank, repeated factor or vanishing $t\rho$ in a trial of the
generic inversions does not imply impossibility on special data.
The original weak chart equations and genuine-product tests remain
available there, without a guarantee of finite fibers.

The exception-free circle and union statements refer only to
rows 56 through 43 with mixed-compatible head, fixed genuine
$V,P$ and $h\ne0$. At $t=0$ the 38/41 criterion in §2 applies
on these rows even when $\rho=0$. Equation (1) includes zero
radius. At $t\ne0,\rho=0$ formula (5) is still an exact test
through 39 for 38/41 with prescribed parameters, but no longer
recovers $z$. On incompatible heads only 43 and 44 can contribute
among these seven charts, subject to their own distinct head
conditions. No conclusion is asserted for histories outside this
prefix, at $h=0$, or about an open gap for the full target.
