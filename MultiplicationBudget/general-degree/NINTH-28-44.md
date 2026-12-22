# A 28-variable section and the order of the fourth pivot

This is a separate verification of [NINTH-44](NINTH-44.md).
It reduces the 35 limiting equations by seven explicit pivots.
It also determines the first nonzero term of the physical
fourth-product pivot at the solutions with $h=0$.

## 1. The two branches

Use $U^4=\mu Z+A U^2+B U+C$ and the slot convention of NINTH-44.
Set $\gamma=D_2=D_3=D_4=D_5=0$ for the limiting equations.
In particular
$$
 \begin{aligned}
 H&=Z^2+(hU^2+vU)Z+7hvU^3/3,\\
 T&=Z^3-(hU^2+vU)Z^2/3+
             (b_1U^2+j_1U-hvU^3/3)Z+kU^3 .
 \end{aligned}
$$
Use $S_i,R_i,E_F,E_G$ and $m,t$ from NINTH-44 with $m\ne0$.
For each pair write $\bar S=tS_1+(1-t)S_2$ and
$\dot S=m(S_1-S_2)$, and likewise for $R$. Define
$$
 \begin{gathered}
 \delta=m(d_1-d_2),\qquad n=1/m,\qquad
 \alpha=(1-2t)n,\qquad \zeta=t(1-t)n^2,\\
 P=T+\bar S,\qquad L=H+\bar R,\qquad
 D=\dot S,\qquad E=\dot R .
 \end{gathered}
$$
Here $P,L$ each denote a single polynomial. The last two factors
at the limit are
$$
 F=DL+PE+\alpha DE+E_F,\qquad G=PL+\zeta DE+E_G .                 \tag{1}
$$
Indeed the two earlier products are
$(P+(1-t)nD)(L+(1-t)nE)$ and $(P-tnD)(L-tnE)$.
This change is locally invertible whenever $\alpha^2+4\zeta>0$.
Choose either signed square root $n$ of this expression and then
$t=(1-\alpha/n)/2$. The two choices exchange the ordered products.

Put $Y=FG+r_0T+s_0H$ and denote its slots by $Y_i$. The following
four identities hold for arbitrary $\mu,A,B,C$. Here $E_r,E_u,E_l$
are the coefficients of $E$ on $Z,U^2,U$.
$$
 \begin{aligned}
 Y_{36}&=\delta+E_r,\\
 3Y_{34}&=h(7\delta+Y_{36})+3E_u,\\
 3Y_{33}&=v(7\delta+Y_{36})+3E_l,\\
 9Y_{31}-3hY_{33}-3vY_{34}&=hv(77\delta+3Y_{36}).              \tag{2}
 \end{aligned}
$$
Thus at the desired $Y_{36}=1$, $Y_{34}=Y_{33}=Y_{31}=0$ we have
$$
 E=(1-\delta)Z-\frac{1+7\delta}{3}(hU^2+vU),\qquad
                    hv(77\delta+3)=0 .
$$
We use $v\ne0$ throughout. There are two possible regular branches

* $h=0$, with $\delta$ free and $77\delta+3\ne0$,
* $\delta=-3/77$, with $h$ free and nonzero.

Their intersection is singular by the differential of the last
equation of (2) on the first three. On either stated branch the
four pivots are invertible. Write $r,u,l$ for the three coefficients
of $\bar R$. The three divided rows fix the remaining prefix
coefficients by triangular equations with pivot 3 each.
$$
 \begin{aligned}
 3b_1&=2h^2A/3+7hr/3+2v^2/3-u-32h^3\mu/27,\\
 3j_1&=2h^2B/3+7vr/3-l+8h^2v\mu/9,\\
 3k&=-8h^3B/27+16h^2vA/9-hj_1+35hvr/9+hl\\
   &\qquad-b_1v-8v^3/27+vu-32h^3v\mu/9 .
 \end{aligned}                                                    \tag{3}
$$
The [symbolic check](ninth28_symbolic.py) derives (2) and (3)
by multiplying the original factors. It verifies the reconstruction
of the residuals separately by lexicographic division in
$\mathbb Q[U,Z,\text{parameters}]$.

The reduced variables, indexed from zero, are

| indices | variables |
|---|---|
| 0, 1 | free one of $\delta,h$, then $v$ |
| 2 through 8 | coefficients of $\bar S,\bar R$ |
| 9 through 11 | coefficients of $D-\delta H$ on $Z,U^2,U$ |
| 12, 13 | $\alpha,\zeta$ |
| 14 through 25 | coefficients of $E_F,E_G$ |
| 26, 27 | $r_0,s_0$ |

The remaining slots are $32,30,29,\ldots,5,3$. Require slot 3
to be $z$ and all the others to vanish. The original derivative
is invertible exactly when this reduced derivative is invertible
at the reconstructed points, by the seven triangular eliminations.

## 2. First order of the fourth pivot

Consider actual implicit solutions approaching one of these
limiting inverses with $h\to0$. In this section values bearing a
subscript 0 in a limit formula refer to the limiting inverse.
Take $\gamma\ne0$ tending to zero and assume
$$
  |D_2|+|D_3|+|D_5|+|[31]Y_*|+|[34]Y_*|=o(|\gamma|).
                                                                    \tag{4}
$$
This is the physical hypothesis of NINTH-44. With $K$ defined
there (including the lower terms of $\Omega$), the symbolic check
gives at $h=0$ after (3)
$$
   3[31]K-v[34]K=-2J_*,
 \qquad
 J_*=u(2l-14rv/3)+v^2(70rv/27-7l/3).
$$
The identity holds for every $\mu,A,B,C$.

To use (2) at nonzero scale, first set $D_2,D_3,D_5$ to zero
in the undivided expression $F^0G+r_0T+s_0H$, retaining all
other parameters. This changes the slots by $o(|\gamma|)$ by
smoothness. The change in $G$ from its value at $\gamma=0$
is $\gamma t(1-t)(\Omega_1-\Omega_2)/m$. The correction that
this creates in $3[31]\big(F^0G\big)-v[34]\big(F^0G\big)$ vanishes identically
at $h=0$ by the slot identity checked symbolically at arbitrary
$\gamma$. It is therefore $O(|h\gamma|)$. In the other slots
of (2) the correction is multiplied by $h$ or $hv$. Apply the
last row of (2) to the resulting limiting-form expression, still
with the varying inverse parameters. Because $[33]Y_*\to0$
and $[36]Y_*\to1$, the equation for the physical slots becomes
$$
  o(|\gamma|)=h\{v_0(77\delta_0+3)+o(1)\}
                        -6\gamma(J_{*,0}+o(1)).
$$
Consequently
$$
 \boxed{\displaystyle
 \frac h\gamma\longrightarrow\frac{6J_{*,0}}{v_0(77\delta_0+3)},
 \qquad
 \frac g\gamma\longrightarrow\frac{154J_{*,0}}{3(77\delta_0+3)} .}
                                                                    \tag{5}
$$
Here $g=w-he-vd+2de$ differs from $77hv/9$ by $o(|\gamma|)$
under (4). The certificates require $J_{*,0}\ne0$ on this branch.
Thus the actual fourth-product pivot is nonzero, with exactly
linear order in $\gamma$. The other branch has a nonzero limiting
pivot.

## 3. Exact inclusion over the reduced system

The [integer verifier](ninth28.py) reads only the dyadic seeds in
[ninth44.txt](ninth44.txt). It sweeps strips at all horizontal
breakpoints of the squares and requires a gap-free partition of
each vertical interval. The reduced point is proposed by the
coordinate change of §1, one Newton correction and a total-degree
eight Taylor predictor $P$ in the two centered square coordinates
$u_1,u_2\in[-1,1]$. The inverse proposed by a 205-bit ball
computation is rounded to an integer grid. Neither this proposal
nor convergence of the predictor iteration is an assumption.

Write $f,J$ for the reduced equations and their derivative in
the 28 unknowns. The implementation obtains $J$ from the
derivative of the final product in the quotient algebra, then
differentiates the solved prefix (3). The symbolic check compares
all 784 entries, as polynomials, against direct differentiation
on each of the two face branches and on the ordinary branch
$U^4=Z$. In this ordinary case there is one seed, $z=1$, and
no varying face coordinates.

The arithmetic uses arbitrary precision integers on the grid
$1/W=2^{-100}$. The coefficient of $u_1^{d-j}u_2^j$ is stored
at exponent $17d+j$ of an integer polynomial. This encoding is
injective through degree 16. Each scalar represents $p/W$ with
an error at most $e/W$ in absolute coefficient sum. For a second
scalar $q/W$ with error $b/W$, the product discards terms of total
degree above eight. If their integer absolute sum in $pq$ is $T$,
the error bound in grid units is
$$
     45+\left\lceil
       \frac{T+(\|p\|_1+e)b+\|q\|_1 e}{W}
     \right\rceil .
$$
The 45 units cover rounding in all retained coefficients.
Positive integer division uses the ceiling of the divided error
plus 45. Variables $P$ themselves are exact dyadic proposals.

Let $B_0$ be the proposed constant inverse. Compute
$D=I-B_0J(P)$ with its remainder, let $D_1$ be the homogeneous
linear part of its stored polynomial, and put
$R=(I+D_1)B_0$. The code sums the absolute coefficient bounds
of $R$ and $D-D_1+D_1D=I-RJ(P)$, with matrix products accumulated
before taking absolute values. Write these bounds as $R_*,L_*$
and the bound on $f(P)$ as $b_*$. The respective grid denominators
are $W^3,W^4,W$.

For a proposed vector of error radii $r>0$, a second evaluation
groups absolute terms by degrees zero, one and at least two in
the errors. A variable starts with $(\|P_i\|_1,r_i,0)$. Multiplication
uses convolution, folding all terms of degree at least two into
the last entry, and rounds each bound upward. Let $N(r)$ be the
last entries at the output. The verifier requires the strict
componentwise inequalities
$$
            R_*(b_*+N(r))+L_*r<r .
$$
It also checks the strict signs or nonvanishing conditions on
$v,\alpha^2+4\zeta$ and either $h$ or $(77\delta+3,J_*)$.
For each guard the magnitude of its stored constant must exceed
all remaining coefficient bounds, the remainder, and the first
and higher variations in the errors. The discriminant
$\alpha^2+4\zeta$ must be positive.

For fixed real face coordinates consider
$\Psi(w)=w-R f(P+w)$. Let $P_i^+(r)$ denote the absolute coefficient
polynomial of its $i$th component evaluated at $r$. The preceding
test gives $P_i^+(r)<r_i$. Brouwer supplies a real fixed point
$w_*$ in the interior of the box. Use the positive weights
$b=r-|w_*|$. The nonnegative coefficient polynomials give
$$
 |D\Psi(w_*)|\,b
    \le P^+(r)-P^+(|w_*|)
    < r-|w_*|=b .
$$
The first inequality keeps the linear terms of the expansion
from $|w_*|$ to $r$. The second uses
$|w_*|=|\Psi(w_*)|\le P^+(|w_*|)$. Thus the derivative has
operator norm below one in the weighted maximum norm.
In particular $I-D\Psi(w_*)=R J(P+w_*)$ is invertible.
Both square factors are invertible and the fixed point is an
actual regular zero. This argument uses only real coefficient
majorants.

## 4. Physical normalization

The symbolic check uses the two original products with
$\gamma=ma$ and formal independent $a,m$. It verifies the
third product modulo the free span, the exact fourth-product
remainder $z_0-rg$ in slot 3 and zero remainder in all other
active slots after subtracting the required previous multiple.
In the notation of NINTH-44, with
$$
 b_0=b_1-hdA-ve+h^2d\mu,\qquad
 j_0=j_1-hdB-wd\mu+hdv\mu,
$$
the fourth product is
$$
 (H+rZ+(b_0+(h-d)r)U^2+(j_0+(v-e)r)U)(Z+dU^2+eU).
$$
Subtract $(r+hd\mu)H+T$ to obtain the stated remainder, with
$z_0=wdA+eb_0+dj_0-hd\mu w-k$. Hence $r=z_0/g$ is valid at
the physical solution by (5). For the last product the symbolic
test verifies all six top slots and the three exact divided rows,
without fixing the signs of the leading scalar or the table
parameters. Thus the reduced certificate gives regular inverses
of the full 35 equations at the limit, and the implicit function
theorem applies to those equations before elimination at small
physical scales.

For $Q\ne X^4$ put $U=\sigma X$ and $Z=Q/\lambda$ as in
NINTH-44, with $\lambda^9=\eta/(D\sigma^3 z)$.
Here $D$ denotes the coefficient of $Q^9$ in the center.
In $Y/(D\lambda^9)$ the coefficient in slot $4i+j$ from the
perturbation $c_{ij}Q^iX^j$ equals
$c_{ij}\lambda^{i-9}\sigma^{-j}/D$. Slot 3 is $z$, and the
nonfree remaining low rows start at $i=1$. In the three divided
rows and the upper parameters one divides once more by
$\gamma=\lambda^2/D$, with $i\ge8$. For the five terms in
(4) the worst power of $\lambda$ is $-2$. Hence
$\rho=o(|\lambda|^8)$ gives the required convergence and (4).
The odd ninth root works for either sign of $\eta/D$.
For $Q=X^4$, put $s=|\eta/D|^{1/33}$ and
$U=\operatorname{sgn}(\eta/D)X/s$, $Z=U^4$. The undivided low
errors start at slot 5 and are $O_D(\rho s^{-31})$ while the
worst divided power is $-9$. The ordinary certificate has
$h\ne0$. These computations recover the two exponents $8/9$
and $31/33$ and the volume powers $1/8$ and $2/31$ by integrating
the excluded slab in the coefficient of $X^3$. The scaling is
held fixed for the local inverse at each physical target. Every
nonzero scaling gives an invertible triangular coefficient
change, including the four free entries. The limiting argument
only controls the stated cones.

## 5. Replay and margins

Use Python 3.12 and python-flint 0.9 with assertions enabled.
Only the first line below needs the original dyadic
centers. The ordinary seed from the physical test is embedded
in the second script.

~~~text
python -B ninth28.py ninth44.txt --jobs 4
python -B ninth28_symbolic.py
~~~

The [face transcript](ninth28-replay.txt) gives the following
bounds. The guard column is a common lower bound for all
required strict margins in the reduced variables.

| face | squares | $h=0$ | $\delta=-3/77$ | maximum inclusion ratio | minimum guard |
|---|---:|---:|---:|---:|---:|
| $C=1$ | 134 | 123 | 11 | 0.999577532 | 0.049167508 |
| $C=-1$ | 188 | 44 | 144 | 0.999461046 | 0.017947446 |
| $B=1$ | 289 | 176 | 113 | 0.998753270 | 0.028433292 |
| $A=1$ | 230 | 147 | 83 | 0.999737426 | 0.154782316 |
| $A=-1$ | 137 | 104 | 33 | 0.997378778 | 0.036705890 |

Thus 594 squares use the first branch and 384 use the second.
These are counts of certified choices on a closed cover. They give
no uniqueness assertion for the two branches over the same shape.
The [symbolic transcript](ninth28-symbolic-replay.txt) also
certifies the ordinary inverse with ratio at most 0.007812325
and guard at least 0.471439991. This is a classical proof with
an exact arithmetic certificate.
