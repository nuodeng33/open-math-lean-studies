# Independent checks of the six-product open region

The checks here concern [SQUARE-REGION-32](SQUARE-REGION-32.md)
and [TILT-RANK-32](TILT-RANK-32.md). The main steps susceptible to
sign or specialization errors are the change of pivots at infinity,
the two small-angle contributions, and the order of the two limits.
The region argument passes these checks. The [script](square_region32_check.py)
uses [square_zero32.py](square_zero32.py) for the original seven rows.
Its [replay](square-region32-review.txt) can be reproduced with
`python -B square_region32_check.py` using SymPy and python-flint.

## 1. Normalize before eliminating

Assign the original gate variables $j,g,f,W,d_g,V_g$ weights
$1,2,1,2,1,2$. Assign the six scaled labels weights one through six
and $\alpha,\eta,\rho$ weights $2,3,4$. If a monomial has weight
$k-2i$ in a row of weight k, multiply it by $d^i$, where d is
the inverse square of the normalization radius. With J the normalized
j, use
$$
  \alpha=H\nu+r^2-6J^2-3d/2,\quad
  \eta=Hr-4J^3-(2\alpha+3d)J,\quad
  g=H/2+\alpha+J^2+d/2 .
$$
All weights and both vanishing pivot equations are checked before
taking determinants. In order $F,G,rR_4,L,n$ the resulting row
weights are $4,5,7,7,3$. Here $rR_4$ already includes division by f.

For the projection of the simultaneous zero set of $\beta,P_*$,
let $H^2=s$ be the equation $P_*=0$. If a polynomial in H reduces
to $a+bH$ its multiplication determinant in this quotient is
$a^2-sb^2$. Applying this to $H\beta$ gives degree ten and leading
coefficient $-480$ in j. Its specialization at zero scale is
coprime to the corresponding shape determinant. Since the degree-ten
polynomial keeps its leading coefficient, no common component
can be lost to infinity under this specialization.

For the large-radius rank test put the normalized tilt equal to
$e u$ and $d=u^2$, retaining terms through degree two in u.
The determinant on $F,G$ starts with
$$
 u^2\big(4e^2(8J^2-3)(32J^4-20J^2+1)-2\big),
$$
and the determinant on $F,rR_4$ starts with $-4Jeu$.
In unscaled notation of TILT-RANK-32 a sequence of zeros of the
first minor approaching infinity must have $\lambda=O(|e|)$.
Passing to a subsequence with $J\to0$ is impossible by the strictly
negative coefficient at zero. Thus the second minor cannot vanish
along such a sequence. At $p=0$ the small-$J$ alternative holds
by the elementary bound on $j_c$. On compact sets the original
two-row pivot is strict.

The replay also checks parity before division by the rank pivot.
At the starting section, under simultaneous reversal of $J,r,C$
and the three odd label columns, the signs on $F,G,R_4,L$ are
$+,-,+,-$. The determinant in columns $C,M,1$ therefore has even
parity, and L is odd on its zeros. At the origin $R_4=-1/16$
and the b coefficient of L is $-3/16$ after solving the first pair.
This gives the starting value zero for the signed count.
At $T=0,\ p>0$ the fourth-row multiplier is $[F,G]/r>0$,
so the only crossing contributes $+2$ with the original sign.

## 2. Check the three possible balances separately

Use $q=T/j,\ e_0=j^{-2}$ and set $q=u\tau,\ e_0=\tau^k$ for
$k=1,3,4$. The code solves the shape near $H/j^2=-2$ by triangular
coefficient correction in $\tau$ and retains the factor r on
the fourth row. This factor tends to $-2$ after normalization.
The table restores its sign and lists the first terms of the
two numerators of (6) in TILT-RANK-32.

| k | Order | $K U_0-JG_0$ | $K L_0-P_1G_0$ |
|---|---:|---|---|
| 1 | 3 | $-6+2bu$ | $-45/2+9bu$ |
| 3 | 7 | $2bu+Bbu^4$ | $9bu+4Bbu^4$ |
| 4 | 8 | $Bbu^4-BYu^8$ | $4Bbu^4-4BYu^8$ |

The substitutions with a free u test all monomials through each
lower face. A fourth calculation at $k=6$ gives
$K=-e_0-B^2q^6/2+o(e_0+q^6)$. For $k=1$ and $k=3$, $K\sim-e_0$.

On the first balance $u=3/b$, the second numerator coefficient
is $9/2$ and the derivative sign of the first is that of b.
The product with the root and the restored L has sign $-1$.
On the second, $Bu^3=-2$, the second coefficient is $bu$ and
the derivative of the first is $-6b$. This gives $+1$ for either
sign of B. On the third the nonzero limit would have $u^4=b/Y<0$.
The order comparisons are for fixed labels. No lower bound on
$|b|$ uniform in the later sequence is required.

At finite angles the scaled determinant is $-2H\nu b_c g$ with
$H,\nu<0$ and $b_c$ of sign B. When $p$ is large the derivative
of $j/T$ along the section has negative sign since its principal
part is $-p/T^2$. The recovered last row has factor $T^7$.
This yields exactly $\operatorname{sgn}(B g'L)$ in
[TILTED-SQUARE-32](TILTED-SQUARE-32.md). The angular example
with sum $+2$ does not by itself contradict the region theorem.
It is the case where one needs the fixed-section argument.

## 3. The zero-first-layer restrictions

There is a direct simplification of (4) of SQUARE-REGION-32.
Write $F=aw+q(ba+c+3a^2/2)+3q^2/8-x$ and $T_F=F_a$.
On its zero set the values of y are exactly
$$
          Aw+2ax-wa^2+\frac q4(w+T_F)\ \pm T_F\sqrt L .              \tag{1}
$$
The original expression minus this one is $2aF$.
At $w_0>0,\ x_0=y_0=0,\ D_0=0$ the bounded branch has
$a=-c_0q/w_0+O(q^2)$, so its positive choice in (1) starts with
$w_0(1/2+1/\sqrt8)q$. This is a strict positive test at one fixed q.

If $w_0=x_0=y_0=0,\ b_0<0$ and $c_0<b_0^2/6$, the limiting
quadratic after division by q has discriminant
$b_0^2-6c_0-9q/4$. A nonzero root a at zero exists even if
$c_0=0$, since the sum of the two roots is nonzero.
Dividing (1) by q along that branch gives the opposite nonzero
limits $\pm(b_0+3a)\sqrt{a^4+D_0}$. Fix a small positive q
first, then perturb the data. The two values still straddle the
perturbed y and the positive upper turn is simple. One can follow
the chosen a branch to that turn and return along the other sign
of the square root. This is one connected path, whether or not
the perturbed component extends down to zero. A root exactly at
the turn belongs to the excluded finite set in y. Thus the
necessary inequality really is $c_0\ge b_0^2/6$.

## 4. Why the two limits do not need to commute

For each fixed tuple first vary p to infinity to obtain its angular
bound. This forces $|w|+|x|+|y|\le C|B|^5|z|$. In the subsequent
normalized sequence choose one large p using the **limiting**
coefficients and the cutoff in [FINITE-ESCAPE-32](FINITE-ESCAPE-32.md).
Hold this p fixed for the rest of the comparison. In particular,
$p$ is never allowed to vary with the sequence.

To check the fixed-p escape estimate, put $N=|t|\lambda$ and
$T=t/M$. If $|t|\to\infty$, then $N\to\infty$ by (4) of that
note. If $|T|$ stays bounded away from zero one has $M=O_p(N)$.
The upper label contributions relative to $|z'|N^6$ are
$O_p(|B|^5/\delta)=o(1)$, and for the lower labels the bound is
$O_p((1+M|B|^5)/N^4)=o(1)$. This proves $T\to0$.
Now $z't/y'$ tends to a nonzero negative number. In that coordinate
the residual divided by $y't^5$ tends in $C^1$ to a linear function
with slope one since $|y'/(Mz')|\le C|B|^5$. The escaping root,
if present, is unique and simple. Its sign contribution is $+1$.
Only the absolute bound of one is needed in §3 of SQUARE-REGION-32.

For the bounded roots the script solves at the large fixed section
as a separate expansion in $j^{-2}$. It recovers the fourth, second
and n rows, including the n coefficient of $y_0t^5$ whose normalized
order is $-1$ in $j^{-2}$. At $b_0<0$ the small-root residual
coefficient is $45/2-27=-9/2$. The small root contributes $-1$ and
at most one other real root can contribute. At $b_0=0,D_0>0,z_0>0$,
the two bounded roots instead give $45/2-18(6/5)=9/10>0$.
The other real roots at $t=u\sqrt p$ have negative leading residual
$-18c_0u^2-4D_0c_0u^6$. The sum is four. Both comparisons exclude
the required count two.

## 5. Labels and ordinary coefficients

For a fixed center, the incidence variables $j,T,C,M,b,c$ are
unconstrained before the four label pivots on $P_*\ne0$.
The two exceptional divisors, their finite common locus, the two
guard loci and the critical-value set have images of dimension
at most five by TILT-RANK-32 §3. On the rectangles that only give
stability in the reduced equations, each original tuple in the
sequence uses that same global exclusion. No genericity assumption
on a limiting normalization face is needed.

On the centered monic slice one may subtract and restore
$e\in\langle1,X,X^2,X^4\rangle$ by the final readout.
For the alternative calculation directly on ordinary directions,
write $h=[X^4]e$ and let $e_7$ be the degree-31 coefficient of the
direction. The centering translation contributes an extra
$-h e_7/8$ in the constant coefficient of the cubic layer,
in addition to the term from $P P'/4$. This correction vanishes
on the centered slice. Taking the slice first, as in the region
proof, then restoring the independent leading coefficient and
translation coordinates avoids the issue. The remaining change
of variables is smooth with invertible derivative, so it preserves
density one and a positive power rate.

These checks are exact algebra and classical arguments. They do
not supply a numerical value of the region constant or a uniform
physical radius.
