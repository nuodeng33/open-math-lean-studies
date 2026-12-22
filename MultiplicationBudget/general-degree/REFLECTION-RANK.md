# No deficient affine fixed centers in the B reflection pencil

**Theorem.** In the [reflection pencil](../degree32/function-field-abc/reflection-pencil/REFLECTION-PENCIL-AFFINE-SUBTOTAL.md)
of the ordered B history at degree 32, take a general even target
in characteristic zero. At **every** point of the affine even
source over that target the nine active odd columns are independent.
With the free linear readout the odd rank is ten. This includes
all divisors of the usual triangular reconstruction. In particular,
every affine fixed center on the normalized pencil is counted by
the ordinary degree of the first-variation map $G_0$, with no
extra rank-deficient term.

The proof bounds the entire exceptional incidence by 12 dimensions
for a 13-dimensional active even target. It uses two simultaneous
polynomial divisions. The same linear coefficient controls the
high and low losses of rank, which is why one must also check
consistency on their **intersection**. Compare the earlier
[partial pivot reduction](../degree32/function-field-abc/reflection-pencil/ODD-RANK-PIVOT-REDUCTION.md).

This pencil reflects the variable $X$ and the target. It is
**different** from [exchanging the two twelves](B-EXCHANGE.md).
Its contributions cannot be added to the terms of that pencil.

## 1. The odd differential

Take the polynomial ordered chart of [J15 §2](../degree32/function-field-abc/J15/README.md)
and write it as
$$
              C T(T+q C+U)+T P+\rho C\bmod E,
        \qquad E=\langle 1,X,X^2,X^4\rangle.                       \tag{1}
$$
Here $T$ is the last degree-twelve factor. In the notation of
J15 take $T=M+U_{\rm old}+a$, $qC+U=-2(U_{\rm old}+a)$ and
$P=V$. This is an invertible polynomial change on the full
affine coordinates. The seventh row of $T$ is unchanged, since
$C_7=0$, and the two higher rows used in it are unchanged.
The change commutes with reflection. Equivalently the two
twelfths in the original pencil, after removing the common
echelon representative, differ by an element of
$\langle C,E\rangle$. More explicitly, in the original pencil's notation
$CD^2+D(CU'+V')+R'$ write $V'=hC+P$ and take
$T=D,\ qC+U=U'+h,\ R'=\rho C\bmod E$. The coefficient of
$X^8$ first gives $q$ or $h$ in the respective decomposition
along $C$. Conversely $U'(0)=-T(0)$ gives
$h=(qC+U)(0)+T(0)$, so this change too has a polynomial inverse.
No division by an odd coefficient occurs.

On the even locus put $Z=X^2$ and write $\Pi_j$ for polynomials
in $Z$ of degree at most $j$. Then $C,T$ are arbitrary monic
polynomials of degrees four and six in $Z$, $U,P\in\Pi_2$ and
$q,\rho$ are scalars. This gives 18 independent coordinates.
There are 13 active even outputs, at degrees 3 through 15 in $Z$.
Set $A=[Z^3]C,\ k=[Z^5]T$.

Divide the odd variation by $X$. The variations of $C,T$ are
$B\in\Pi_2,\ V\in\Pi_4$, subject only to
$$
                   V_3=B_1+A V_4+(k-2A)B_2.                      \tag{2}
$$
This is the derivative of the seventh row.
The variations $w,p$ of $U,P$ are constants.
Adjoin the free linear readout variation $r$. An odd kernel
exists exactly when the following equation has a nonzero
$(B,V,w,p,r)$:
$$
 B(T^2+2qCT+UT+\rho)+V(2CT+qC^2+CU+P)+wCT+pT+r=0.                 \tag{3}
$$
Indeed the active odd outputs after division by $X$ are the
coefficients at $Z^1,\ldots,Z^{14}$, and $r$ removes the one
remaining constant. We count the incidence with the kernel
vector taken up to a common nonzero scalar.

## 2. The main case

Suppose $V_4\ne0$ and normalize it to one. At degrees 14 and 13
of (3) the two equations, with (2), yield
$$
 B=-2D,\quad D=Z^2+dZ+e,\quad d=2A-k,\qquad V_3=A .
$$
Put $K=CV-DT$, $\nu=3q/2$ and $J=K-\nu CD$.
Equation (3) is exactly
$$
     F+wCT+U(K-DT)+PV+pT-2\rho D+r=0,\qquad F=2TJ+qCK.             \tag{4}
$$
The two leading cancellations give $\deg K\le6$. All terms
except $2TJ$ have degree at most ten, whence $\deg J\le4$.

Divide $C$ by $D$ and write
$$
       C=DR+\alpha Z+\beta,\qquad
       T=V(R-\nu)+\alpha Z^3+W,\qquad W\in\Pi_2 .                  \tag{5}
$$
Here $R$ is monic quadratic. The second formula is equivalent
to $\deg J\le4$ with the leading coefficients already specified.
Indeed $V-C$ has degree at most two and
$$
       J=\nu D(V-C)+(\alpha Z+\beta)V-D(\alpha Z^3+W).
$$
Thus the base of (4) is an affine space of dimension 13, with
coordinates $D,R,\alpha,\beta$ (six), $V_2,V_1,V_0$ (three),
$\nu$ (one) and $W$ (three). In particular $A=d+R_1$.
There are eleven equations in the ten linear unknowns
$w,U,P,p,\rho,r$.

### High block

At rows 10 through 7 only $CT$ and $(K-DT)\Pi_2$ occur as
linear columns. The last three have successive leading degrees
10, 9, 8. The block has rank four exactly when $\alpha\ne0$.
To see this, divide by $T$ and retain the positive powers.
Since $K=\nu CD+J$ we have
$$
  K/T=\nu+\nu(d-R_1)Z^{-1}+O(Z^{-2}).
$$
To cancel the three highest terms of $C+(K/T-D)U$ one must
take $U=R+\nu$. Its remaining linear coefficient is
$\alpha+\nu(R_1-d)+\nu(d-R_1)=\alpha$.

### Low block

At rows 6 through 0 use $V\Pi_2,T,D,1$. Without $T$ these
columns have different leading degrees and are independent.
By (5) the remainder on dividing $T$ by $V$ is
$\alpha Z^3+W$. Hence this block has rank six except when
$$
                     \alpha=0,\qquad W_1-dW_2=0,                  \tag{6}
$$
in which case it has rank five.

### Consistency and dimension

In order $10,\ldots,0$ use the augmented columns
$$
       CT,\ (K-DT)Z^2,\ (K-DT)Z,\ K-DT,\
       VZ^2,\ VZ,\ V,\ T,\ D,\ 1,\ F .
$$
At $D=Z^2+2Z+3$, $R=Z^2+3Z+1$, $\alpha=1,\beta=5$,
$V=Z^4+5Z^3+2Z^2+3Z+4$, $\nu=3$, $W=Z^2+2$,
their determinant is $-79796$. At the same $D,R,\nu$ with
$\alpha=\beta=0$, $V=C$ and $W=0$, the four high rows of the
three $K-DT$ columns together with $F$ have determinant 36.
In particular even on (6) consistency imposes a nontrivial
condition.

* For $\alpha\ne0$ the ten linear columns are independent.
  Consistency cuts the dimension of the base to at most 12.
* On $\alpha=0$ but off (6), the full column rank is at least
  nine. High consistency cuts the dimension from 12 to at most
  11, and the solutions add at most one.
* On (6) the rank is at least eight. High consistency cuts
  the dimension from 11 to at most ten, and the solutions
  add at most two.

Both closed bases in the last two bounds are irreducible
by the independent coordinates in (5). The ranks used are
lower bounds obtained from a block triangular minor, so extra
low entries of the high columns do not harm the estimates.

## 3. Lower-degree kernels

If $V_4=0$, the first two rows and (2) force $B_2=B_1=V_3=0$.
If $B_0\ne0$, normalize $B=-2$. Put $K=CV-T$.
The term $2TK$ in (3) has to have degree at most ten, so
$\deg K\le4$. Thus $V$ is monic quadratic with $V_1=k-A$.
Equation (3) becomes
$$
 T[2K+(w-3q)C-U+p]+(qC+U)K+PV-2\rho+r=0 .                         \tag{7}
$$
At degrees 10 and 9 this forces $K=sC+L$ with $L\in\Pi_2$
and fixes $w$. At 8 and 7 it fixes $U_2,U_1$ successively
with pivot $-1$. The parameters $C,V,s,L,q,\rho$ number
$4+2+1+3+1+1=12$ and determine $T=CV-sC-L$.
The remaining columns span
$$
                   V\Pi_2+\langle T,1,K\rangle .
$$
Indeed the column for $U_0$ is $K-T$. The first five columns
are independent by degree. The sixth fails to add rank precisely
when the coefficient of $Z$ in $K\bmod V$ is zero. That is one
proper condition, since $L_1$ occurs with pivot one. Thus the
extra possible free parameter is charged to this condition, and
the dimension remains at most 12.

If $B=0$, the terms $2CTV$ force $V$ constant by degree.
If zero, (3) forces the whole variation to vanish. Otherwise
normalize $V=1$. Then $w=-2$, $q=0$ and
$$
                           CU+P+pT+r=0 .
$$
For $p=0$ this forces $U=0$ and $P$ constant, leaving at
most $4+6+1+1=12$ parameters. For $p\ne0$ the equation
determines $T$ from $C,U,P,p,r$ with $U_2=-p$. Including
$\rho$ there are again at most $4+2+3+1+1+1=12$.

These cases exhaust (3). The projection of the exceptional
incidence to the active even output space therefore has
Zariski closure of dimension at most 12. Adding back the three
free even readouts does not change the strict dimension loss.

## 4. Exact scope in the normalized reflection pencil

Write the 27 active source variables as $(a,b)$, even and
odd, and the map as $(F_e,F_o)$. Use a generic target
$(y,t v)$, with $y$ even and $v$ odd, and complete and
normalize the inverse curve over $t$. Reflection acts by
$(t,a,b)\mapsto(-t,a,-b)$. Work over the algebraic closure
of the parameter field in characteristic zero. At a fixed
point over zero with all coordinates finite the value of
$b$ is zero and $F_e(a,0)=y$. The theorem gives full column
rank of $M_a=\partial_b F_o(a,0)$ there.

In the local valuation, $\operatorname{ord}b\ge
\operatorname{ord}t$ (minimum over components). Otherwise
the leading vector would belong to the kernel of $M_a$.
Consequently $u=b/t$ is integral and the residual coordinates
solve
$$
                 G_0(a,u)=(F_e(a,0),M_a u)=(y,v).
$$
The first-variation map is dominant by the
[earlier exact check](../degree32/function-field-abc/reflection-pencil/verify-reflection-pencil-witness.py)
or by the real regular centers in [THIRD-DROP-32 §1](THIRD-DROP-32.md).
All its points above a generic target are simple.
The family $(F_e(a,tu),F_o(a,tu)/t)$ is polynomial in $t^2$.
Thus each point lifts uniquely, is fixed as a point of the
normalization and has order one for $t$.

All nonfixed pairs over zero contribute even total length.
At any fixed point on the smooth curve the derivative of the
involution is $-1$ since $t$ changes sign, so the order of $t$
is odd. With $D_B$ the genuine generic ordered complex degree,
$$
       D_B\equiv \deg G_0+
       \#\{\text{fixed points over zero with a pole in the source}\}
           \pmod2 .                                                  \tag{8}
$$
This excludes **all** rank-deficient finite fixed contributions.
It neither computes $\deg G_0$ nor excludes fixed points at
infinity. In particular it does not yet prove coverage at degree
32. A common open gap for six products would require the two
terms on the right of (8) to have the **same** parity.

## 5. Verification

The dimension argument is classical. The small determinants in
§2 can be checked by direct integer multiplication.
[reflection_rank.py](reflection_rank.py) expands the differential,
both block identities and the determinants. It also evaluates a
second independently chosen augmented witness. See the
[local replay](reflection-rank-replay.txt). This result has not
been formalized in Lean.

An independent derivation checked all three cases, the conversion
from the earlier reflection chart, and both determinants in §2.
For the second full witness take $D=R=Z^2,\ C=Z^4+Z$,
$V=Z^4+Z+1,\nu=0,W=Z$. With the column $-2D$ for $\rho$
rather than $D$ the augmented determinant is $12$.
