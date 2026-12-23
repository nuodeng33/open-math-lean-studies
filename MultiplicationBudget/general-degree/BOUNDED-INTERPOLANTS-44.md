# Bounding the two interpolated quadratics before reduction

Use the coordinates and targets of
[DOUBLE-FOUR-44](DOUBLE-FOUR-44.md), with real products and
all boundedness assumptions of its §1, **without** requiring a
lower bound on either discriminant. Positions may merge or tend
to infinity. Write $N_0,N_1$ for the affine interpolant of the
products $PQ'$ in the two arms, evaluated at 0 and 1.
The norm below is on unreduced quadratic forms in the three
formal variables $(Z,U^2,U)$. The substitution of $U^2$ for the
second variable is made only for the output equations.

**Result.** The additional boundedness hypothesis on $N_0,N_1$
in [SPLIT-CONTACT-44](SPLIT-CONTACT-44.md) follows in each case:

1. The table has a limit with $B\ne0$ or $\mu\ne0$.
2. The table is $U^4=\epsilon\nu Z+A U^2+C$ with fixed
   $\nu\ne0$ and $C\ne0$. There is no restriction on $A$.

For the same second table with $C=0$, the proof gives
$N_i=O(1/|\epsilon|)$ and bounded coefficients on $Z^2$.
The case $A>0$ already gives bounded $N_i$ for every $C$.
Here $A,B,C$ are table coefficients. In particular the statement
for $C\ne0$ includes even physical quartics with a constant term
of either sign. The conclusion remains confined to this chart.

## 1. Real interpolation directions

Write (4) of DOUBLE-FOUR-44 as $F_i=R_i+N_i$, so $R_i$ is the
entire factor with its interpolated quadratic removed. Then $R_i$
is bounded in slot coefficients and
$$
          R_i\longrightarrow H_\infty^2+\text{terms of degree at most 12}
$$
along convergent subsequences of the bounded parameters.
The coefficient of slot 16 in each limit is one.
The largest slot of $N_i$ is 8. Thus $N_0N_1$ contributes only
through 16, and $N_iR_{1-i}$ only through 32. The equations
at 40 and 36 still give $a+st=O(\epsilon)$ and
$s+t=O(\epsilon)$ by §2 of that note. Since $\kappa as=1$,
pass to a subsequence with
$$
   s\to s_*\ne0,\qquad t\to-s_*,\qquad a\to s_*^2 .
$$
There is no need here to know the limit of $\kappa$ from slot 32.
In particular the discriminant polynomial tends to
$s_*^2(1-8\theta+4\theta^2)$ with two simple roots
$\tau_\pm=1\pm\sqrt3/2$ straddling $1/2$.

We record a fact about the real interpolation of (3) of that note.
For a sequence of unbounded interpolants take a convergent
nonzero affine limit $P(\theta)$ after dividing by their norm.
At both limiting positions the product away from the poles is
given by
$$
             C_\theta^2/4-\chi_\theta^2/\Delta(\theta),\qquad
             \chi_\theta=E_\theta-\sigma(\theta)C_\theta/2 .
$$
At an exact repeated root one has $\chi_\theta=0$ and the
actual product is $C_\theta^2/4-(P_{\rm arm}-Q'_{\rm arm})^2/4$.
We will use the following alternatives.

* For distinct limiting positions, $P$ vanishes at each strict
  position and is negative semidefinite of rank at most one
  at each limiting pole. At infinity use the value divided by
  $\theta$, which tends to zero for an unbounded normalization.
  In fact the rational formula (3) grows at most linearly,
  uniformly near infinity.
* At a merged strict position the interpolants stay bounded.
  For finite positions this is the ordinary divided difference
  of a smooth function. At infinity use the homogeneous
  interpolation identity of DOUBLE-FOUR-44 §2.
* At a merged pole $\tau$ the limit is $(\theta-\tau)S$ for
  a nonzero semidefinite matrix $S$ of rank one. For a proof
  let $q$ be the exact moving pole tending to $\tau$.
  On a fixed small neighborhood the rational formula is
  $$
         -\frac{\chi_q^2}{\Delta'(q)(\theta-q)}+P_{\rm reg}(\theta)
  $$
  with $P_{\rm reg}$ and its first derivative uniformly bounded.
  The affine interpolant of $1/(\theta-q)$ at the two positions
  $a_1,a_2$ equals
  $(a_1+a_2-q-\theta)/((a_1-q)(a_2-q))$.
  A nonzero divergent part therefore has the asserted form.
  If one position equals $q$ exactly, $\chi_q=0$ and the regular
  value there is $C_q^2/4$. The discrepancy of the actual product
  from it is a single negative square. Interpolating this
  discrepancy against zero at the other position gives the
  same conclusion.

The argument applies to any fixed scalar diagonal evaluation,
including the coefficient of $Z^2$ alone. It has two consequences.
First,
$$
             P(1/2)\ne0,\qquad P(1/2)\text{ is semidefinite}.       \tag{1}
$$
Indeed with two distinct poles it is a strict convex combination
of negative semidefinite forms. With only one pole it is a
nonzero multiple of a single signed square, since the other
position cannot tend to $1/2$. Second, if the $Z^2$ coefficient
there is zero, all $Z^2,ZU^2,ZU$ coefficients of **both**
endpoint values vanish. This follows from semidefiniteness at
the poles in the first case, and from the single signed square
in the other cases. For the unscaled coefficients
$X_i=[Z^2]N_i$ the scalar version of (1) gives
$$
             X=\max(|X_0|,|X_1|)=O(1+|X_0+X_1|).                 \tag{2}
$$
Otherwise division by $X$ would contradict (1) for the
scalar affine interpolant. These conclusions hold even if the
two arm products have no uniform individual bound.

## 2. The unscaled large direction

Suppose $M=\max_i\|N_i\|\to\infty$ and let $P(i)=\lim N_i/M$.
In rows above 16 divide the output by $M$. The quadratic term
$N_0N_1$ is absent there. The top remaining row, 24, gives zero
$Z^2$ coefficient of $P(0)+P(1)$. By §1 each $P(i)$ therefore
contains only $U^2,U^3,U^4$ before reduction. This individual
vanishing is useful because the terms of degree 12 in the
two $R_i$ need not coincide.

Now the only terms above 16 after division are those of
$H_\infty^2(P(0)+P(1))$, interpreted in the limiting table.
As $H_\infty^2$ is monic at 16, a nonzero leading coefficient
of its other factor in any slot 1 through 4 cannot disappear.
Thus the reduced sum is constant. Before reduction the sum must be
$$
                       P(0)+P(1)=k(U^4-AU^2),                   \tag{3}
$$
with $k\ne0$ by (1). The coefficients on slots 4 and 1 imply
$k\mu=kB=0$ in the limiting table. This proves case 1.
Moreover (3) is indefinite as a quadratic form in $(U^2,U)$
if $A>0$, which is impossible by (1).

## 3. A lower bound on the growth if $C\ne0$

From now on $B=0,\ \mu=\epsilon\nu$, with $\nu\ne0$ fixed.
We have
$$
              X=O(1+\epsilon^2 M).                               \tag{4}
$$
Indeed in slot 24 of $N_0R_1+N_1R_0$ the contribution of $X_i$
is $(1+O(\epsilon))X_i$. The coefficients on all other raw
entries are $O(\epsilon^2)$. To see the two powers, a reduced
$U^4$ term in slot 4 costs $\epsilon$ and must multiply the
slot 20 of $R_i$, also $O(\epsilon)$. The mixed slots 5 and 6
require a further reduction to a pure power, and a mixed term
in the fourth $Z$ block of $R_i$, again costing a power each.
The other contributions have the same or smaller order.
Using the bounded target and (2) proves (4).

In slot 16 the only contribution from $N_0N_1$ is $X_0X_1$.
The linear part divided by $M$ tends to $kC$ by (3).
Indeed each $P(i)$ now reduces to degree at most three, so
the terms of $R_i$ at degrees at most 12 give no contribution.
The right side and $R_0R_1$ are bounded. Hence
$$
                   X_0X_1/M\longrightarrow-kC .                 \tag{5}
$$
For $C\ne0$ equations (4) and (5) force
$\liminf|\epsilon|^4 M>0$.

If $C=0$, use slot 20 instead. The contribution of the
$U^4$ coefficients is
$\epsilon\nu([U^4]N_0+[U^4]N_1)+O(\epsilon^2 M)$.
The $X_i$ terms are $O(X)$. After discarding those terms, the
coefficient of $\epsilon$ in the linear combination is
$\nu([U^4]N_0+[U^4]N_1)$ plus terms using $ZU^2,ZU$ only.
This follows by multiplying the two bounded rows and is
verified by the script below. In particular it does not require
either pure $U^2$ or $U^3$ entry to be $o(M)$ separately.
If $|\epsilon|M$ were unbounded, divide slot 20 by $\epsilon M$
on that subsequence. Equation (4) makes the $X_i$ terms negligible,
leaving $\nu k=0$, a contradiction. This proves the stated rate
and hence $X=O(1)$ at $C=0$.

## 4. The physical change of scale

Assume $C\ne0$. Put $V=\epsilon Z$, so
$$
                   V=(U^4-AU^2-C)/\nu .
$$
The table is now an ordinary polynomial ring in $U$.
Write $\widehat N_i=\epsilon^4 N_i(V/\epsilon,U)$ and
$\widehat F_i=\epsilon^4 F_i(V/\epsilon,U)$. The bounded part
has coefficientwise limits
$$
 \widehat F_0-\widehat N_0\longrightarrow V^4(1+s_* V),\qquad
 \widehat F_1-\widehat N_1\longrightarrow
                         V^4(1-s_* V+s_*^2 V^2).
$$
By (1) of DOUBLE-FOUR-44 the physical output multiplied by
$\epsilon^8$ tends to $V^8+V^{11}$ modulo
$\langle1,U,U^2,V\rangle$. The final old terms go to zero.
Each physical quadratic lies in
$$
       \langle V^2,VU^2,VU,U^4,U^3,U^2\rangle .                  \tag{6}
$$
The six elements have distinct degrees $8,6,5,4,3,2$ in $U$,
so the raw and ordinary coefficient norms on (6) are equivalent.

The two $\widehat N_i$ must remain bounded. If exactly one
diverges on a subsequence, divide by its norm. Its limiting
nonzero polynomial times the bounded factor of degree at
least 20 would have to be a free readout, which is impossible.
If both diverge, divide by the product of their norms. The two
nonzero normalized polynomials have degrees at least two,
with product of degree at most four. Both must be multiples of
$U^2$ by (6). Thus $|[U^4]\widehat N_i|$ in basis (6) is
$o(|[U^2]\widehat N_i|)$ for each side. In unscaled coordinates
the two coefficients have the same factor $\epsilon^4$.
This contradicts (3), which gives $[U^4]\big(N_0+N_1\big)/M\to k\ne0$.

Take limits $P_i^*=\lim\widehat N_i$ in (6). In particular
$|\epsilon|^4 M$ is bounded because no basis coefficient is
scaled by a factor smaller in magnitude than $|\epsilon|^4$.
By §3 it tends on a further subsequence to some $b_*>0$.
For each of the three mixed coefficients in the physical
$V,U$ basis let $m_iV+d_i$ be the corresponding part of
$P_i^*$. Above slot 16 the product $P_0^*P_1^*$ makes no
contribution. All the mixed coefficients in
$$
        (1-s_* V+s_*^2 V^2)(m_0 V+d_0)
             +(1+s_*V)(m_1 V+d_1)
$$
must vanish after multiplication by $V^4$. Equivalently this
displayed polynomial is identically zero. Its coefficient
matrix in $(m_0,d_0,m_1,d_1)$ has determinant $3s_*^4\ne0$.
Hence all three mixed parts are zero.

By (6) one can now write
$$
              P_i^*=a_i V^2+b_i(C+\nu V),\qquad
                         b_0+b_1=b_* k\ne0 .
$$
In fact $b_i$ is the limiting coefficient on $U^4$ in (6),
and its companion on $U^2$ must be $-A b_i$.
Read the pure $V^3,V^2,V^4$ coefficients of the limiting
output, in this order. After division by the nonzero
limiting $\kappa$ the equations are
$$
 \nu(a_0b_1+a_1b_0)=0,\quad
 \nu^2 b_0b_1+C(a_0b_1+a_1b_0)=0,\quad
 C(b_0+b_1)+a_0a_1=0 .
$$
Thus one $b_i$ vanishes and the other is nonzero. The first
equation forces the corresponding $a_i$ on the zero side to
vanish. This contradicts the last equation since $C\ne0$.
The proof covers $A=0$ and either sign of $C$.

## Checks

[bounded_interpolants44.py](bounded_interpolants44.py) uses
symbolic slot multiplication with unrestricted bounded lower
prefix entries. It checks the linear terms and powers of
$\epsilon$ in §§2 and 3, the determinant in §4 and the pure
physical coefficients. Run `python -B bounded_interpolants44.py`
with SymPy and assertions enabled. See the
[replay](bounded-interpolants44-replay.txt).
