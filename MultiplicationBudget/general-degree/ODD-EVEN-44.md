# A transverse regularity theorem at degree 44

Work on the real centered monic slice, with seven nonscalar products.
Set $c_*=Y_{42}/22$, $B=X^2+c_*$ and write
$$
 Y=P(B)+X\sum_{j=0}^{20} r_j B^{20-j},
 \qquad P_{22}=1,\qquad P_{21}=0.
$$
In particular $r_0=\gamma=Y_{41}$ and
$r_1=\Delta=Y_{39}-20c_*\gamma$.
Together with $c_*$ and $P_0,\ldots,P_{20}$ the $r_j$ are smooth
independent coordinates by triangular substitution.

**Theorem.** Fix any center $Y^0$ with $\gamma=\Delta=0$ and
at least one nonzero odd coefficient among degrees $3,5,\ldots,37$.
Let $d$ be the least $j$ with $r_j(Y^0)\ne0$, $2\le d\le19$,
so the highest nonzero odd degree there is $41-2d$.
Every differentiable arc through this center with
$(\gamma',\Delta')\ne(0,0)$ admits regular exact real seven-product
programs throughout a punctured interval on both sides.

More precisely, near this center a target without such a program satisfies
$$
 \boxed{\quad
 s=\max\{|\gamma|^{1/d},|\Delta|^{1/(d-1)}\}
 \ \lesssim\ \max_{2\le j<d}|r_j|^{1/(d-j)} .
 \quad}                                                        \tag{1}
$$
Take an empty maximum to be zero. For $d=2$ the whole neighborhood
off $\gamma=\Delta=0$ is therefore regular, and the neighborhood
lies in the same-degree real closure. For $d>2$ the fraction of a
radius-$r$ ball about $Y^0$ without a regular program is
$$
                             O(r^{3/(d-2)}).
$$
These are upper bounds on possible misses. Other rows can be arbitrary
at the center. In particular this covers $A_{11-p}$ as the highest
odd term in the quartic expansion with $b=\Delta=0$, $2\le p\le10$,
where $d=2p-2$. The odd values of $d$ cover the intervening degrees.

The proof uses a limiting ring and a certificate for **all** real
ratios of the three indicated odd coefficients. No neighboring budget
is involved.

## 1. Regular solutions in the limiting ring

Use the products and slots from [SEVEN-CONE-44](SEVEN-CONE-44.md).
The parameters of the upper rows are $a$ in slot 41 and $\xi$ in
slot 39. Fix both externally and omit the input $x_5$ of that chart.
The 36 unknowns have indices $0,\ldots,4,6,\ldots,36$.
The output equations use slots $40,\ldots,3$ except $39,4$.
Slot $2i+u$ means $Z^i U^u$ with $u=0,1$.
The four readouts at slots $0,1,2,4$ are free.

**Limiting lemma.** In $\mathbb R[Z,U]/(U^2)$ and for each
$2\le d\le19$, the target
$$
                 Z^{22}+U(aZ^{20}+\xi Z^{19}+qZ^{20-d})           \tag{2}
$$
has a real solution with nonsingular 36 by 36 Jacobian, $\kappa>0$
and $g\ne0$, whenever at least two of $a,\xi,q$ are nonzero.

Indeed substitute $(\lambda Z,\mu U)$ and divide by $\lambda^{22}$,
where $\lambda,\mu$ are arbitrary nonzero reals. The triple becomes
$$
              (a\mu/\lambda^2,\ \xi\mu/\lambda^3,\
                   q\mu/\lambda^{2+d}).
$$
The chart respects this substitution. After substitution divide
$H,T_0,M,R_0,N,K,F,G$ by powers of $\lambda$ with respective
exponents $4,6,6,4,6,4,12,10$. Every free coefficient changes by
a nonzero scalar, $\kappa$ goes to $\kappa/\lambda^4$ and $g$
to $\mu g/\lambda^3$. The changes on rows and variables are
invertible, so rank is preserved.

Write $z=u/2^{36}$ for a nonzero signed scale selected separately
in each certificate. The five modes of the data cover the following
representatives, with $L=10$.

| Mode | $a$ | $\xi$ | $q$ | range |
| --- | --- | --- | --- | --- |
| $0$ | $1$ | $z$ | $v(L\lvert z\rvert)^d$ | $-1\le v\le1$ |
| $\sigma=\pm1$ | $1$ | $zv$ | $\sigma(Lz)^d$ | $0\le v\le1$ |
| $\pm2$ | $0$ | $1$ | $z$ of the indicated sign | one point |

For $a=0$ both $\xi,q$ are nonzero. Choose $\mu=\lambda^3/\xi$
and a positive $\lambda$ with $(q/\xi)\lambda^{1-d}=z$.
For $a\ne0$ put $\mu=\lambda^2/a$, $C=\xi/a$ and $Q=q/a$.
If $C\ne0$ and $|Q|\le(L|C|)^d$, use mode zero with
$v=Q(\operatorname{sgn}(z)/(LC))^d$ and $\lambda=C/z$.
The records in mode zero use a single positive $z$ for each $d$.
Otherwise $Q\ne0$. Set $\epsilon=\operatorname{sgn}_+(C)$,
taking $+1$ at zero, and use mode $\sigma=\operatorname{sgn}(Q)\epsilon^d$
with $v=L|C|/|Q|^{1/d}$ and
$\lambda=\epsilon |Q|^{1/d}/(Lz)$.
All cases include their endpoints. The 93 records verifying these
representatives are explained in Section 3.

At a single nonzero term of (2) this particular full-rank claim
would be false. A one-parameter rescaling preserves the target and
moves $\kappa>0$, producing a nonzero kernel vector. The use of two
nonzero terms in the lemma matters.

## 2. Returning to genuine real products

Suppose (1) fails along targets tending to the center. Then $s>0$,
$s\to0$ and $r_j=o(s^{d-j})$ for $2\le j<d$. Put
$$
 Z=s B,\qquad U=s^{d+2} X,\qquad
 U^2=s^{2d+3} Z-c_*s^{2d+4}.
$$
This substitution gives an honest basis by degrees at each $s>0$.
In $s^{22}Y$ the even rows are $P_i s^{22-i}$ and the odd rows
$r_j s^{j-d}$. Thus along a subsequence the active target converges to
(2) with
$$
  (a,\xi)=\lim(\gamma/s^d,\Delta/s^{d-1}),\quad
  \max(|a|,|\xi|)=1,\qquad q=r_d(Y^0)\ne0.
$$
All intervening odd rows go to zero by hypothesis and the lower
rows by boundedness. This is the reason that triples, including
both two-term endpoints, suffice.

The equations depend polynomially on the two coefficients of the
relation $U^2=\tau Z+\rho$, the upper rows $a,\xi$, and the 36
remaining targets. The implicit function theorem at the limiting
solution gives a regular real solution for every sufficiently late
target in the subsequence, with both strict guards preserved.
The product identities of SEVEN-CONE-44 use only this quadratic
relation and the ability to form $1,U,Z,Z^2$. They allow $a=0$
here because $U$ is defined without any division by $a$.
The first two products form $X^2$ and $Z^2$, the next two give
$H,T_0$ using $g\ne0$, and the two signed products using
$\sqrt{\kappa}$ followed by $FG$ complete the seven products.
Restore the free readout and divide by $s^{22}$.
For each such target the value of $s$ can be held fixed for nearby
targets. Vary $c_*,a,\xi$ directly, solve the 36 equations and
restore the four free rows. This supplies a smooth local right
inverse on the 43-dimensional slice, and proves (1) by contradiction.
Input translation and rescaling the output extend this conclusion
off the slice at degree 44.

For $d>2$ all $r_j$ with $2\le j<d$ are $O(r)$ in the ball.
Consequently a miss would require
$$
          |\gamma|\lesssim r^{d/(d-2)},\qquad
          |\Delta|\lesssim r^{(d-1)/(d-2)} .
$$
In our smooth coordinates the corresponding relative volume is
$O(r^{2/(d-2)}r^{1/(d-2)})$. Both exponents of the coordinate
bounds exceed one, giving the arc statement as well. Nothing here
forces a regular program at the center itself. Centers whose only
possible odd coefficient is the free linear term are outside this
theorem.

## 3. Exact verification

Run `python -B odd_even44.py --jobs 2` with python-flint and assertions
enabled. The [verifier](odd_even44.py) reads [93 records](odd-even44.json)
and uses [integer arithmetic](odd_integer.py). See also the
[independent projected verification](ODD-AUDIT-44.md).
See the [replay](odd-even44-replay.txt). Each record contains
$[d,\mathrm{mode},u,l,r,\mathrm{seed}]$. For the interval modes take
$v$ on $[l,r]/2^{16}$, affinely parametrized by $t\in[-1,1]$.
The script checks the partition for each mode and $d$. Point records
use $l=r=0$. The seed contains 36 integers in units of $10^{-15}$.

For the equations themselves the chart reduces to
$$
\begin{aligned}
 H&=Z^4+hZ^3+v_0UZ^2+
              \big(h(7v_0-a)/3+\xi/4\big)UZ,\\
 T_0&=Z^6-(h/3)Z^5+((a-v_0)/3)UZ^4+
          (-hv_0/3+\xi/4)UZ^3+x_1Z^3+x_2UZ^2+x_3UZ,
\end{aligned}
$$
where $h=x_0$, $v_0=x_4$ and
$36g=4h(77v_0-14a)+9\xi$. The remaining formulas are those of
SEVEN-CONE-44. Multiplication just discards products of two odd slots.
The Jacobian is obtained by differentiating $FG$ backwards.
For example the derivatives for $M,R_0$ are $2MG+R_0(F+x_{22}G)$
and $2\kappa R_0G+M(F+x_{22}G)$, with the corresponding negatives
for $N,K$. The script also compares all columns to exact directional
derivatives at an integer test point.

Here are details of the tube test. All bounds use coefficient
absolute sums in $t$, followed by the maximum norm on vectors or
maximum row sum on matrices. Propose a polynomial $p(t)$ of
approximate solutions and a polynomial matrix $D(t)$ of approximate
inverse derivatives. The grid is $1/W$ with $W=3\cdot 2^{150}$.
A numerical matrix inverse is used only to propose grid entries.
The following checks are exact over the integers, with common
denominators $W^{18}$ for residuals and $W^{17}$ for derivatives.
The endpoints and affine target coefficients are represented
exactly, since $W^6$ contains $2^{900}$ and $36d+17\le701$.

Let $f$ be the 36 equations and $J$ their derivative at $p$.
Write $\widehat J$ for the truncated grid approximation of $J$.
The bound on $\|J-\widehat J\|$ includes the full discarded tail
and one grid unit per retained coefficient in each matrix entry.
The residual and $I-D\widehat J$ use the full polynomial products.
For the error radius $h_*=2^{-37}$ replace each variable $p_i$
by its coefficient absolute sum plus $h_*e$, replace external
coefficients by their absolute sums, and turn subtractions into
additions. Write $b_{im}$ for the resulting coefficient of $e^m$
in equation $i$. Then
$$
 T=\max_i\sum_{m\ge2}m b_{im}
$$
bounds $h_*$ times the variation of the derivative on that box, by
differentiating each majorizing monomial. The script verifies
$$
 \|I-D\widehat J\|+\|D\|\,\|J-\widehat J\|+
       \frac{\|D\|}{h_*}\big(\|f(p)\|+T\big)<1 .
$$
It also checks the two strict guards throughout the tube.
Thus $x\mapsto x-Df(x)$ takes the box into itself and contracts
there for each $t$. The same inequality implies nonsingularity of
the full derivative at the fixed point. The largest certified
upper bound on the displayed left side is $0.120707027$.
