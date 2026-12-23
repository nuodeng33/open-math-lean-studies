# A forced cubic label at the even quartic with a double zero

We use [BOUNDED-INTERPOLANTS-44](BOUNDED-INTERPOLANTS-44.md)
and the notation of [SPLIT-CONTACT-44](SPLIT-CONTACT-44.md).
Here the table is
$$
 U^4=A U^2+\epsilon\nu Z,\qquad A<0,\quad \nu\ne0 .
$$
Use the stronger ordinary error assumption $O(|\epsilon|^i)$ in
slots $4i+j$, $i\ge1$, of DOUBLE-FOUR-44. In the physical
normalization $U=X$ this covers quartics $Q=X^4-AX^2$.
Keep the bounded coordinates of DOUBLE-FOUR-44 and allow the two
real splits to degenerate. **Do not assume bounded interpolated
quadratics.**

**Result.** Suppose the unreduced interpolants $N_0,N_1$
are unbounded on a subsequence. Along a further subsequence
with their maximum norm tending to infinity the low labels
necessarily satisfy
$$
                [7]Y_*/\epsilon\longrightarrow -z,\qquad
                z=\lim[3]Y_*\ne0 .                                \tag{1}
$$
Thus when the three labels converge, this additional escape gives
only a plane already in SPLIT-CONTACT-44. The same exceptional
label list remains necessary without imposing its extra bound on
$N_0,N_1$ in this case. This concerns the specified chart only.

## 1. Bounding the coefficients outside the divergent pair

Write $\tau=|\epsilon|$, $W=U^2$ and
$M=\max_i\|N_i\|\to\infty$. By the preceding bounded-interpolant
argument, $\tau M=O(1)$ and each $[Z^2]N_i$ is bounded. The sum
of the limiting quadratic forms after dividing by $M$ is
a nonzero multiple of $W^2-AU^2$, which has rank two on the
formal variables $(W,U)$. The interpolation alternatives there
force two distinct limiting poles
$$
                     \theta_\pm=1\pm\sqrt3/2 .
$$
The two limiting negative squares are linearly independent as
squares, and their linear forms on $(W,U)$ are independent.

The coefficients of $ZW,ZU$ in $N_0+N_1$ are bounded.
Indeed use slots 22 and 21. Their linear terms from the
interpolants are precisely these sums up to bounded errors
from $[Z^2]N_i$ and $O(\tau M)$. The quadratic product has
degree at most 16. At each pole the mixed vector of its
quadratic product is a bounded vector plus a multiple of the
$(W,U)$ part of the linear form of the negative square. This
follows from $P Q'=C_\theta^2/4-(P-Q')^2/4$. The two directions
stay uniformly independent and the interpolation weights for
the sum stay away from zero, since $1/2$ is strictly between
the poles. Hence the two mixed vectors are individually bounded.

Use the scaled prefix (2) of DOUBLE-FOUR-44, writing its five
entries as $(\epsilon h,b,j,\epsilon k,\epsilon v)$ in the
unperturbed formula. The actual upper errors give additional
terms of order $O(\tau^6)$ in the prefix. The bounds on $h,v,k$
and the limits of the scalar parameters still hold. Indeed the
first appearance of a possibly unbounded block of $N_i$ of
degree below four is at slot 27. We use $s,t,a,\kappa$ for the
parameters in (4) there, so $s\to1,t\to-1,a\to1,\kappa\to1$.
In fact all these errors are $O(\tau)$ from the scalar equations
at 40, 36 and 32.

Write
$$
 F_i=\sum_{j=0}^6 Z^j(A_{ij}+B_{ij}W+C_{ij}U+D_{ij}U^3),
 \qquad i=0,1 ,
$$
for the reduced factors in (4). Here $C_{ij}$ are block entries,
distinct from the linear forms $C_i$ of that chart. Put
$$
 \begin{array}{c|rrrr}
 j & A_{ij}&B_{ij}&C_{ij}&D_{ij}\\ \hline
 0&\xi_i&(-1)^i L+\bar l&u_i&d_i\\
 1&g_i&n_i&m_i& D_{i1}\\
 2&f_i&B_{i2}&C_{i2}&D_{i2}
 \end{array}                                                       \tag{2}
$$
In this display $u_i$ denotes the coefficient on $U$ in the
constant block, and $\bar l$ its counterpart on $W$ averaged over
the two sides. The $\xi_i,f_i,g_i,u_i,m_i,n_i$ are bounded
because $\tau M=O(1)$ and $W^2=AW+\epsilon\nu Z$.

The $d_i$ are bounded as well. In slots 27 and 23 divided by
$\epsilon^2,\epsilon$ the matrix on them tends to the triangular
matrix with rows $(1,0),(-1,1)$. The terms involving $B_{i0}$
are bounded even after division since $\tau B_{i0}=O(1)$.
All other terms are bounded by the slot calculation in §2.
Then slot 18 gives $\bar l=O(1)$, since the coefficients on
the two $B_{i0}$ differ from one by $O(\tau)$. The two limiting
negative squares therefore have zero mixed $WU$ coefficient.
One lies along $W$ and one along $U$. Denote their actual
positions by $\theta_W,\theta_U$. They tend to $\theta_+,\theta_-$
in some order. The reduction $W^2\mapsto AW$ in the limiting
algebra is nonzero. Thus the two interpolated reduced $W$
coefficients have divergent opposite leading terms,
$$
                   |L|\asymp M,\qquad \rho=1/|L|,
                    \qquad \tau=O(\rho).                         \tag{3}
$$

## 2. Estimates retaining parity

Let $x_i,y_i$ denote the $W,U$ entries of the two affine $C_i$
and $p_i,q_i$ those of the affine $E_i$. Define $X$ as the
maximum of the absolute values of $x_i,p_i,h,b$ and $Y$ as
that of $y_i,q_i,v,j$. Put $D,m,n,S$ equal to the respective
maxima of $|d_i|,|m_i|,|n_i|,|u_i|$. In the following inequalities
the implied constants may depend on the limiting sequence of
bounded parameters.

For reference the following block bounds follow by expanding
(2) and (4) of DOUBLE-FOUR-44, with
$\mathcal Y=Y+\tau^4$.

| block | pure | $W$ | $U$ | $U^3$ |
|---|---|---|---|---|
| 6 | $O(\tau^2)$ | 0 | 0 | 0 |
| 5 | $\epsilon\sigma(i)+O(\tau^5)$ | $O(\tau^3)$ | $O(\tau^3\mathcal Y)$ | 0 |
| 4 | $1+O(\tau)$ | $O(\tau^2)$ | $O(\tau^2\mathcal Y)$ | $O(\tau^4\mathcal Y)$ |
| 3 | $O(1)$ | $O(\tau)$ | $O(\tau\mathcal Y)$ | $O(\tau^3\mathcal Y)$ |
| 2 | $f_i$ | $x_i+O(\tau)$ | $y_i+O(\tau\mathcal Y)$ | $O(\tau\mathcal Y)$ |
| 1 | $g_i$ | $n_i$ | $m_i$ | $O(\tau\mathcal Y)$ |

Here $\sigma(0)=s,\sigma(1)=t$. For these bounds first solve
the divided row 35 to get $k=O(\mathcal Y)$. Indeed its pivot
tends to 3, and in the absence of the odd entries $v,j,y_i,q_i,k$
the left side vanishes by parity. The right side contributes
$O(\tau^4)$. In the rows at 35 and higher only the summand
$\epsilon^3 T^2 K$ of (6) in DOUBLE-FOUR-44 occurs at 35, 37
and 38. Thus the small upper errors in the prefix contribute at
most $O(\tau^5)$ after the division at 35.

We give the estimates used below explicitly,
$$
 \begin{aligned}
 D&\lesssim Y+\tau m+\tau^2 S+\tau^4,\\
 X&\lesssim |x_1-x_0|+\tau+\rho D,\\
 Y&\lesssim |y_1-y_0|+\tau m+\tau^2 S+\rho D+\tau^4,\\
 m&\lesssim Y+\tau S+\rho D+\tau^4,\qquad
 n\lesssim X+\tau/\rho+\rho D,\\
 |u_0+u_1|&\lesssim Y+m+\tau S+D+\tau^4,\qquad
 |u_1-u_0|\lesssim \rho+D .
 \end{aligned}                                                     \tag{4}
$$

To verify the first three bounds use the divided rows as in
DOUBLE-FOUR-44. The coefficient of $U^3$ in the constant
block there differs from $d_i$ by $O(\tau\mathcal Y)$ from
$\alpha_i T$. The coefficient on $ZU$ in the non-$T$ part
is $O(m+Y+\tau^4)$. In the two triangular rows for $d_i$,
the undivided dependence at order zero apart from these two
entries vanishes with $Y,k$. Dependence on $m_i$ starts at
order one and on $u_i$ at order two. This last assertion
uses the parity of the table even with $\tau B_{i0}$ allowed
to vary in a bounded set. For the first-order rows at
$37,33,29,25$ the corresponding equations are
$$
 \begin{aligned}
 3j+q_0,\qquad y_0+q_1-q_0,\qquad
 4v+q_0+q_1+y_1-y_0,\qquad y_0+y_1
 \end{aligned}
$$
with errors $O(\tau(Y+m+D)+\tau^2 S+\tau^4)$.
The four even equations have the analogous leading parts and
errors $O(\tau)$. These order checks are included in the
[script](even_double44.py). For the $O(\tau^6)$ prefix errors,
the largest relevant division below 35 is by $\epsilon^2$.
In the rows through 23 a factor $B_{i0}=O(1/\tau)$ can occur
only against a factor slot at least 21, with an additional
$\epsilon^2$ in that slot. At 37 only the upper summand occurs.

To control $q_0,q_1$ use (4) of SPLIT-CONTACT-44 in the
$W$-position. Write $J=\widehat N_\theta-C_\theta^2/4$,
$\chi=E_\theta-\sigma C_\theta/2$ there. We have
$|J_{WW}|\asymp M$ and
$$
        2J_{WW}\chi_U=J_{WU}\chi_W,\qquad
        2J_{WW}J_{ZU}=J_{ZW}J_{WU}.
$$
The cross term is $O(D+Y+\tau^4)$. Thus
$|\chi_U|\lesssim \rho(D+Y+\tau^4)$.
The row at 33 controls $q_1-q_0$, so this bounds both
$q_i$ using the $y_i$. The even calculation uses $\theta_U$
instead. Combining with the two sums from rows 25 and 26
gives the second and third inequalities of (4), absorbing
small multiples of $X,Y,D$ using the first one.

For the fourth line, the same identities give
$$
 \begin{aligned}
 (1-\theta_W)m_0+\theta_W m_1&=O(Y+\rho D+\tau^4),\\
 (1-\theta_U)n_0+\theta_U n_1&=O(X+\tau+\rho D).
 \end{aligned}                                                     \tag{5}
$$
Indeed the $ZU,ZW$ entries in the noninterpolated parts of
$F_i$ are $O(Y+\tau^4),O(X+\tau)$ respectively. Slots 21
and 22 bound the corresponding sums by
$O(Y+\tau S+\tau^3D+\tau^4)$ and $O(X+\tau/\rho)$, after absorption
of $O(\tau m),O(\tau n)$ from the slot 16 coefficients.
Both positions stay away from $1/2$. Finally use slots 17
and 3 for the last two inequalities in (4). For slot 3,
the large terms are $L(u_1-u_0)$ and $AL(d_1-d_0)$.
All remaining terms are bounded.

## 3. Recovering the two scales of the mixed entries

For clarity, write $a,b,c,d$ for the four coefficient sequences
of one factor in the table and use primes for those of the
other factor. Products of sequences in this paragraph are
ordinary convolution in $Z$. The $U,U^3,W$ parts of their
product are respectively
$$
 \begin{aligned}
  &ac'+ca'+\epsilon\nu Z(bd'+db'),\\
  &ad'+da'+bc'+cb'+A(bd'+db'),\\
  &ab'+ba'+Abb'+cc'+A(cd'+dc')+(A^2+\epsilon\nu Z)dd'.
 \end{aligned}                                                     \tag{6}
$$
These formulas follow from $U^4=AW+\epsilon\nu Z$.
When applying them to the target, the readouts on $H,T$ in
(4) of DOUBLE-FOUR-44 have bounded coefficients and must still
be included.

By (4),
$$
   D\lesssim Y+\tau^2 S+\tau^4,\quad
   m\lesssim Y+\tau S+\tau^4,\quad S\lesssim \rho+Y .
$$
Slot 11, the cubic in the second block, now gives
$$
 |y_1-y_0|\lesssim
 \tau\mathcal Y+\rho\big(D+Y+\tau^2+(X+\tau)S+nm\big).               \tag{7}
$$
Indeed the term using the large entries in (2) is
$L(y_1-y_0+O(\tau\mathcal Y))$. The products of the mixed entries
of block one are $O(nm)$, and the prescribed error is $O(\tau^2)$.
From (4), (7) and boundedness of $n$, absorbing terms with
coefficients tending to zero, one obtains
$$
 \begin{aligned}
 Y&=O(\rho^2(X+\tau)),&
 S&=O(\rho),\\
 D&=O(\rho^2(X+\tau)),&
 m&=O(\rho^2 X+\tau\rho),&
 |u_0+u_1|&=O(\rho^2 X+\tau\rho).
 \end{aligned}                                                     \tag{8}
$$
For example the term $\rho(X+\tau)S$ contributes at most a
constant times $\rho^2(X+\tau)+\rho(X+\tau)Y$, and the terms
$\tau^2 S$ and $\rho\tau^2$ are bounded by a constant times
$\rho^2\tau+\tau^2Y$. This uses $\tau=O(\rho)$ only.
In particular $D=o(\rho)$, so slot 3 gives
$$
                       L(u_1-u_0)\longrightarrow z .              \tag{9}
$$
The other terms there are $O(D/\rho+S+D+\tau\mathcal Y)$.
Thus $u_0\sim-z/(2L)$ and $u_1\sim z/(2L)$.

It is important to improve the bound on $X$ even when
$\tau/\rho$ tends to zero. Slot 9, the linear term in block
two, gives by (6)
$$
       |f_0u_1+f_1u_0|\lesssim
          Y+m+\tau^2+\tau D+(\tau^2/\rho)\mathcal Y .
$$
Here a product of $B_{i0}$ with a cubic entry of block one
is accompanied by the extra $\epsilon\nu$ in (6).
Together with (8) and (9) this yields
$$
                  |f_1-f_0|=O(\rho X+\tau).                     \tag{10}
$$
To use the even projection, first apply (6) to slot 18 to see
$$
          |\bar l|\lesssim X+n+D+Y+m+\tau/\rho .
$$
In slot 10 the terms with coefficient $L$ combine to
$L(f_1-f_0+A(x_1-x_0)+O(\tau))$. The remaining terms have
bound $O(|\bar l|+X+n+D+Y+m+\tau/\rho)$, using $n^2=O(n)$.
Inserting (8), (10) and $n=O(X+\tau/\rho+\rho D)$ gives
$|x_1-x_0|=O(\rho X+\tau)$. The second inequality of (4)
therefore forces $X=O(\tau)$.

In summary, the bounds needed at the bottom are
$$
 X=O(\tau),\qquad Y+D=O(\tau\rho^2),\qquad
 n=O(\tau/\rho),\qquad m=O(\tau\rho),\qquad
 |u_0+u_1|=O(\tau\rho).                                           \tag{11}
$$

## 4. The forced label

Return to slots 21 and 22 using (11). Retaining just their
two leading contributions gives
$$
 m_0+m_1=2\epsilon u_0+o(\tau\rho),\qquad
 n_0+n_1=2\epsilon L+o(\tau/\rho).
$$
In the first equation the block-five pure entries multiply
$u_i$ with signs $+,-$, and in the second they multiply the
opposite large entries $L,-L$. Terms of sizes $O(Y)$ and
$O(X)$ are smaller by a factor of order $\rho$ in their
respective equations. The right sides of (5) are now
$o(\tau\rho)$ and $o(\tau/\rho)$ respectively.
Put $q(\theta)=1/(1/2-\theta)$. The two differences obey
$$
 \begin{aligned}
 m_1-m_0&=q(\theta_W)\epsilon u_0+o(\tau\rho),\\
 n_1-n_0&=q(\theta_U)\epsilon L+o(\tau/\rho).
 \end{aligned}
$$
Since the positions approach the two distinct roots,
$q(\theta_W)+q(\theta_U)\to2$.

The cubic in the first block is slot 7. Formula (6) leaves
exactly
$$
 [7]Y_*=\kappa\big(L(m_1-m_0)+u_0(n_1-n_0)\big)+o(\tau).
$$
For instance the terms from $d_i$ are $O(D(1+n))$, those
from $D_{i1}$ are $O(\tau\mathcal Y/\rho)$, and replacing
$u_1$ by $-u_0$ costs $O(n\tau\rho)$. The old readout
contributes $O(\tau^2\mathcal Y+\tau^6)$. Each is $o(\tau)$.
Now $\kappa\to1$ and $2Lu_0\to-z$ by (9), proving (1).

[The symbolic check](even_double44.py) verifies the orders of the
reduced factor blocks, the upper triangular and parity equations
including the two cubic entries, and the multiplier sum at
the poles. Run `python -B even_double44.py` with SymPy and
assertions enabled. See the [replay](even-double44-replay.txt).
The [lower-block check](even_blocks44.py) expands (6) with
independent bounded coefficients in every remainder, substituting
$\tau=\rho T$ with bounded $T$. Monomial divisibility verifies
the nine slot bounds and the two leading sums. Run
`python -B even_blocks44.py` and see its
[replay](even-blocks44-replay.txt).
The argument uses $A<0$ to obtain the two independent limiting
squares. At $Q=X^4$ one can use the separate table $U^4=Z$
in BOUNDED-INTERPOLANTS-44 and SPLIT-CONTACT-44.
