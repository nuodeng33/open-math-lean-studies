# Pairwise independence of the two upper octic coefficients

Use the centered monic charts (1), (3) and (4) of
[CUBIC-LINE](CUBIC-LINE.md) in characteristic zero, treating each chart separately.
For $k=2,3,4$ put $m=k+4$, $r=12k+8$ and write
$Y=X^r+\sum_{j=0}^{r-2}y_j X^j$ with algebraically independent
coefficients over $\mathbb C$, and put
$$
  K_0=\mathbb C(y_{24},\ldots,y_{r-2},y_4,y_2,y_1,y_0).
$$
For a generic inverse point, write $h=(u,v)=(H_6,H_5)$, using
$H$ for the centered octic. All inverse points are viewed in
a common algebraic closure of $\mathbb C(y_0,\ldots,y_{r-2})$.

**Theorem.** Within any one of these charts, for two inverse points with $h\ne \widetilde h$,
the four entries $(u,v,\widetilde u,\widetilde v)$ are
algebraically independent over $K_0$.

In particular every fixed nonconstant rational function of the
two entries, with coefficients in $K_0$, separates the distinct
pairs at the geometric generic target. This includes $u,v$ and
$v^2/u^3$ as separate choices. For each such function the conclusion
persists off a proper algebraic subset of targets, possibly depending
on the function. There is no assertion of a single exceptional
polynomial working simultaneously for all choices. When combined
with [generic uniqueness given the two entries](INVERSE-JET.md)
at seven and in chart (4) at eight, this makes any such
function a primitive coordinate of that finite quotient. Testing
the real signs of the reconstructed products is still necessary.

## 1. Data attached to a local inverse

Let $d=L_2,e=L_1,w=H_3$. Comparing drops two, three and five
with $H^{k+1} L^k$ gives
$$
 y_{r-2}=(k+1)u+kd,\qquad y_{r-3}=(k+1)v+ke,
$$
$$
 w=uv+\frac{y_{r-5}-y_{r-2}y_{r-3}+kde}{k+1}.                 \tag{1}
$$
The transformation from $(d,e,u,v,w)$ to
$(y_{r-2},y_{r-3},y_{r-5},u,v)$ is invertible.

Use inverse differentiation with respect to the three output
coordinates $y_3,y_5,y_6$ only. Let $M$ be the $2\times3$ matrix
of first derivatives of $h$ and let $N$ be the pair of symmetric
$3\times3$ matrices of second derivatives. At **each** generic
inverse point consider the following $r-1$ entries:
$$
        \{y_i:i\in\{0,1,2,4\}\cup[24,r-2]\},\quad h,\quad M,\quad N.
                                                                    \tag{2}
$$
Here each symmetric matrix contributes six entries. For $m=7,8$
these entries are algebraically independent. For $m=6$ their
transcendence degree is two less than their number. In all cases
$M$ has rank two. Section 3 gives the differential lower bounds. These functions are rational on the
parameter space over the open set of invertible differential.
Independence at its generic point passes to every geometric generic
inverse point, since each is an embedding of the same function field.
This step uses irreducibility of the source and generic finiteness.

At six products the two lost degrees of freedom have a simple
explanation. In (1) of CUBIC-LINE increase the correction in the
degree-24 factor by $sL$. Subtract $sT$ by the readout. The total
change divided by $s$ is $(R+r_0-H)L$ of degree at most eight
with zero seventh slot. Subtract its eighth coefficient times $H$
and remove the free entries $0,1,2,4$. What remains is supported
at $3,5,6$ with generically nonzero coefficient vector $b$.
Indeed the sixth coefficient has slope one in the quadratic
coefficient of $R-H$. Along this output line $h$ is unchanged.
Consequently
$$
                     M b=0,\qquad N[b,b]=0.
$$
The first identity determines the line of $b$ over the field of
$M$, and the second gives two independent linear constraints on $N$
over that field. The rank lower bound in §3 therefore forces the
entries of $h,M$ to be independent over $K_0$ and the transcendence
degree of $N$ over $K_0(h,M)$ to be ten. In particular no further
equations are needed for the dimension count below.

## 2. A free readout gives two independent differential constraints

Write $\iota(a_1,a_2,a_3)=a_1X^3+a_2X^5+a_3X^6$ and set
$$
    \rho(h)=(w,v,u),\qquad V(h)=X^8+\iota(\rho(h)).
$$
This direction is available for a free output translation. Indeed
subtract the slots at $4,2,1$ from $H$ using $Q,S,X$. All entries
of $K_0$ remain fixed. Varying a final readout gives the identity
$Dh[V(h)]=0$ on each inverse branch. Differentiating it in a low
direction $\iota(a)$ gives
$$
 D^2h[V(h),\iota(a)]=-M \rho_h M a,
$$
where $\rho_h$ is the derivative of $\rho$ with the coefficients in (1)
fixed. The second derivative along $V(h)$ twice is zero because
the readout translation fixes the entire prefix.

Suppose the two distinct pairs are dependent over $K_0$. Since
each pair is independent over this field, there is a polynomial
relation $P(h,\widetilde h)=0$ over $K_0$ with
$P_h\ne0$ at the point. To justify the derivative, take a maximal
subset of the two entries of $h$ independent over
$K_0(\widetilde h)$, take the separable minimal polynomial of
one remaining entry and clear denominators.

Along the line through $Y$ with direction $V(\widetilde h)$ the
second inverse keeps $\widetilde h$ fixed, and the coefficients of
$P$ remain fixed too. This argument can be carried out with formal
power series: invert the two Jacobians at the common generic target,
vary the target by that line, and use the unique lifts with the
specified constant terms. All identities in the common field persist
under this formal variation. Equivalently, differentiate the identities
in the common finite separable extension of the rational function field.
Set $a=\rho(\widetilde h)-\rho(h)\ne0$. The first two derivatives on
the first branch are
$$
           M a,\qquad N[a,a]-2 M \rho_h M a.
$$
Therefore
$$
 P_h M a=0,\qquad
 P_h N[a,a]-2 P_h M \rho_h M a+P_{hh}[M a,M a]=0.                 \tag{3}
$$
The first is a nonzero linear constraint on the six entries of
$M$ over $K_0(h,\widetilde h)$. For fixed $M$ the second has a
nonzero linear part on the twelve entries of $N$, because the
coefficient of a suitable diagonal entry is a nonzero component of
$P_h$ times a nonzero square. Thus the transcendence degree of
$(h,\widetilde h,M,N)$ over $K_0$ is at most $3+5+11=19$.
For seven and eight products (2) gives 20 already for $(h,M,N)$.

At six products we need an upper bound of 17 in place of 19.
If $a$ spans the line of $b$, the two equations $M a=0$ are
independent on $M$ over $K_0(h,\widetilde h)$. Together with the
two conditions on $N$ from §1 this gives $3+4+10=17$.
Otherwise the second equation of (3) has linear part independent
of those two conditions: a symmetric bilinear form can vanish on
$(b,b)$ and be nonzero on $(a,a)$, for instance the square of
a suitable linear form. This gives $3+5+9=17$. Both bounds
contradict the lower bound 18 from §1. This proves the theorem.

## 3. Exact finite certificate

[seven_head_jets.py](seven_head_jets.py) uses only standard-library
integer arithmetic modulo 1009. Run with assertions enabled.
[Replay](seven-head-jets-replay.txt).

At the integer parameters specified by the script take evaluations at $0,\ldots,r-2$
as the target coordinates for differentiation. This is an invertible
affine change on the centered monic slice, since the differential
has degree at most $r-2$. Let $J$ be its Jacobian, computed by reverse
differentiation of (1)–(4) in CUBIC-LINE.
The determinant in these evaluation coordinates is 1002, 8 and 567,
respectively, modulo 1009. The script also checks rank two for $M$.

For each of the three low coefficient directions and each pairwise
sum, write $b$ for the vector of its evaluations, $z$ for the input,
and set
$$
  v=J^{-1}b,\qquad
  w=-J^{-1}[s^2]\Phi_m(z+sv).
$$
Here $\Phi_m$ uses evaluation coordinates. Then $z+sv+s^2w$
matches the inverse of the output line through order two. The
univariate output polynomial for the first extraction has degree
at most $D=6,9,11$, respectively, so interpolation at $D+1$ nodes is exact. Write
$$
  D\Phi_m(z+sv+s^2w)=J+s J_1+s^2 J_2+O(s^3).
$$
The parameter-degree bound $D-1$ for the differential means $2D-1$
nodes suffice for the entire quadratic-path polynomial. As a separate
check, $J_1 v=2[s^2]\Phi_m(z+sv)$.

The differential of the inverse in the original target directions is
the inverse matrix of this last series, up to order two. The chain
rule for returning to the parameter coordinates multiplies it by $J$
on the right. Hence the first and second coefficients of that product
are respectively
$$
      -J^{-1}J_1,\qquad J^{-1}(J_1J^{-1}J_1-J_2).
$$
Use rows 2 and 3 of the first matrix for each of the three axis
directions, and of the second for all six directions. These are the
gradients of the required first and second directional derivatives,
the latter divided by two. Polarization is invertible since the
characteristic is odd.

Together with coordinate rows $0,1,2,3,5$ these eighteen rows give
the first rank test. Append coefficient
gradients for $y_{r-4}$, then the interval from $y_{r-6}$ down
to $y_{24}$ inclusive, and finally $y_4,y_2,y_1,y_0$. Here are the
results on the integer source points in the script:

| Degree | Rank of first 23 rows | Augmented rank | Augmented determinant |
| ---: | ---: | ---: | ---: |
| 32 | 21 | 29 | — |
| 44 | 23 | 43 | 944 |
| 56 | 23 | 55 | 742 |

In the last two cases the initial minors on columns $0,\ldots,22$
are 220 and 329. All inversions have nonzero denominators at the
prime, so the certified lower bounds hold in characteristic zero.
Applying (1) gives exactly the lower bounds used for (2).
