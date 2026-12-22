# Quantitative tests for adaptive pools and a uniform comparison exponent

Take the notation, normalized head condition (1), and all-angle inputs of [FINITE-GAP-CYCLES](FINITE-GAP-CYCLES.md). Here one needs the **entire** two-coordinate angular sets including both axes, for the four pairs $(5,9),(7,15),(9,21),(11,27)$. On the degree-$a$ space let
$$
     \widehat B_a=\overline{\{c\,p:c\ne0,\ p\in B_a\}}
$$
with closure in all coefficients. Its monic part is $B_a$, by continuity of monic normalization near any point of leading coefficient one. This cone is invariant under translations and nonzero dilations. Use ordinary Euclidean coefficient norms.

**Theorem.** Suppose $H_{32}$ is nonempty. Take $n=44$ or $56$ and $0<\epsilon<1$. Let $\mathcal A,\mathcal D$ be finite pools of normalized maps (1), going from 32 to $n$ and from $n$ to 32 respectively. Assume the following bounds for the homogeneous linear extensions.
$$
 \begin{aligned}
 &\max_{F\in\mathcal A\cup\mathcal D}\|F\|\le\epsilon^{-10^{-8}},\\
 &\text{for every unit }x\in\widehat B_{32}\text{ some }A\in\mathcal A
       \text{ satisfies }\operatorname{dist}(Ax,\widehat B_n)
                    \le\epsilon\max(1,\|Ax\|),\\
 &\text{for every unit }y\in\widehat B_n\text{ some }D\in\mathcal D
       \text{ satisfies }\operatorname{dist}(Dy,\widehat B_{32})
                    \le\epsilon\max(1,\|Dy\|).
 \end{aligned}                                                       \tag{1}
$$
Then for all sufficiently small $\epsilon$,
$$
           |\mathcal A|\,|\mathcal D|\ \ge\ c\log(1/\epsilon)        \tag{2}
$$
for $c>0$ independent of both pools and of $\epsilon$. Both the coefficients and the numbers of maps may be selected anew at each tolerance. The successful choice at either step can depend arbitrarily on the point, without a continuity or measurability requirement. One may require (1) only on dense subsets of the respective spherical sets, by finiteness and continuity.

The small exponent in the norm assumption is a fixed convenient one. This is a lower bound even for approximate transport of the whole gaps, under a specified growth bound. A comparison using an unrestricted correspondence or a different class of operations is not addressed here.

## 1. Three testing parameters

Put
$$
        L=\tfrac1{10}\log(1/\epsilon),\qquad
        s=\exp(-10^{-6}L),\qquad
        C=\delta_{1/s}^{32}D\delta_s^n A .
$$
Thus $\|A\|,\|D\|\le e^{10^{-7}L}$ and $\|C\|\le e^{0.000033 L}$. Every $C$ has normalized head (1) of [FINITE-GAP-CYCLES](FINITE-GAP-CYCLES.md). Fix once and for all a centered monic $y\in H_{32}$ with binomial entries $y_2=\alpha\ne0$, $y_3=\beta\ne0$. Test
$$
     p=T_b\big(\delta_{e^{-T}}^{32}y+e^V X^4\big),\qquad
     -1\le b\le1,\quad L/2\le T\le L,\quad
                  0.001L\le V\le0.002L .                           \tag{3}
$$
All these inputs belong to $B_{32}$ by the free tilted quartic. Their norms are $O_y(e^{0.002L})$.

For each test there is a pair $A,D$ for which the following holds. After removing the center by $T_{-b}$, the monic images $Ap$ and $Cp$ are within $e^{-7L}$ in all coefficients of some centered members of $B_n$ and $B_{32}$, respectively. Indeed by homogeneity the first approximation in (1) supplies $z\in\widehat B_n$ with
$$
                   \|z-Ap\|\le \epsilon\,e^{10^{-7}L}\|p\| .
$$
Apply the second assertion of (1) to the normalization of $\delta_s^n z$, nonzero since the leading entry of $z$ is near one. Undo the dilation after that step. The distance to $Cp$ of the resulting member of $\widehat B_{32}$ is at most
$$
      s^{-32} e^{10^{-7}L}
           \big(\epsilon\|z\|+\|z-Ap\|\big).
$$
These errors are both at most $e^{-9L}$ for large $L$. The intended images have center $b$ by (1) of [FINITE-GAP-CYCLES](FINITE-GAP-CYCLES.md), and norm at most $e^{0.003L}$ for large $L$. Making each approximant monic and centering it changes the error by a factor at most a fixed constant times $1+e^{0.003L}$, since the leading error and the error in the center are $O(e^{-9L})$ and the translation operators and their derivatives are bounded for $|b|\le2$. This proves the assertion uniformly over all allowed operators.

The box (3) has volume $0.001 L^2$. We prove that any one fixed pair can satisfy both centered approximation tests on a set of volume $O_y(L)$. All estimates are in the variables $(b,T,V)$, without a Jacobian factor for their exponentials. We give explicit measurable supersets of the potentially successful inputs, so no choice map is integrated.

Two elementary uniform estimates will be used. A polynomial $p$ of degree bounded by $m\ge1$ on $[-1,1]$ with some coefficient of modulus at least $c>0$ satisfies
$$
          |\{b:|p(b)|\le \eta c\}|\le C_m\eta^{1/m}.
$$
Indeed from a set of length $l$ one can choose $m+1$ points separated by $l/(3m)$ by successively deleting intervals of twice that radius. Lagrange interpolation would bound each coefficient by a constant times $\eta c\,l^{-m}$. Second, for any fixed finite set of slopes, the set where two lines of different slopes are within a fixed additive constant of one another has uniformly bounded length for each such pair of lines, independently of their intercepts.

## 2. A large active image of the quartic restricts the parameter $V$

Use the vector polynomial
$$
       Q_A(b)=\operatorname{pr}_{\rm act}\,T_{-b}A T_b X^4,
$$
where $\operatorname{pr}_{\rm act}$ retains ordinary degrees $3,5,\ldots,n-2$. Its degree in $b$ is bounded in terms of $n$ only.

Suppose first that some coefficient of this polynomial vector is at least $e^{-0.0001L}$ in modulus. Outside a set of $b$ of exponentially small length, some coordinate has modulus at least $e^{-0.0003L}$ by the preceding estimate. Write $q_j$ for its coordinates indexed by drops $j$. Set
$$
             W=\max_{q_j\ne0}\frac{V+\log|q_j|}{j}.
$$
In the stated box $W\ge0.0007L/(n-3)$. After the further dilation $\delta_{e^{-W}}^n$, the active part of the centered output is the vector with entries $e^{V-jW}q_j$ up to uniformly vanishing errors. Indeed the contribution of $T_{-b} A T_b\delta_{e^{-T}}^{32} y$ is $O_y(e^{10^{-7}L-2W})$ on those rows. The approximant of §1 incurs a still smaller error.

The largest of the absolute values in this vector equals one. If all other lines in the maximum defining $W$ are below it by at least a sufficiently large fixed amount, the centered approximant belongs to an ordinary axis neighborhood in [ALL-LINES](ALL-LINES.md). That is impossible in the closed gap. This step uses the regular axis neighborhoods with all four omitted rows arbitrary, without subtracting any quartic in $B_{56}$. Thus two lines of distinct slopes $1/j$ must be within a fixed amount. For each admissible $b$ this costs only a bounded total length in $V$. The exceptional $b$ contribute volume $O(L^2 e^{-c_1L})$ for some $c_1>0$, giving the claimed $O_y(L)$ bound in this case.

## 3. Otherwise the cubic diagonal is far from one

Suppose every coefficient of $Q_A$ has modulus below $e^{-0.0001L}$. Then all ordinary entries of $AX^3$ of degree at least five are $O(e^{-0.0001L})$. In fact,
$$
       Q_A'(0)=\operatorname{pr}_{\rm act}
                   \big(4AX^3-\partial_X A X^4\big).
$$
The relevant entries of the second term are controlled by $Q_A(0)$ and the top-degree vanishings of the normalized head. In particular the potentially large quartic in $AX^4$ causes no problem in rows five and higher.

The coefficient of $X^3$ in $CX^3$ due to rows through four of $AX^3$ is bounded by $O(e^{2\cdot10^{-7}L}s^{n-4-29})$. The contribution of all other rows is $O(e^{-0.0001L+10^{-7}L}s^{-29})$. Both tend uniformly to zero. This proves $|C_{29,29}-1|\ge1/2$ in binomial coordinates for sufficiently large $L$.

Set $C^{[b]}=T_{-b}CT_b$ and, for $j=5,7,\ldots,29$, put
$$
       P_j(b)=C^{[b]}_{j0},\qquad R_j(b)=\alpha C^{[b]}_{j2},
           \qquad S_j(b)=(C^{[b]}X^4)_j .
$$
The $X^4$ inside the last expression is the ordinary monomial. At least one coefficient of one $P_j$ or $R_j$ is bounded below in modulus by a uniform $c_2>0$. Indeed the argument from [FINITE-GAP-CYCLES §3](FINITE-GAP-CYCLES.md) shows that on the linear span of normalized maps the functional $C_{29,29}-C_{00}$ vanishes whenever all $P_j,R_j$ vanish. The rows one and three used in that proof vanish in columns zero and two also on the span after conjugation, by (1) of that note. Thus this functional is a linear combination of the coefficients of the indicated polynomials by finite-dimensional linear algebra. Its modulus is at least $1/2$ here.

Outside an exponentially small set of $b$ one of $|P_j|,|R_j|$ is at least $e^{-0.0001L}$. If it is $|P_j|$, for this $b$ omit also the $V$ for which
$$
                   |P_j+e^V S_j|<|P_j|/2 .
$$
The omitted interval has length at most $\log3$, since $e^V |S_j|$ would be strictly between $|P_j|/2$ and $3|P_j|/2$. If $S_j=0$ there is nothing to omit. Consequently, except for sets of total volume $O_y(L)$, one has
$$
          \max_j\big\{|P_j+e^V S_j|,\ |R_j|\big\}\ge e^{-0.0002L}.   \tag{4}
$$

## 4. Distinct angular slopes restrict the parameter $T$

Fix $b,V$ satisfying (4), and omit zero coefficients when taking logarithms. Define the angular scale by
$$
 W=\max_{j=5,7,\ldots,29}
 \left\{\frac{3T+\log|(P_j+e^V S_j)/\beta|}{j-3},\
         \frac{T+\log|R_j/\beta|}{j-3}\right\}.
$$
It satisfies $W\ge0.019L$ for all sufficiently large $L$ since $(0.5-0.0002)/26>0.019$.

The ideal centered third entry is exactly $\beta e^{-3T}$. For every other odd row the ideal entry is
$$
       P_j+e^V S_j+e^{-2T}R_j+O_y(e^{0.00004 L-3T}).
$$
In particular the term from the tilted quartic has been retained in **every** odd row, including rows earlier than a maximizing row. All even active entries are at most $O_y(e^{0.003L})$. For the actual centered gap approximant the perturbation of each entry is at most $O(e^{-7L})$ by §1. The relative change of the third entry is thus $O_y(e^{-4L})$ and it remains nonzero.

Apply $\delta_{e^{-W}}^{32}$ to this approximant. The active even entries tend to zero since $2W\ge0.038L$. The third entry also tends to zero. The odd ratios to the third entry now have the form
$$
     e^{-(j-3)W}
       \left(e^{3T}\frac{P_j+e^V S_j}{\beta}
                      +e^T\frac{R_j}{\beta}\right)+o(1),            \tag{5}
$$
uniformly. Indeed the two main contributions after scaling are each bounded by one by definition of $W$. The remaining terms are
$O_y(e^{0.00004 L-2W}+e^{-4L})$.

Each line attaining the maximum in $W$ gives a term of absolute value one. Terms from lines below the maximum by $K$ or more are at most $e^{-2K}$. All lines of a single slope correspond to a single axis or to one tied pair of [FINITE-GAP-CYCLES (3)](FINITE-GAP-CYCLES.md). No two such lines contribute to the same coordinate. The set of profiles supported on one such slope and having maximum absolute entry one is compact. By the all-angle inputs it has a uniform excluded neighborhood in the even entries, the nonzero third entry and the odd ratios, in the sense of (2) of that note. Otherwise one could extract a sequence tending to a profile in this compact set. The all-angle statement in ordinary coefficients is equivalent to the one in binomial coefficients by fixed nonzero row rescalings.

Hence if every line of a **different** slope is below the maximum by a sufficiently large fixed $K$, (5) is excluded, including when the largest contributions have opposite signs. Here one uses that the tied contributions are on distinct rows. Thus two lines of distinct slopes must be within $K$. Their slopes belong to the fixed list $3/(j-3),1/(j-3)$, so this costs a bounded total length in $T$. Together with the exceptions in §3 this gives $O_y(L)$ volume per pair in the second case as well. Comparing with (3) proves (2).

## 5. A power inequality with explicit exponents

Use the additive defects of
[FINITE-GAP-CYCLES §5](FINITE-GAP-CYCLES.md) with prescribed
multiplicative factor $L_0$. Let $\eta=d_*$,
$J=|\mathcal A|\,|\mathcal D|$, and
$M=\max(1,L_0,\max_F\|F\|)$ for the two finite nonempty pools.
For the actual full real errors, **without any transportation
assumption**, there is a constant $C$ depending only on the fixed
degrees and program charts such that
$$
 \boxed{\displaystyle
 \max(\mathcal E_{32},\mathcal E_n)
     \le \exp(C(1+J))\,M^{12}\,\eta^{1/40000000}.}                \tag{6}
$$
The very small exponent is chosen to make the bounds uniform.
In particular this is a limitation on schemes with a growing
number of comparisons. A vanishing additive defect in (6) would
be stronger than either of the proposed single directions.
No bound making that defect vanish is assumed.

Write $e=\mathcal E_{32}$. Always
$\mathcal E_n\le\eta+M^2e$, by one application in the reverse
direction. This proves the result when $e=0$. Assume $e>0$.
We will prove that, for sufficiently large $L$ with
$$
     M\le\exp(10^{-7}L),\qquad e\ge\exp(-10^{-6}L),\qquad
                      \eta\le\exp(-40L),                           \tag{7}
$$
one necessarily has $J\ge c_0 L$ with a uniform $c_0>0$.
We still use the test box (3), now with a quantitatively
normalized starting vector.

**Choice of input.** At a unit maximizer orient the leading entry
$c$ to be positive. By [WORST-ERROR §3](WORST-ERROR.md) we have
$c>e$. Add $\pm e/16$ first at degree 30, then at degree 29,
fixing each sign to keep the corresponding centered coefficient
large in absolute value. The center $u=p_{31}/(32c)$ remains
unchanged. Call the perturbed vector $p'$. It has distance at
least $3e/4$ to the full cone by Lipschitz continuity. Set
$$
                       y=\delta_e T_{-u} p'/c .
$$
The vector $y$ is uniformly bounded. Indeed $|eu|\le1/32$,
and on each lower row $\delta_e$ before translation by $-eu$
provides a factor at most $e$ to offset $1/c$. In binomial
coordinates
$$
          |\alpha|\ge c_1 e^3,\qquad |\beta|\ge c_1 e^4
$$
for a fixed $c_1>0$. The inverse operation has norm at most
$C_1e^{-32}$, by writing it as $Y\mapsto c e^{-32}Y(eX+eu)$.
Hence $y$ is at distance at least $c_2 e^{33}$ from the
union of the three dominant closures. Here positive powers
of $e$ refer to the error, while $\exp$ denotes the exponential.

**Restoring the full gap after the quartic shift.**
Every $p$ of (3) has distance at least
$c_3 e^{33}\exp(-32T-V)$ to that same union. Indeed the
three operations have an inverse norm bounded by
$C_2\exp(32T+V)$ using the shear
$I+\exp(V)(4!/32!)\partial_X^{28}$ at the centered point.
It preserves the three dominant closures in both directions
by [GAP-RIGIDITY](GAP-RIGIDITY.md). We still have to treat all
other histories.

Their union at 32 is contained in the zero set of a fixed nonzero
polynomial by semialgebraicity and nondominance. Every ball of
radius $\rho$ has a subball of radius $c_4\rho$ avoiding that
zero set with $c_4$ depending only on the degree and dimension.
Indeed translate and scale to the unit ball and normalize the
maximum absolute polynomial value on its half ball to one.
The gradient on the unit ball has a uniform bound by equivalence
of norms in this finite-dimensional polynomial space. Around a
point achieving the maximum a ball of sufficiently small fixed
radius therefore avoids zero. Apply this with
$\rho=\exp(-35L)$ to the ball about $p$. The lower bound on its
distance to the dominant union is greater than $2\rho$ for all
large $L$ by (7). Thus there is $p''$ within $\rho$ of $p$
with **full** distance at least $c_4\rho$. This argument uses
only a polynomial containing the thin images and no information
on the unknown size of the gap.

**One pair must succeed.** By definition of the two adaptive
defects there is an $A$ with
$$
    L_0 e_n(Ap'') \ge c_4\rho-\eta\|p''\|\ge c_4\rho/2 .
$$
If $L_0=0$ this is already a contradiction. Otherwise
$e_n(\delta_s^n Ap'')\ge s^n c_4\rho/(2M)$ by homogeneity
and invariance of the cone. Since $\|\delta_s^n Ap''\|\le
M\|p''\|$, this last lower bound exceeds
$\eta\|\delta_s^n Ap''\|$ for all large $L$. The other
defect therefore gives some $D$ with $D\delta_s^n Ap''$
in the degree-32 open gap. All these outputs have nonzero
leading entry because the homogeneous maps preserve it.
We obtain actual gap points within $\exp(-30L)$ of $Ap$
and $Cp$ by the bounds on the operators, including the
last rescaling $\delta_{1/s}$. The same normalization as
in §1 provides both centered comparison tests there.

**Uniform volume bound.** In the argument of §§2–4 the vector $y$
is now allowed to change with $L$. Its norm is bounded, and
both $|\alpha|,|\beta|$ are at least $\exp(-0.000005L)$ for large
$L$. In §3 the lower bound on a coefficient of $P_j$ or $R_j$
is now a constant times $\min(1,|\alpha|)$. Thus the exceptional
set for the threshold $\exp(-0.0001L)$ still has exponentially
small length. In §4 the lower bound for $W$ is unchanged since
$|\beta|$ is bounded above. The relative error in the third
entry is at most $O(\exp(-3.99999L))$. In (5) the other errors
are bounded by
$$
    O\big(\exp(0.000045 L-2W)+\exp(-3.99999L)\big)=o(1).
$$
These estimates are uniform, proving $J\ge c_0 L$.

Take $L=C_3(1+J)+10^7\log M+10^6\log(1/e)$ with an absolute
$C_3$ large enough to contradict that volume bound. The last
condition of (7) must fail, so
$$
              \eta>\exp(-40 C_3(1+J))\,M^{-400000000}e^{40000000}.
$$
Solving for $e$ and using $\mathcal E_n\le\eta+M^2e$,
$0\le\eta\le1$, proves (6).

## 6. Audit and scope

The proof uses the open ordinary tests and **compact two-coordinate
profiles** of [PAIRED-ODD](PAIRED-ODD.md). A single sign on even
one of the unpaired slopes would be insufficient. The independent
checks included the regime $n=56$ in the ordinary scale of §2,
both contributions to the cubic in §3, the effect of the freely
added quartic on every odd row and the normalization of the input
when $e$ is small. There is no numerical estimate of an unknown
positive worst error here.

There is a simple limitation on the relative tolerance in (1).
If both gaps are nonempty, both homogeneous gap closures contain
the entire free quadratic space by addition and passage to limits.
At tolerance $\epsilon$ take the normalized leading four rows
with $h=0$, set all other outputs zero except the constant
coefficient, and for a list indexed by the source monomials
make that constant $K x_j/\epsilon$ in ordinary source units.
A unit vector has a coordinate of magnitude at least the reciprocal
square root of the source dimension. With $K$ sufficiently large
the first four destination rows have norm at most $\epsilon$
times the norm of the selected output. The free constant itself
is in the comparison cone, proving (1)'s approximation inequalities
with lists of fixed size at operator growth $O(1/\epsilon)$.
This conditional construction concerns the **relative** version
only. Neither such growth nor the specified normalized first rows
are assumed in the original MF-25 problem.
