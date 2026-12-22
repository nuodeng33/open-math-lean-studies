# No scalar separation of the simultaneous seven-entry defects

Use [RESIDUE-SEPARATION](RESIDUE-SEPARATION.md). Fix **any** real
centered monic target $N$ at 56. The divisor $D$ of degree 12 must
belong to the actual four-product space. We require the two distinct
parallel marks and the true real seven-product output $Y$ from the
same six-product space $W$. There is $w_*\in W$ with
$\rho_D w_*=\rho_D N$. Use the ordinary defect coefficients
$$
 E=Z-Y,\quad Z=\pi_D N,\qquad
 \xi=(E_{17},E_{16},E_{15},E_{14},E_{13}),\quad
 q=(E_6,E_5,E_3,E_{10},E_9,E_7,E_{11}).
$$
All other coefficients of $E$ are zero. The actual eight-product
output is $N-DE$. Keep $\xi$ arbitrary and fixed, and allow $D$
and all the marks to change.

**Theorem.** For any nonzero real linear functional $a$ on the seven
entries and any real $\beta$, one can realize $a q=\beta$. One can
also realize $M q=\beta$ for **every** $\beta\in\mathbb R^2$ and a
Zariski open dense set of two-row real matrices $M$ specified in §4.
The claims hold separately at either sign of $R_{11}/h$, where
$R=\rho_D N$, on either sufficiently large signed tail of $s$ and
with any prescribed nonzero $s\ell$.

The result is about the joint feasible responses at a fixed target.
It is stronger than a spanning assertion. In particular their convex
hull is the whole seven-space even after these sign restrictions.
Indeed a proper convex subset of a finite-dimensional space cannot
be dense in it, by perturbing a simplex around any point, and a proper
closed convex set admits a separating linear functional.

There is a sharp limitation *on the regular ends used in §§1–4*.
Three generic linear tests cannot be made simultaneously bounded
there (§5). In particular no conclusion that $q$ itself approaches
zero follows from these projection results. The Euclidean error for
a whole budget will always be written $\mathcal E_m$ here to avoid
confusion with the subscripts on the polynomial $E$.

## 1. Two exceptional directions

Use [DEFECT-CROSSING](DEFECT-CROSSING.md), including the removal of
the old quartic and quadratic readouts. Put
$$
 A=N_{54},\quad B=N_{53},\quad k=(U,V_1),\quad l=(V_1,U),\quad
 K=2U V_1,\quad z=\frac{\alpha}{2}(U,-V_1)
$$
at the limiting shape. Here $A,B$ denote head numbers, not mark
operands. In the following set
$$
 X_0=x_3=\frac{2\alpha^2 UV_1}{h(\delta-\theta^2/3)},\qquad
 \Lambda=3X_0^2-2X_0,\qquad
 T_a z=(z_1,z_2,(B z_1+A z_2)/a).
$$
For fixed data at a large finite divisor scale $p$,
$$
 \begin{aligned}
 (E_6,E_5,E_3)/s^8&\to-\Lambda T_{14} z,\\
 (E_{10},E_9,E_7)/s^7&\to-\Lambda T_7 z,\qquad E_{11}=O(s^5).
 \end{aligned}                                                     \tag{1}
$$
Use (4)–(5) of DEFECT-CROSSING and (4) of
[RESIDUE-SIX](RESIDUE-SIX.md). In particular
$(v,u)=(B,A)/7+2l/7$ and $(v-e,u-d)=(B,A)/14+9l/14$.

The functional normals to these planes are
$$
 N_3=E_3-(B E_6+A E_5)/14,\qquad
 N_7=E_7-(B E_{10}+A E_9)/7.
$$
We need the **next** terms, at variable $X_0$. Put
$e_i^*=[X^{-i}]E_*$ for the Laurent coefficients of
$E_*=Z/D^3$ in the notation of [RESIDUE-THREE](RESIDUE-THREE.md)
and write $i'$ for the two-vector of the second operand shift. Define
$$
                 T=l\cdot(3i'-(e_2^*,e_3^*)).
$$
Here $T$ is a scalar. The formulas at the separated ends are
$$
 \begin{aligned}
 n_3=\lim_{s\to\pm\infty}N_3/s^7
     &=\frac9{14} X_0(3X_0-2)\frac hK T+O(1),\\
 n_7=\lim_{s\to\pm\infty}N_7/s^6
     &=\frac27 X_0\left((3X_0-2)\frac hK-X_0\right)T+O(1).
 \end{aligned}                                                     \tag{2}
$$
Both remainders are independent of $f,t,b_L,i'$ and the four
Laurent entries of $E_*$ at degrees $0,-2,-3,-4$ when the other
shape data are fixed as in §2. This will give uniformity as $p$ grows.
All limits through $s^{-1}=0$ below are analytic, with the same
external parameters allowed to vary in small neighborhoods.

## 2. Computation of the two moving normals

The details are included because freezing the choices of the
implicit solutions too early changes (2).

Use $A^\circ,B^\circ,e_1,e_3$ from RESIDUE-SIX §§2–3. Its five
differentiated equations give, for the moving $z=m-i$ and
prime denoting the derivative in $1/s$,
$$
   D_z=(l\cdot z)'=B^\circ/X_0-e_3+
                           h(e_1-A^\circ/X_0)/K.                  \tag{3}
$$
This follows by first taking $c'-c_*'=(e_1-A^\circ/X_0)/K$.
Use $t_j$ for the coefficients
at $s^7$ for $j=6,5,3$ and $s^6$ for $j=10,9,7$ of the **static**
error computed at
$$
  x/s^3=X_0,\quad y/s^3=0,\quad z_0/s^5=-X_0,\qquad
  r=1,\quad c_*=a=0,\quad i=z=m/2,\quad \tau=\theta/3 .
$$
Let $w_j=[s^4]M_j$ at this static point, with $M_j=[X^{-j}]J\Delta$.
In computing $t_j$ reduce by the degree 12 and 8 directions in
that order. Put
$$
 \begin{aligned}
 C_*&=t_3-(v-e)t_6-(u-d)t_5
          +X_0(w_5+e w_2+d w_3)+2X_0[s^2]\operatorname{res} C,\\
 L_*&=t_7-vt_{10}-ut_9 .
 \end{aligned}
$$
Then
$$
 \begin{aligned}
 n_3&=C_*+\tfrac9{14}
              \big(-\Lambda D_z+X_0 A^\circ+l\cdot(t_6,t_5)\big),\\
 n_7&=L_*+\tfrac27
              \big(-\Lambda D_z+l\cdot(t_{10},t_9)\big).
 \end{aligned}                                                     \tag{4}
$$
Indeed (4) of DEFECT-CROSSING is a formula for the product, so
change its sign in the error. Its $\Gamma$ contribution at the
next order has positive sign since the three $M_j$ are bounded.
The explicit replacement of the leading $y/s^3$ in that formula
uses $hy=\operatorname{res}C$ and contributes the displayed
$2X_0[s^2]\operatorname{res} C$. There is no correction of
$\Lambda$ in either normal since $l\cdot z=0$ at the limit.
In the second line (5) of that note is valid with the moving
shapes and no $\Gamma$ term. This proves (4), including the effects
of all first variations of the implicit solution.

For clarity, [defect_normals.py](defect_normals.py) gives exact
reproducible polynomial reductions of (4). Starting from the raw
truncation in [residue_secondary.py](residue_secondary.py), use
weight $44-j-4a$ for $[s^a]E_j$, $24+j-16$ for $w_j$ and 13 for
$[s^2]\operatorname{res} C$. Only weights through 13 are used.
For (3) the additional terms come from [residue_six.py](residue_six.py).
Specialize the static data above and substitute
$u=U+2d,\ v=V_1+2e,\ H_3=h+eU+dV_1+2de$. On subtracting
the terms shown in (2), all coefficients of nonconstant monomials in
the listed growing entries vanish. As cross-checks the reduction
also gives $L_*=2(2X_0+1)z_1z_2$ and
$n_3(2/3)=32 z_1z_2/3$, agreeing with the independent
[direct calculation](defect_crossing.py). See the [local replay](separated-defects-replay.txt).

## 3. Crossing in every individual linear direction

Use the large-divisor solutions of [RESIDUE-FIVE](RESIDUE-FIVE.md)
§§3–4, with $U,V_1$ fixed nonzero and the ratio
$\rho=h/(UV_1)$ arbitrarily close to $9/14$. This is possible at
each $N$ with any finite nonzero prescribed ratio of $U,V_1$
by making both large. Choose $\alpha$ with sufficiently large
absolute value, independently of the later scale $p$. The parameter
$j$ changes $X_0$ with nonzero derivative at each of the values
$$
                \frac23,\qquad \frac{2h}{3h-2UV_1}.                \tag{5}
$$
Indeed, as in DEFECT-CROSSING §1,
$$
  d_\tau=\delta-\theta^2/3
       =\theta^2/24+D_*,\qquad
  D_*=-\frac45\alpha^2 UV_1/h+O(|\alpha|+1)
$$
with $D_*$ independent of $j$. The required values of
$d_\tau/(\alpha^2 UV_1/h)$ are $3$ and $3-2/\rho$. Both
are strictly above $-4/5$ near $9/14$, the second is nonzero,
and both give $\theta\ne0$. As $\partial_j\theta=-4$, the
derivatives are nonzero. This uses the limiting root $\tau=\theta/3$
of the five simultaneous equations, whose simplicity requires no
specific sign of $\delta$.

The limits in (2) have
$$
    T/p^{11}\longrightarrow 4U .
$$
In fact $R_a$ is of order $p^{40}$,
$R_b=(O(p^{46}),O(p^{47}))$ and
$i'=\tau(R_b/R_a-i)$ by RESIDUE-FIVE. Also
$$
      (e_2^*,e_3^*)=-4(b_2 p^{10},p^{11})+O(p^8),
$$
by expanding $N/D^4$ through its eleventh drop. Thus after
division by $p^{11}$ the limits (2) are analytic in $1/p$
through zero, with the nonzero entries of the monomial solve
in RESIDUE-FIVE §4 for either desired sign of $R_{11}/h$.
In particular all required transversality statements in $j$
are preserved at sufficiently large fixed $p$.

Write $a q=a_L(E_6,E_5,E_3)+a_H(E_{10},E_9,E_7)+a_{11}E_{11}$.

* If $a_L T_{14}\ne0$, choose a direction with $a_L T_{14}z\ne0$.
  After division by $s^8$ there is a simple zero in $j$ at
  $X_0=2/3$ by (1).
* If $a_L\ne0$ and $a_L T_{14}=0$, the contribution of $a_L$
  is a nonzero multiple of $N_3$. Divide first by $s^7$, take
  the analytic limit, then divide by $p^{11}$. The $a_H$
  term in that limit before this last division is bounded independently
  of $p$ by (1). Thus (2) gives a simple zero near the first
  value of (5) for every sufficiently large finite $p$.
* If $a_L=0$ and $a_H T_7\ne0$, use (1) at the first value
  of (5), dividing by $s^7$ after taking $a_H T_7 z\ne0$.
* If $a_L=0$, $a_H\ne0$ and $a_H T_7=0$, the contribution
  of $a_H$ is a nonzero multiple of $N_7$. Divide by $s^6$,
  take the analytic limit and divide by $p^{11}$. Use (2)
  at the second value in (5) exactly as in the second case.
* For $a_L=a_H=0$ apply RESIDUE-SIX, which uses a different
  choice of divisor and allows arbitrary eleventh entry.

In each of the first four cases apply the implicit function theorem
to $a q-\beta$ scaled as stated. All constructions hold with the
five prescriptions and the separated marks intact. The equation
is solved for each sufficiently large finite $|s|$, of either sign.
The thresholds may depend on the chosen right sides.

## 4. Simultaneous pairs

Write $M_L$ for the first three columns of $M$. Require that
$M_L T_{14}$ be invertible and that both entries of
$$
                 w=(M_L T_{14})^{-1} M_L (0,0,1)^t
$$
be nonzero. This is a nonempty Zariski open condition, since
$T_{14}$ and the last column vector together form a basis.
Take $z$ a large nonzero multiple of $w$ by the choice of $U,V_1$
and $\alpha$ used above. Use $X_0=2/3$ and write $j=j_0+\zeta/s$,
where $j_0$ realizes that value and varies analytically with the
chosen shape. By DEFECT-CROSSING (1),
$$
  \lim_{s\to\pm\infty}\frac{(M_L T_{14})^{-1}(M q-\beta)}{s^7}
                   = b z+\frac{32}{3}z_1 z_2 w .
$$
The five fixed quotient prescriptions do not enter this limit.
The terms involving the other four columns vanish by (1).
The scalar $b$ has nonzero derivative in $\zeta$ and can be
chosen to make the right side zero. It is then nonzero.
Varying the direction of $z$ yields a second independent derivative,
since modulo its line the derivative equals $b$ times the direction
change. This proves the two independent equations by the implicit
function theorem.

## 5. The nonzero norm and the restriction to these ends

On any analytic branch used in §§1–4 with $U,V_1,\alpha$ fixed
nonzero in the limit, $\Lambda\ne0$ leaves a nonzero term at
order eight. At the tuned root (5) with $\Lambda=0$ the next
limit contains the transverse $32z_1z_2/3$ of DEFECT-CROSSING.
Thus no matrix whose first three columns have rank three can
keep its image of $q$ bounded here. Even if the external parameters
just converge to an ordinary tuned point without a specified rate,
a bounded image under such a matrix would imply
$(E_6,E_5,E_3)=o(s^7)$ by (1). This contradicts the moving
normal at the end of DEFECT-CROSSING §3. The statement does not
address a simultaneous singular limit of those shape data or
other genuine programs.

A second check of the size of the defect, independent of the
normal computation, is useful. In the RESIDUE-FIVE scaling
take $p\to+\infty$ **after** the limit in $s$, and write
$b_2^*$ for the limiting $b_2$ in its fourth section. Then
$$
 \lim_{p\to+\infty}\lim_{s\to\pm\infty}
 \left(\frac{E_6-sE_{10}}{p^{10}s^7},
       \frac{E_5-sE_9}{p^{11}s^7}\right)
                  =4X_0^2 (b_2^*,1).                             \tag{6}
$$
In particular the prefactor is $16/9$ at the tuned root.
To verify this take $a=2,3$ and form
$$
 E_{8-a}-sE_{12-a}+x M_a .
$$
Here $M_2=0$ and $M_3$ is bounded. Freeze all shape coordinates,
including $x/s^3,y/s^3,z_0/s^5$, and keep the two pivot
subtractions at 12 and 8. The coefficient at $s^8$ is identically
zero, with no higher terms. At $s^7$ one obtains
$$
    (x/s^3)^2(-e_a^*+3 i'_{a})+O(1)
$$
with $i'_2,i'_3$ in the order of the two entries of $i'$. The
[exact test](residue_secondary.py) checks the two cancellations
and that the remaining polynomial is independent of the same
growing entries as in (2). Consequently the change of shapes
along the implicit solution contributes no derivative of a
leading coefficient. The orders in §3 prove (6).

For sufficiently large fixed $p$ the second component of (6)
alone forces $\|q\|\ge c p^{11}|s|^6$ eventually on the tuned
branch. The transverse limit gives the sharper power $|s|^7$
for every fixed ordinary tuned shape. Multiplication by a
converging monic $D$ is uniformly bounded below on these
fixed-degree polynomials by injectivity at the limiting $D$.

Thus a scalar separating argument for **all** these competitors
fails at every $N$, and convexification of their seven coefficient
errors loses a genuine simultaneous constraint even on the regular
ends. The comparison in [SEVEN-COMPETITION](SEVEN-COMPETITION.md)
uses score-maximizing competitors at one trial divisor, a different
family. We cannot infer its tie condition or a global gap from this
theorem. In particular no propagation of $\mathcal E_7=0$ to
$\mathcal E_8=0$ has yet been proved here.
