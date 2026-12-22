# Two determinant conditions from a common real pair at 56

Use the exact same-degree real closure of history 48. The
simultaneous columns of [TWIN-X](TWIN-X.md) allow two arbitrary
degree-eleven corrections. We use them to invert all rows
subject to two determinant conditions and a real sign test.
These conditions are sufficient for the original problem.
The sign and the second determinant describe the particular
order of limits used here. Failure is **not** a certificate
for the complement of even this one history.

## 1. A test on eight scalar entries

Write $[\,]_+$ for the polynomial part at infinity. For a monic
centered real target $N$ of degree 56 use
$$
 \begin{aligned}
 T&=[N^{1/4}]_+,\qquad S=[\sqrt T]_+,\qquad A=T-S^2,\\
 W&=[\sqrt N]_+,\qquad B=W-T^2,\qquad
 C=\left[\frac{N-W^2}{2T}\right]_+ .
 \end{aligned}
$$
Here $S,T,W$ are monic centered of degrees 7,14,28 and
$\deg A\le6,\ \deg B,\deg C\le13$. Define four planar vectors
$$
 \begin{aligned}
    \mathbf a&=(a,b)=(A_6,A_5),&
    \mathbf b&=(p,q)=(B_{13},B_{12}),\\
    \mathbf c&=(c,d)=(C_{13},C_{12}),&
    \mathbf d&=(v,w)=
       ((C\bmod S)_6,\ (C\bmod S)_5-3ca/4).
 \end{aligned}                                                       \tag{1}
$$
These are independent triangular coordinates in the output.
Indeed one can choose $S,A,B,C,N-W^2-2TC$ independently in
the indicated degrees, the last remainder having degree at
most 13. Reconstruction uses $T=S^2+A,\ W=T^2+B$. In $C$
one can use the quotient and remainder by $S$ instead, and
the subtraction in (1) is triangular. In particular the
eight entries use only the target through row 19. The
corresponding leading rows in descending order are
$48,47,41,40,27,26,20,19$.

**Theorem.** Suppose
$$
                         ad-bc=0,\qquad pw-qv=0 .                   \tag{2}
$$
Choose nonzero vectors $U,V\in\mathbb R^2$ and scalars
$\alpha,\chi,\zeta,\psi$ such that
$$
 \mathbf a=\alpha U,\quad \mathbf c=\chi U,\qquad
 \mathbf b=\zeta V,\quad \mathbf d=\psi V .
$$
The following additional sufficient condition, with
$l=\det(U,V)$, is
$$
          (3\alpha\chi U_1^3+4l\psi)^2
                    +16\zeta\chi^2 U_1^3 l\ \ge0 .                 \tag{3}
$$
Here $U_1$ is the first coordinate. Rescaling either direction
changes the left side by a positive factor. If both vectors
in one pair vanish one may simply use the other direction
for both. Then $N$ is in the closure. In particular the
**entire affine space** $N+\Pi_{18}$ is in the closure.

The theorem also gives the following two larger classes with
no sign test.

* If $B_{13}=B_{12}=0$, only $ad=bc$ is needed.
* For any centered monic seven $S$ and $F\in\Pi_4$,
  the entire space
  $$
                        (S^2+F)^4+\Pi_{39}                         \tag{4}
  $$
  belongs to the closure. In fact $\mathbf a=\mathbf b=0$,
  so one can take $\alpha=\zeta=0$ in (3).
  Conversely those two vector equalities give exactly (4).
  This frees all five entries of $F$ beyond the fixed seven.

No sign assumption on the real zeros of $N$ enters the test.

## 2. Solving for the two positions

First work where $a p c\ne0$, $q/p\ne b/a$ and (3)
is strict. Put
$$
    m=2(q/p-b/a),\quad r=m/a,\quad k=p/(2m),\quad
    \theta=-c/m,\qquad \xi=\frac{3\theta a/2-v}{2m}.
                                                                    \tag{5}
$$
Then (3), in directions normalized to first entry one, is
$$
             (3ac+2mv)^2+8mpc^2
                           =16m^4(\xi^2+k\theta^2)>0 .
$$
Use the two distinct real roots $a_i$ of
$$
                       x^2-2(\xi/\theta)x-k=0 .                     \tag{6}
$$
We will use a monic seven $M=S+rA+U_0$, $U_0\in\Pi_4$,
and a second monic seven $Z=S-1/(2r)$. The two high
coefficient matches are
$$
       Z^2=T-M/r+D_4,\quad D_4=U_0/r+1/(4r^2),\qquad
       f=B-k(M^2-T)\in\Pi_{11}.                                    \tag{7}
$$
Indeed $(M^2-T)_{13}=2m$ and $(M^2-T)_{12}=2rb+m^2$.
Their ratio gives $q/p$, independently of $U_0$.

Choose $U_0$ and $z\in\mathbb R$ to obtain
$$
        \theta(T-ZM)-\xi[ZM^2/T]_+-z Z-C\in\Pi_4 .                   \tag{8}
$$
To see the full content of this equation set
$M_0=S+rA$. The entries of $[ZM^2/T]_+$ in degrees 7,6,5
are $1,2m,S_5+2rb+m^2$ respectively. These follow from
$Z+Z(M^2-T)/T$, using that $T,S,Z$ are centered. Also
$$
     T-ZM=3A/2-rSA+S/(2r)-S U_0+U_0/(2r).
$$
Thus the thirteenth and twelfth entries of (8) vanish by
(5) and the first determinant in (2). Reduce the left side
of (8) modulo $S$. In rows six and five the two equations are
$$
        (C\bmod S)_6=3\theta a/2-2m\xi,\qquad
        (C\bmod S)_5=3\theta b/2-(2rb+m^2)\xi.
$$
The first is (5), and subtracting $q/p$ times it from the
second gives $3ca/4$ for the corresponding difference.
This proves the remainder matches using the second
determinant in (2). Conversely these two determinants and
the real-root test are forced by the matches in (5)–(8)
on this ordinary construction.

Finally, starting with $U_0=z=0$, take the polynomial
quotient of the left side of (8) by $S$. It has degree
at most four. Set $z$ to its constant coefficient and
$U_0$ to its remaining terms divided by $\theta$.
This cancels the quotient without disturbing those
two remainder rows. In particular changing $M_0$ by
$U_0$ changes $[ZM^2/T]_+$ only in degrees at most four.
This proves (8).

## 3. All lower entries by a real simultaneous limit

Set $J_0=\theta T M+\xi M^2+zT$. Then
$$
          E=N-(W+\theta)^2+2ZJ_0
$$
has degree at most 18. Indeed after division by $2T$ its
quotient in rows five and above is the negative of (8).
Choose
$$
                g=[-E/(2Z)]_+\in\Pi_{11},\qquad h=E+2Zg\in\Pi_6 .
$$
For every fixed $L>0$ use
$$
 \begin{aligned}
       T_L&=T+h/L^2,\\
       P_L&=T_L^2+k(M^2-T_L)+f+\theta,\\
       J_L&=L Z+L^{-1}(\theta T_L M+\xi M^2+zT_L+g).
 \end{aligned}
$$
Take both columns of TWIN-X (1) with the **same** $T_L,M$,
the two positions (6), and the two allowed corrections
$$
             \mu_i=-f-\theta-\frac{2a_i}{\theta}(L^2 Z+g).
$$
Each is in $\Pi_{11}$. By (6) the columns are precisely
$$
    (T_L+a_iM)^2-\mu_i
                 =P_L+kT_L+\frac{2a_i}{\theta}(L J_L-zT_L).
$$
Since the positions are distinct, both $P_L+J_L$ and $P_L-J_L$
are available monic combinations with old terms, with coefficient
sum one on the two columns. In particular the large direction
$Z$ need not be an old readout. By (7) one additional product and an
old readout place the expression below in the closure.
$$
             P_L^2-J_L^2+L^2(T_L-M/r+D_4).
$$
The terms of order $L^2$ cancel exactly. The limit as $L\to\infty$
is
$$
               (W+\theta)^2-2Z(J_0+g)+h=N .
$$
This takes first the TWIN-X limits at each fixed $L$, and
then the outer limit in a closed set. All the polynomials
approximating the output have real coefficients and exact
degree 56.

## 4. Degeneracies and the scope of the signs

It remains to check the cases excluded just before (5).
Use the direction and multiplier coordinates of (3).
When its left side is positive, one can perturb these
parameters slightly to have
$\alpha\chi\zeta U_1 V_1 l\ne0$, retaining the strict
inequality. We spell out why every allowed equality is
also approached by such parameters.

* If $\chi U_1 l\ne0$, change $\zeta$ slightly in the
  direction of strict increase. The expression is affine
  in this scalar with nonzero slope.
* If $l=0$ or $U_1=0$, arrange $\zeta U_1 l>0$ by arbitrarily
  small perturbations. For nonzero $U_1$ perturb $V$ on
  either side of the common direction when needed. For
  $U_1=0$ and $l\ne0$ choose the sign of a small first
  entry of $U$. If both vanish, first move $U,V$ together
  to proportional vectors with nonzero first entries.
  Perturb $\chi$ away from zero as needed.
* If only the remaining case $\chi=0,\ U_1 l\ne0$ occurs,
  take $\psi\ne0$ arbitrarily close to its original value
  first. The expression at $\chi=0$ is then positive.

Reconstructing in the triangular coordinates proves convergence
of the targets. In particular no nonzero condition on either
pair of vectors has been imposed in the theorem. Setting
$\zeta=0$ gives the first consequence and proves (4) as
well, since $W^2-T^4$ then has degree at most 39.

For a check on the limitation of this order of limits, take
$U=(1,2),V=(1,1)$ and $(\alpha,\chi,\zeta,\psi)=(1,4,1,3)$.
Both determinants vanish, but (3) gives $-256$. Thus the
ordinary construction cannot just ignore its real-root
discriminant. This does not exclude another order of limits.

Run [two_minors_56.py](two_minors_56.py) with SymPy and
assertions enabled. It extracts all the triangular coordinates
afresh, forms both positions and both columns, and checks the
output difference symbolically as a polynomial divisible by
$L^{-2}$ in the variable $1/L$. It includes both signs of $k$
with real roots as well as the negative discriminant above.
See [the run log](two-minors-56-replay.txt).
