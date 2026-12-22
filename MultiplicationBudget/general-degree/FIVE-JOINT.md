# Two five-product comparisons and the exceptional quadratic coefficient

Use a fixed centered four-product prefix as in [PENCIL-44](PENCIL-44.md), with $H(0)=0$,
$$
 E=\langle 1,X,X^2,L\rangle,\quad U=E+\langle H\rangle,\quad
 L=X^4+dX^2+eX,\quad T=HL,\quad V=U+\langle T\rangle ,
$$
and put
$$
        u=H_6-2d,\quad v=H_5-2e,\quad
        h=H_3-H_6e-H_5d+2de\ne0,\qquad \eta=h-uv/2.
$$
For monic $P\in V^2$ of degree 24 and $D\in H+E$,
let $\rho_5(P,D)$ be the infimum over arbitrary real five-product
programs of the larger of the distances to the **same** linear
readout space intersected with $\Pi_{24}$ and $\Pi_8$,
respectively. Define
$$
            \Gamma_V=\{(T+a)(T+b)+w:a,b\in U,\ w\in V\}.
$$

**Theorem.** Uniformly on compact sets of this data with $h\ne0$,
at every $\eta\ne0$ one has
$$
   \rho_5(P,D)\le\operatorname{dist}(P,\Gamma_V)
              \le C\max(1,|\eta|^{-1})\rho_5(P,D).                  \tag{1}
$$
The inverse first power of $|\eta|$ is sharp. No nonzero
discriminant or position guard is required. At $\eta=0$ the
first distance can vanish and the second be positive. There
are explicit $F,G$ for which two different positions
$P_\pm=F\pm G$ each have $\rho_5(P_\pm,H)=0$, but even when
neither mark position is prescribed the simultaneous six-product
loss $\rho_{24}(F,G)$ of [PAIR-OBSTRUCTION](PAIR-OBSTRUCTION.md) is strictly positive.
Section 5 also proves shared-space failure without upper degree caps.
[The signed comparison](SIGNED-GLUING.md) shows how a single
binary decision restores a sharp uniform square-root bound.

## 1. Controlling the prefix solely from the pair

A nearby pair of true readouts in the indicated degree caps has
exact degrees 24 and 8. The fifth pivot must be 24, since the
maximum before it is at most 16. If the fifth product had larger
degree no readout of degree 24 would result. Thus the fourth
maximum is at least 12, and the degree eight must be available
after three products. The only initial maxima are $2,4,8$.
The fourth product can add 12 or 16. In the first case 24
requires two twelves. In the second it requires a sixteen and
an eight. No intermediate degree choice was assumed.

Normalize the two readouts by their leading coefficients and
translate both to center the first one. These operations change
them by at most a fixed multiple of their error on the prescribed
compact sets, for sufficiently small error. The second output
is then centered as well. Indeed a normalized second quartic
with cubic coefficient $a$ gives next entries $2a$ at
eight, $3a,4a$ at twelve and sixteen respectively, and
$6a$ at 24 in either ending. Centering removes these next
entries. In the sixteen case the triples of the centered
outputs must satisfy $[\widehat P]=3[\widehat D]$, since
the sixteen is a product of two shifted octics. This is
impossible at the limit. At the prescribed pair it would give
$[H]=2[L]$, whence $H_6=2d,\ H_5=2e,\ H_3=2de$ and $h=0$.
The exclusion is uniform by compactness.

In the remaining case the true prefix is recovered as follows.
The reduced $H_*=H\bmod E$ with leading coefficient retained
is read directly from rows $6,5,3$ of $D$.
The top triple of the reduced monic twelve is $[P]/2$.
Use PAIR-OBSTRUCTION (7a) for its remaining entries $6,5,3$,
inserting $H_6,H_5,H_3$ from this $H_*$ instead of using a
twenty. These equations follow directly by expanding
$$
                      P=T_*^2+jT_*H_*+O(X^{16})
$$
with the last remainder missing degree 15. For this expansion
on an actual program, the two degree-twelve factors differ from
$T_*$ by $U$. Thus these are polynomial recoveries for both
the tested data and any sufficiently close actual pair.
The original $H,L$ with $H_0=0$ are recovered smoothly using
the three-by-three matrix of [POLAR-LIFT](POLAR-LIFT.md) §1, of determinant $-h$.
Consequently the whole prefix change is $O(\epsilon)$ for
pair error at most $\epsilon$, uniformly on the stated sets.

## 2. Returning the product to exactly the fixed prefix

Use $U^+=\langle H,L,X^2,X\rangle$,
$\mathcal B=(H^2,HX^2,HX,LX^2,LX,X^3)$.
In the quotient by $V$ write
$$
                 P=T^2+T P_0+[M]_{\mathcal B},\qquad
                 K(P)=q(P_0)-4M ,
$$
where $P_0\in U^+$ and
$$
 q(a,b,c,d_1)=(a^2,2ac,2ad_1,2bc-ub^2,2bd_1-vb^2,2cd_1-hb^2).
$$
These coordinates, together with six old readouts, depend
smoothly on the prefix and $P$ for $h\ne0$.
The test $K(P)=q(Z)$ is exactly $P\in\Gamma_V$,
by using input shifts $(P_0\pm Z)/2$.

For the nearby actual pair denote the changed coefficients by
hats. Thus $K(\widehat P)=\widehat q(a,b,c,d_1)$ with the
last three entries $C,D_0,E_0$ bounded. When $b\ne0$ one has
$$
 \begin{gathered}
  c=\widehat u b/2+C/(2b),\qquad
  d_1=\widehat v b/2+D_0/(2b),\\
 E_0=-\widehat\eta b^2+
       \tfrac12(\widehat v C+\widehat u D_0)+CD_0/(2b^2).          \tag{2}
 \end{gathered}
$$
Thus $b^2\le C'\max(1,|\eta|^{-1})$ whenever the pair is
sufficiently close that
$|\widehat\eta-\eta|\le|\eta|/2$.
If the error is greater than a sufficiently small multiple of
$\min(1,|\eta|)$, (1) follows instead by boundedness of
$\|P-T^2\|$ on the compact set.

In the small-error case the *only* difference between the two
square formulas at the same numerical vector $Z$ is
$b^2$ times the three coefficient differences of the prefix.
In particular no bound on $c,d_1$ is needed. Use the fixed
prefix with the numerical entries of $\widehat P_0$,
the same six old readouts in the fixed basis, and
$M'=(q(\widehat P_0)-q(Z))/4$.
This is a true product modulo $V$. Its difference from $P$
is $O(\max(1,|\eta|^{-1})\epsilon)$, first comparing the
quotient coordinates, then the bounded full representatives.
No cancellation of possibly unbounded old coefficients is
prohibited in $\Gamma_V$. This proves the second inequality
by taking an infimum. The first uses $D\in V$ directly.

For monic $F,G\in V^2$ of degrees 24 and 20, fix
$t_1\ne t_2$, $P_i=F+t_iG$, and any $D_i\in H+E$.
Choose the two approximate products in $\Gamma_V$
independently after (1). They are available simultaneously by
two products over $V$. Taking their difference divided by
$t_2-t_1$, then subtracting $t_1$ times this result from the
first readout, gives
$$
 \rho_{24}(F,G)\le
 C\max(1,|\eta|^{-1})\!
 \left(1+\frac{2(1+|t_1|)}{|t_2-t_1|}\right)
                    \max_i \rho_5(P_i,D_i).                        \tag{3}
$$
This uses unrestricted six-product programs with the two
readouts capped at 24, as in PAIR-OBSTRUCTION. No separation
bound is implicit when the two specified positions approach
each other.

## 3. A complete description at the exceptional prefix

Assume $\eta=0$, so $uv=2h\ne0$. The condition
$\rho_5(P,D)=0$ holds exactly when $P$ belongs to the
closure of $\Gamma_V$ or its square data have the form
$$
               K(P)=(0,\kappa u,\kappa v,C,D_0,E_0) .              \tag{4}
$$
Here all four real entries $\kappa,C,D_0,E_0$ are allowed.
For every point outside the fixed-prefix closure with (4) put
$$
                   \chi=E_0-(v C+u D_0)/2 .
$$
Then $\chi\ne0$, and every approximating sequence eventually
has $\operatorname{sgn}\widehat\eta=-\operatorname{sgn}\chi$.

Indeed apply §1 and §2 to an approximating sequence. Bounded
$b$ on any subsequence gives fixed-prefix closure by the same
coordinate comparison without division by $\eta$. With
$|b|\to\infty$, (2) implies $ab\to\kappa$ from the second
square entry and $u\ne0$, hence (4). The last equation gives
$\widehat\eta b^2\to-\chi$. Conversely take
$$
 H_s=H-\chi s^2X^3,\qquad
 (a,b,c,d_1)=
  \left(\kappa s,\ s^{-1},\ \frac{u}{2s}+\frac{Cs}2,\
                              \frac{v}{2s}+\frac{D_0s}2\right).
$$
Then the six entries of $q_s$ are
$$
       (\kappa^2s^2,\kappa(u+Cs^2),\kappa(v+D_0s^2),
                                      C,D_0,E_0+CD_0s^2/2).
$$
Transport the other coordinates of $P,D$ without changing
their numerical values in the indicated bases. This gives
actual pairs converging with $O(s^2)$ error.
If $\chi=0$, the construction already uses the original prefix.
For $\kappa\ne0,\chi\ne0$ the point is outside the fixed-prefix
closure. In fact $a\to0$ and the nonzero second and third entries
force both $|c|,|d_1|\to\infty$. Bounded $b$ would contradict
the bounded sixth entry, and unbounded $b$ would force $\chi=0$
at fixed prefix.

Consequently for two prescribed positions passing the individual
closure tests, approximation of both as products over one common
converging prefix is possible exactly when the points outside the
fixed-prefix closure do not have opposite signs of $\chi$.
For two such points of the same sign take a common perturbation
$H-\operatorname{sgn}(\chi)s^2X^3$, using $s/\sqrt{|\chi|}$
in the corresponding difference formulas separately. If one
point is in fixed-prefix closure, take fixed-prefix approximants
first and choose the perturbation small enough for each fixed
approximant. This diagonal procedure also covers the case where
some actual input differences in the first approximation diverge.

The loss of one power in (1) is sharp. Use $u=v=1$ and a family
with $h=1/2+s,\ s>0$, changing only $H_3$. Keep $P_0=0$
and square data $(0,1,1,1,-1,1)$, holding all other numerical
coordinates fixed. The moving-prefix distance is $O(s)$
by the zero-loss point at $s=0$. The fixed-prefix distance
stays bounded below. Otherwise (2) on a converging sequence,
necessarily with $|b|\to\infty$, would imply $s b^2\to-1$.

## 4. Opposite signs which exclude all alternative positions as well

Use
$$
 \begin{gathered}
   L=X^4,\ H=X^8+X^6+X^5+X^3/2,\ T=HL,\ R=H+X^2-X,\\
 F=T^2+(H^2+HX^2-3HX-LX^2+LX-2X^3)/4,\qquad
 G=TR-X^3/4 .
 \end{gathered}
$$
Here $h=1/2,\ u=v=1,\ \eta=0$. Directly one has
$$
 K(F+tG)=(p,1+2p,1-2p,1,-1,t-2p),\qquad p=t^2-1 .
$$
Thus $P_\pm=F\pm G$ satisfy (4) with $\kappa=1,\chi=\pm1$.
Both $\rho_5(P_\pm,H)$ are zero, with finite approximants
from the explicit formula of §3. Neither $P_\pm$ belongs to
the fixed-prefix product closure.

In fact $\rho_{24}(F,G)>0$. First the competing-history
tests of PAIR-OBSTRUCTION apply. In its notation
$2H_3+h-H_6H_5=1/2$,
$$
 (A,B,C,D,I,J)=(-1,1,5/4,0,-2,-1/2),\quad
 \alpha=\beta=k=0,\quad m=-1/4,\quad \det(6)=-3/8 .
$$
Consequently a converging sequence of simultaneous readouts
would have the standard four-product spaces converging to
this $V$ after the indicated normalization. Both high
directions after that prefix are furnished by two products.
They have two distinct finite positions in the pencil or one
finite position and the pure twenty.

The two homogeneous cubic expressions of PENCIL-44 on the
limiting square data give
$$
                       R_1=-4p,\qquad R_2=8tp^2-2p .
$$
A true pure twenty would force the leading coefficient of the
second quintic to vanish by [ONE-DIRECTION](ONE-DIRECTION.md) §3. Hence it cannot
occur for sufficiently close data. No finite mark may go to
infinity either, since the second quintic has degree five with
leading coefficient tending to eight. Thus both positions
must tend to roots of the limiting $R_1$. As each is simple,
at most one can tend to each root, by uniform derivative
control on small intervals about them. They must tend to
opposite roots, contradicting the sign requirement in §3
for their common prefix. The sign argument uses only the
limits of the square coordinates and therefore permits
the positions to move.

The order of the constant in (3) is therefore sharp too, at
the fixed positions $\pm1$. Perturb only $H_3$ to $1/2+s$
in all these explicit polynomials. Both individual distances
are $O(|s|)$ by comparison with the central pairs, while
the simultaneous loss stays bounded below by continuity of
distance to the fixed set of allowed simultaneous readouts.

## 5. Even unrestricted shared approximation of the whole space fails

Set $W=V+\langle F,G\rangle$. The unit sphere of $W$
has positive simultaneous distance to all six-product readout
spaces without any output caps, in the full coefficient norm.
Here we justify the extra assertion, since (3) and §4 used
the cap of 24.

Use the compactness and ranks in [ONE-DIRECTION-SHARED](ONE-DIRECTION-SHARED.md) §§1–2.
In its notation the square maps along an arbitrary approaching
flag have the form
$$
        q_i(a,b,c,d_1)=q_{u_i,v_i,h_i}(a,b,c,d_1)+2ab\,\omega_i,
\qquad (u_i,v_i,h_i)\longrightarrow(1,1,1/2),\quad \omega_i\to0.
$$
The limiting first coordinate is zero for every bounded limit
of squares with unbounded inputs, and all such limits satisfy
the same cubic identities. The argument of its §3 at infinity
uses only the nonzero quintic coefficient of $R_2$, the
injective differential and uniqueness modulo sign at $q(R)$.
The latter two follow from $p_R=1,\Delta_R=4$. In particular
a pure twenty and escape of the positions to infinity are
impossible. Every finite limiting position is a root of $R_1$,
hence is $t=\pm1$. Write the square vector of the deformed
pencil as $K_i(t)$.

For a candidate sequence of squares near either root the inputs
must be unbounded. By (3) of ONE-DIRECTION-SHARED the term
$2ab\omega_i$ tends to zero. By the same second and third
entry argument as in §3 here, $|b|\to\infty$.
Set
$$
     s=b^{-2},\quad A_*=ab,\quad
     C=2bc-u_i b^2,\quad D_0=2bd_1-v_i b^2 .
$$
The limiting values are $s=0,A_*=1,C=1,D_0=-1$.
The new equations for the first, second, fourth and fifth
coordinates, and for the sixth after multiplication by $s$,
are
$$
 \begin{aligned}
  A_*^2s&=(K_i-2A_*\omega_i)_1,\\
  A_*(u_i+Cs)&=(K_i-2A_*\omega_i)_2,\\
  C&=(K_i-2A_*\omega_i)_4,\qquad
  D_0=(K_i-2A_*\omega_i)_5,\\
  -\eta_i+s((v_i C+u_iD_0)/2+CD_0s/2)&=
                                 s(K_i-2A_*\omega_i)_6 ,
               \qquad \eta_i=h_i-u_i v_i/2 .
 \end{aligned}
$$
The determinant of left minus right in $(t,A_*,C,D_0,s)$
at either limiting solution is two. The last pivot is $-t$
and the first one $-2t$. Treat all coefficients as parameters.
Thus at most one product line in a perturbed pencil can lie
near each root. The final equation and $s>0$ require the
two opposite signs of $\eta_i$. Accordingly there is at
most one actual product line on each sufficiently close plane,
even with these perturbed square maps.

The fifth-product line must tend to one of the two indicated
finite positions, by adjoining any converging complementary
line as in ONE-DIRECTION-SHARED §4. Either limiting representative
has degree 24. The direct-sum projection argument of that
section therefore applies unchanged, regardless of which root
is the limit. Projecting the sixth step gives two distinct
product lines on a nearby plane, a contradiction.

The exact arithmetic, including the signed escaping equations,
the determinant at both roots and the competing-history guards,
is in [five_joint.py](five_joint.py) with replay [five-joint-replay.txt](five-joint-replay.txt).
