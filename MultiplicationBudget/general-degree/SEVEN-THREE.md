# Three high odd rows at degree 44

Consider real seven-product programs, with $Y$ monic of degree 44
and $Y_{43}=0$. Set
$$
\begin{gathered}
 c=Y_{42}/22,\qquad \gamma=Y_{41},\qquad
 \Delta=Y_{39}-20 c\gamma,\qquad
 \Lambda=Y_{37}-19 c\Delta-190c^2\gamma,\\
 I=\{3,5,6,\ldots,42\}\setminus\{37,39,41\},\qquad
 R=\max_{j\in I}|Y_j|^{1/(44-j)},\\
 N=4/3,\qquad D=303/250,\qquad C=41/20,\qquad C_0=1123/100,
 \qquad b=C/C_0 .
\end{gathered}
$$
Thus $I$ contains 36 entries, with every index from 5 to 42 included
except the three specified ones.

**Theorem.** When $\gamma\ne0$, a real seven-product program giving
$Y$ **exactly** exists unless the following hold simultaneously:
$$
 \boxed{\begin{aligned}
   N|\gamma|&<R^3,\\
   |\Delta|&<(b/N)|\gamma|^{2/3} R^3,\\
   |\Lambda|&<(C/N)^2|\gamma|^{1/3} R^6 .
 \end{aligned}}                                                     \tag{1}
$$
In particular, when $N|\gamma|\ge R^3$ with $\gamma\ne0$, one may
choose $Y_{37},Y_{39}$ arbitrarily and simultaneously. This covers
all $X^{44}+X^{41}+aX^{39}+dX^{37}$ with any $a,d\in\mathbb R$,
even after adding coefficients of magnitude at most one in the 36
rows of $I$ and unrestricted entries at $0,1,2,4$.

For $\gamma=0$ the entire hyperplane belongs to the closure by
[ADJOINT-CONE-44](ADJOINT-CONE-44.md). A point there with
$(Y_{39},Y_{37})\ne(0,0)$ is interior to the closure by (1)
and continuity. Nothing here rules out a nonempty open gap inside
the three strict inequalities.

## 1. Shifted coefficients

As in [SEVEN-CONE-44](SEVEN-CONE-44.md), set
$$
 Y=P(X^2+c)+\gamma X Q(X^2+c),\qquad
 \Omega=Q_{19}=\Delta/\gamma,\quad q=Q_{18}=\Lambda/\gamma .
$$
Expanding by the binomial theorem and using $Y_{37}/\gamma=
q+19c\Omega+190c^2$ gives, for $1\le i\le17$,
$$
 \begin{aligned}
 Q_i={}&\sum_{m=i}^{17}\binom mi (Y_{2m+1}/\gamma)(-c)^{m-i}
      +\binom{18}i q(-c)^{18-i}\\
      &-(18-i)\binom{19}i\Omega(-c)^{19-i}
                +\binom{20}i\binom{19-i}2(-c)^{20-i}.
 \end{aligned}                                                     \tag{2}
$$
Use the slots of SEVEN-CONE-44. For even $j=2i$ take $L_j=P_i$
with $m_j=22-i,\ 3\le i\le20$. For odd $j=2i+1$ take $L_j=Q_i$
with $m_j=20-i,\ 1\le i\le18$. Define
$$
 \begin{aligned}
 H_{2i}&=D^{22-i}
  \left(\sum_{m=i}^{20}\binom mi22^{i-m}
              +(21-i)\binom{22}i22^{i-22}\right),\\
 H_{37}&=C^2,\\
 H_{2i+1}&=ND^{20-i}\sum_{m=i}^{17}\binom mi22^{i-m}
             +\binom{18}i C^2(D/22)^{18-i}\\
    &\quad +(18-i)\binom{19}i b(D/22)^{19-i}
            +\binom{20}i\binom{19-i}2(D/22)^{20-i}\qquad (1\le i\le17).
 \end{aligned}                                                     \tag{3}
$$
Append $\gamma^2,c\gamma^2$ to $L$ with bounds $1,D/22$
and weights $3,4$. The rational comparisons in
[seven_three.py](seven_three.py) give
$$
 D^3>N^2,\quad H_j\le C^{m_j},\qquad
 H_{40}\le(517/1000)C^2,\qquad
 (C^2+19(D/22)b+190(D/22)^2)^3<2^7 .                              \tag{4}
$$

## 2. The three alternatives

Put $y=|\gamma|$ and define
$$
 \mathcal Z=\max\left\{
     \max_{1\le m\le19}|Y_{44-2m}|^{1/m},
     \max_{3\le m\le19} (|Y_{41-2m}|/(Ny))^{1/m}
                     \right\},\qquad
 z=\max\{\mathcal Z/D,\ y^{2/3},\sqrt{|q|}/C,\ |\Omega|/b\}.
$$
Then
$$
                           |L_j|\le H_j z^{m_j}.                  \tag{5}
$$
Indeed $|c|\le Dz/22$, each retained raw even entry has bound
$(Dz)^m$, and each retained odd entry divided by $\gamma$ has
bound $N(Dz)^m$. Equations (2)–(3) use the exact weights, with
$|q|\le C^2 z^2,\ |\Omega|\le bz$. Also $y^2\le z^3$, giving
both appended comparisons.

* If $z=|\Omega|/b$, (4) and (5) give $M_*\le Cz=C_0|\Omega|$.
  Apply [the first translated test](ADJOINT-CONE-44.md).
* If $z=\sqrt{|q|}/C$, apply the real boxes of §3 below.
* If $z=y^{2/3}$, dilate to $y=1$ so $z=1$. Every term of $z$
  has weight two. Here $|Y_{37}|\le C^2+19(D/22)b+190(D/22)^2$
  and (4) gives $|Y_{37}|^3<2^7$. To apply the central test of
  ADJOINT-CONE-44 with radius cubed at most two we need the
  remaining raw rows to satisfy the weight bounds for that radius.
  For the even rows $D^3<2^2$ suffices. For the odd rows use
  $|Y_{41-2m}|\le ND^m\le 2(2^{2/3})^m$. The two entries 39
  and 41 are omitted by that test. This gives a real program,
  which is restored to the given target by inverse dilation.

Any miss thus requires $\mathcal Z/D$ strictly greater than all
three other terms. To see (1), normalize to $R=1$ if $R>0$.
For $Ny\ge1$ we would have $\mathcal Z\le1<Dy^{2/3}$ by (4).
For $Ny<1$ we have $\mathcal Z\le(Ny)^{-1/3}$, since the first
retained odd weight is three. Thus $\mathcal Z/D\le1/(Ny^{1/3})$
by (4). Multiply the last two bounds by $y$ and undo dilation.
If $R=0$ then $\mathcal Z=0$ and there is no miss.

This also explains the exponents shared with
[B-THREE-32](B-THREE-32.md). The first remaining odd weight is three.
The two removed shifted odd entries have weights one and two in
the even variable. These give $y^{1-1/3}$ and $y^{1-2/3}$ respectively.
The exponents describe sufficient regions in two individual problems.
They do not yield an inequality between the optimal degrees.

## 3. A real inverse on the second odd row

In the remaining case put $d_*=\sqrt{|q|}=Cz>0$,
$\sigma=\operatorname{sgn}(q)$, $m=|\Omega|/d_*$ and $p=P_{20}/d_*^2$.
Then $0\le m\le1/C_0$ and $|p|\le517/1000$.
Choose a sign $\epsilon$ from the certificate containing the given data
and set
$$
 T=\epsilon\,\operatorname{sgn}_+(\Omega)\,s/d_*,
 \qquad \operatorname{sgn}_+(0)=1,\qquad s>0.
$$
Use $Z=T(X^2+c)$, $U=\gamma T^2 X$, so the row 41 slot is one
in $T^{22}Y$. In [the equation map](seven_cone.py), use $s$ for
unknown $x_5$ and supply $\xi=\epsilon m s$ in the row 39 slot.
The entries of the target at 40 and 37 are $ps^2,\sigma s^2$.
All other entries are the $L_jT^{m_j}$ from (5), with the required
signs on the last two, $\tau=\gamma^2 T^3,\ \rho=-c\gamma^2T^4$.
This gives 36 equations in 37 unknowns with 38 external parameters,
first $\epsilon m,p$, then the remaining 34 slots and $\tau,\rho$.

For each rectangle in $m,p$ use the signed endpoints for the first
two external parameters. Each record gives a positive number $S$
with $0<s<S$ certified on the box below. For the other parameters
use the symmetric intervals of radii $H_j(S/C)^{m_j}$, which
contain all required values by (5).

## 4. Reproduction

The [fourteen records](seven-three-seeds.json) encode the intervals of
$m,p$ by integer coordinates in units of $1/(256 C_0)$ and
$517/(256000)$ respectively. The script checks every elementary
rectangle for each $\sigma$. The rectangle sign $\epsilon$ can
be chosen separately for each record. The center $x_0$, basis
$V$, error radii $r$ and bound $S$ use units of
$10^{-16},10^{-13},10^{-16},10^{-9}$ respectively.

Let $\theta_0$ be the external center and $J,F$ the unknown and
external derivative matrices at $(x_0,\theta_0)$. With
$$
 B_0=\operatorname{mid}((JV)^{-1}),\qquad
 L_0=-\operatorname{mid}(V B_0 F),\qquad
 x=x_0+Vw+L_0(\theta-\theta_0)
$$
the [verifier](seven_three.py) uses 200-bit balls and the
[signed remainder calculation](adjoint_check.py) of ADJOINT-CONE-44.
It checks $0<s<S$, invertible $B_0$, positive $\kappa$, nonzero
prefix guard, and $|(w-B_0f(x,\theta))_i|<r_i$ on the entire
product of $|w_i|\le r_i$ with the external box.

Hold $m,p$ fixed. Update $w$ by $w-B_0 f$ and the other 36
parameters by the actual required values at $T(x)$ above. This
continuous map preserves a compact convex box. Its Brouwer fixed
point gives $f=0$ and all prescribed coefficients simultaneously.
The seven real products of SEVEN-CONE-44 produce the target
exactly, including the four freely restored rows. For the
[replay](seven-three-replay.txt) run `python -B seven_three.py`
with python-flint and assertions enabled.

A second implementation uses separate even and odd polynomial arrays
and builds the product map directly. Run
[seven_independent44.py](seven_independent44.py) for all fourteen
records and [seven_middle44.py](seven_middle44.py) for the other
eleven in [ADJOINT-CONE-44](ADJOINT-CONE-44.md). See the
[independent interval replay](seven-independent-replay.txt).
The [rational substitutions](seven_physical44.py) exercise the original
variable at 112 points. The [symbolic checks](seven_symbolic44.py)
use SymPy for the first two nontrivial products after the free basis,
the splitting of the next two and the shifted high coefficients.
Their [replay](seven-physical-replay.txt) is a separate check on the
identities used in the proof.
