# Checks on the direct oblique passage

An independent Codex review checked the equations of [OBLIQUE-JOIN](OBLIQUE-JOIN.md)
and ran its symbolic and integer checks. The paths and the
three bands hold with the stated parameters and genericity.
Here are points where seemingly small changes affect the proof.

* In the 54 and 48 divisions put $\alpha=A,b=B,\lambda=l$.
  The two quotient coefficients in degrees eight and seven are
  $f-A+t^2$ and $2At-B-ft+g-t^3$ with $g=T_{11}$.
  Subtracting any multiple of the old register before
  division affects neither of the first two reduced tests in
  (5), because in 48 its fourth and third quotient entries
  are proportional to $1,t$. In particular using the
  **positive** quotient rather than including the constant
  changes the remainder by a multiple of the divisor,
  whose third-minus-$t$-fourth row is zero.
  The first reduced equation in 48 differs from the one
  in 54 by $O(1)$ before division by $B$, since
  $P_6=O(B)$ and $u+2t=O(1/B)$. Similarly $P'_7-P_7=O(1)$.
  The displayed limiting system is triangular as written,
  and after $w=2t+O(1/B)$ is imposed one obtains $P_6=O(1)$.
  Thus $P_8'$ indeed has the same finite limit in the two
  paths. In the reciprocal size $m=1/(\epsilon k)$ the
  extra raw path in 48 has $A/m\to-2$ and $B/m\to-t$,
  but gives exactly the same effective spaces by
  [OBLIQUE-RIGIDITY §3](OBLIQUE-RIGIDITY.md).
* The multiplier for 47 has its linear coefficient fixed by
  centering the fourteen. The reduced coefficients on
  degrees ten and nine then fix $i,j$ as in (7).
  Substitution in the residual at seven, and division of
  that residual and the two low ones by the three indicated
  powers, gives precisely the three equations printed there.
  The leading solve also has the apparent solution $r=-1$,
  but the eighth entry divided by the seventh does not tend
  to zero there. The original proof requires only its chosen
  $r=1$ branch. This choice gives $p\sim7t\lambda^2$ and
  the eighth velocity $-(T_{12}+c+59t^2)/2$ with respect
  to $\epsilon$. The ninth velocity is $-6t$, so the mixed
  correction to $V$ in (3) is exactly $-7t(X^9+4tX^8)$.
* With the appended velocity rows in the script called
  $l,a,b$, the actual rows doubled are $l,l+a,l+a+b$.
  Their three pair determinants are $u,u+v,v+w$ in the
  script's notation. A nonzero determinant for each pair
  gives one derivative bounded away from zero per pair
  after division by $1+|A|$, by the compactness of the
  normalized vectors $(1,A)/(1+|A|)$. A common interval
  keeps the chosen derivatives away from zero because
  both coordinates are analytic. At a nonzero displacement
  the relevant inverse uses a nonzero approach parameter.
  Differentiating the resulting local analytic right inverse
  proves regularity even though certain raw parameters
  become unbounded on passage to zero.
* The algebraic exceptional set for these finitely many
  conditions on the 50 controls has high image of dimension
  at most 49 by the ordinary dimension theorem. In particular
  the claims hold simultaneously at **every** such center
  over a general high block, regardless of signs or
  multiplicity on other inverse branches. The statement does
  not imply that any such center exists over every high block.

The independently checked output is the same high determinant
and seven modular values as in the repository replay. The companion
notes OBLIQUE-RIGIDITY and [ROOT-SLOPE-55](ROOT-SLOPE-55.md) give two different
limitations on attempts to turn this switch into a passage
along a whole relaxed 55 curve.
