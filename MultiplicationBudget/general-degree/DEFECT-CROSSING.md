# Cancelling the collective leading direction and the next two obstructions

Use the branch of [RESIDUE-FIVE](RESIDUE-FIVE.md) and [RESIDUE-SEPARATION](RESIDUE-SEPARATION.md) and the notation
of [RESIDUE-THREE](RESIDUE-THREE.md). Here the five high errors may even have bounded
prescribed values, but in the conclusions on the residual polynomial
take them zero. Write $E=Z-Y$ for the remaining seven quotient errors.
Use $[H]_6=u,[H]_5=v$ in ordinary coefficients. Take $k=(U,V_1)$,
$l=(V_1,U)$ and let
$$
        z=(z_1,z_2)=\alpha(U,-V_1)/2,\qquad
        P_z=z_1X^6+z_2X^5+(e z_1+d z_2)X^3
$$
at the limiting solution. All limits take a sufficiently large
divisor scale first and keep it finite as $s$ tends to either
infinity. We work on ordinary analytic neighborhoods of these
solutions, with nonzero guards as in those notes.

Throughout the seven rows we use the projected representative
$P_z$ of $L(z_1 X^2+z_2 X)$, deleting $d z_1 X^4+e z_2 X^2$
by old readouts. This is important for identities of polynomials.

## 1. Adjustable large-shift coefficient

For every fixed $N$, retain the endpoint $r=1$,
$c=c_*=a=0$, $m=\alpha(U,-V_1)$ of RESIDUE-FIVE.
The sign restriction $\delta<0$ is unnecessary at this endpoint.
There $E_{16}/s^6$ in the implicit equations has limiting factor
$(\theta-3\tau)x_3^2$, so one only needs $\tau=\theta/3\ne0$
and $d_\tau=\delta-\theta^2/3\ne0$, along with the other open
guards. The leading quantities are
$$
          x_3=\frac{2\alpha^2 U V_1}{h d_\tau},\qquad z_5=-x_3 .
$$

At fixed $H,L$ the quantities $c_*,m$ are independent of $j$.
Indeed $\partial_j E_*$ through the needed rows is
$-4NH/D^5$, a degree-four series with logarithmic head
$[H]-[L]$. Its polynomial part is $-4\psi$ modulo constants.
The contribution to $c_*,m$ is cancelled by $\partial_j\theta=-4$.
Also $\partial_j\delta=-3\theta$, so
$$
       d_\tau=\theta^2/24+\delta(0)-3\theta(0)^2/8.
$$
Choose $U V_1/h>0$ and sufficiently large $|\alpha|$ as in
RESIDUE-THREE. Then $\delta(0)<0$. Either sign of $\theta$ is
available at $d_\tau=3\alpha^2UV_1/h$. The remaining divisor
solve, the low mark solves, and separation apply at these
finite data as before. Thus $x_3=2/3$ is available transversely:
$\partial_j d_\tau=-\theta/3\ne0$. Changing $j$ by a bounded
multiple of $1/s$ is allowed in these analytic families, including
with the nonzero value of $s\ell$ prescribed.

## 2. The two collective orders

At the tuned limit $x_3=2/3$, there is a scalar $b$ such that
$$
      \boxed{\displaystyle
         E/s^7\longrightarrow bP_z+\frac{32}3 z_1 z_2 X^3 .
             }                                                   \tag{1}
$$
The coefficient $b$ can be set arbitrarily by changing only
the first correction to $j$ and continuing all other implicit
solves. In particular a pure cubic is possible as this limit.
The scalar transverse to $P_z$ is always nonzero on this branch.
There is also a higher-row constraint at the next scale:
$$
 \boxed{\displaystyle
   E_{11}=O(s^5),\qquad
       \frac{E_7-v E_{10}-u E_9}{s^6}
                         \longrightarrow \frac{14}3 z_1 z_2 .
       }                                                         \tag{2}
$$
At the tuned point $h d_\tau=-12z_1z_2$. The coefficient in
(2) is therefore $-7 h d_\tau/18$, and the one transverse to
$P_z$ in (1) is $-8 h d_\tau/9$. Their common source is exactly
the nonzero limiting pivot $\operatorname{res}(JS)$ in
RESIDUE-THREE (5). In particular a further cancellation of
this kind would leave that regular case.

Here $E_i$ means the coefficient at degree $i$ of the defect.

In particular
$$
       \frac{14 E_3-N_{53}E_6-N_{54}E_5}{s^7}
                      \longrightarrow \frac{448}3 z_1 z_2 .       \tag{3}
$$
Indeed $14(e z_1+d z_2)=N_{53}z_1+N_{54}z_2$.
Thus the variation eliminates the simultaneous term of order
eight but cannot drive the norm of the remaining vector to zero
on this regular family. Both signs of the obstruction in (3)
are present. One may change the sign of $s$ on fixed divisor
and residue sign branches, keeping the limiting signs of $h$
and $R_{11}/h$. This conclusion is distinct from excluding
solutions at other shapes or finite parameter values.

## 3. Accounting for the variation of all shape parameters

Write $A=x/s^3$, $B=z_0/s^5$, and let $z=m-i$ now denote the
current two-vector, before taking the limit. Use the ordinary
six-row solve of RESIDUE-THREE, so $M_2=0$, $y=\operatorname{res}C/h$.
Put
$$
 \Lambda=3A^2+2B,\qquad
 B_{23}= -2 A z+B j_*,
 \qquad B_5=2A(ez_1+dz_2)+B J_{-5}.
$$
For an ordered pair $a$ and a scalar $b_5$ define
$$
      \Gamma(a,b_5)=P_a+
            (b_5+(v-e)a_1+(u-d)a_2) X^3 .
$$
Let $Y^\circ$ denote the product $F'G'$ after reducing the rows
at $12,8$ by $T,H$ in that order, then restricting to the seven
low rows. Its leading order-eight coefficient, **as a function of
the current shape**, is exactly
$$
   Y^{[8]}=\Lambda (P_z+(l\cdot z)X^3)
                           +A\,\Gamma(B_{23},B_5).                \tag{4}
$$
At this order one uses $y/s^3=g+l\cdot z/h$.
At order seven in the four rows $11,10,9,7$ the coefficients are
$$
                      \Lambda (0,z_1,z_2,vz_1+uz_2).             \tag{5}
$$
Both formulas are before imposing the five high equations.
One can treat $A,B$ as two independent bounded scalars.
In particular they include the effects of a moving quartic
difference $g=O(1/s)$, and terms with $s^4g$ in the constant
of $[C]_+$ cannot just be dropped from the product.

Here is one direct interpretation of (4). Write
$\widetilde G=G-xS-y\psi$,
$\widetilde F=P+b_{\rm Cat}\widetilde G+[J(xS+y\psi+C_-)]_+$,
where $b_{\rm Cat}$ denotes the root of the quadratic.
Modulo $V$ the product is
$$
 x^2G+\widetilde F\widetilde G+
 z_0\big((L+c_J-b_{\rm Cat})\widetilde G-\widetilde F\big).
$$
At order eight the middle term has only old entries: the only
order-four part of $\widetilde G$ is constant, the order-three
part is old, and the order-five term in $\widetilde F$ is
constant with the order-four term old. The first term gives
$A^2(z,l\cdot z)$ on the basis $LX^2,LX,X^3$.
The last gives $B(2z+A j_*,2l\cdot z+A c_* h)$.
Expanding $\Gamma$ with $J_{-5}=c_* h-(v-e)(j_*)_1-(u-d)(j_*)_2$
gives precisely (4). In particular, at the original separated
end $A\to x_3$, $B\to-x_3$ this independently confirms the
term $-(3x_3^2-2x_3)P_z$ of [DEFECT-CIRCLE](DEFECT-CIRCLE.md) in the error.

For the next term, expand the negative-row vector of the six-row
solve at a fixed shape before imposing the high rows:
$$
 (M_2,M_3,M_5)=s^5(B_{23},B_5)+s^4(V_{23},V_5)+O(s^3).
$$
The left side is bounded on the actual implicit branches, by
the identities for the rows 17 and 15, including bounded
prescriptions. Hence
$$
       \Gamma(B_{23},B_5)=-s^{-1}\Gamma(V_{23},V_5)+O(s^{-2}).
$$
At the tuned limiting shape the **static** coefficient of order
seven satisfies
$$
 Y^{[7]}-\tfrac23\Gamma(V_{23},V_5)
      =\tfrac43\tau P_z-\tfrac{32}3 z_1 z_2 X^3.                 \tag{6}
$$
At order six write $Y^{[6]}_i$ for the corresponding entries.
The two needed static identities are
$$
       Y^{[6]}_{11}=0,\qquad
       Y^{[6]}_7-vY^{[6]}_{10}-uY^{[6]}_9=-\tfrac{14}3 z_1 z_2 .
                                                                    \tag{7}
$$
The symbolic verification in §4 uses the original Laurent
recurrences throughout, including both old pivot subtractions.

Combine (4) and (6). At the tuned limit $\Lambda=O(1/s)$.
Its first coefficient $\lambda_1=\lim s\Lambda$ exists by
analyticity, and $b=-\lambda_1-4\tau/3$ in (1), since the error
takes the negative sign on the product and the given quotient
stays bounded. Changing $j$ to $j+\zeta/s$ changes $\lambda_1$
by $\zeta\partial_j(3x_3^2-2x_3)$, nonzero per unit $\zeta$ by §1.
For (2), all the moving terms of (5) are killed by the two
linear combinations in (7), so no unknown first corrections
remain there either. In particular the coefficient transverse
to the plane in (3) cannot be cancelled by simultaneous motion
of the other implicit parameters. Even for convergence of the
external parameters without a specified rate to a tuned end,
one can use $E_3-(v-e)E_6-(u-d)E_5$ instead. This linear form
annihilates the entire first term in (4) for every current shape.
Its ratio to $s^7$ tends to $32z_1z_2/3$ by (6).

## 4. Independent polynomial verification

Run [defect_crossing.py](defect_crossing.py) with SymPy. See the [local replay](separated-defects-replay.txt). The symbolic ring and recursions
are those of [residue_five.py](residue_five.py), with the following additions. Use
$y_*=s^{-1/4}$ temporarily for scaling, replace $X$ by $X/y_*$
and normalize each polynomial by its degree. Forms start with
downward index zero, and the coefficient at each index is a
polynomial in $y_*$ through weight thirteen. Products of normalized
forms add both descending indices and weights. The code uses
the raw recursions $C(P+b_{\rm Cat}C)=Z$ and
$CJ=P+2b_{\rm Cat}C$ through the same weights.

To construct $\Delta$ in degree twenty use $A S$, placed at
index 12, $y\psi$ placed at 16 with normalized scalar $y/s^4$,
the constant $B$ at 20 and all strictly negative rows of $C$.
In the first test the variable called ly is the free leading
$y/s^3$, so the inserted normalized coefficient has weight four.
The product uses the positive part of $J\Delta$ and the scalar
$x^2$ before the two old pivot subtractions. In row $i$ the
coefficient at order eight is the entry of weight $12-i$,
and order seven uses weight $16-i$. The extra term
$2B(h\,\mathrm{ly}-hg-l\cdot z)$ in the cubic at the leading order vanishes on
the actual leading solve. This verifies (4) and (5) even with
all shape entries independent.

In the second test use $A=2/3$, $B=-2/3$, $c_*=a=0$,
$\theta=3\tau$, $i=z$, $m=2z$, $l\cdot z=0$.
Write $y_2$ for the coefficient at $s^2$ in $y$. It is inserted
at weight eight in the same slot, and $h y_2$ is the weight-13
entry of the negative first row of $C$. Keeping $y_2$ symbolic
avoids division by an indeterminate. The code verifies (6)
modulo just this linear relation, with multiplier $4/3$ for the
discarded equation in the cubic. The $s^4$ terms in the three
entries of $J\Delta$ come from weights $10,11,13$ at the indicated
negative rows. Finally the entries in (7) use weights
$9,10,11,13$. No sampled substitutions or numerical predicates
are used in these checks.
