# Collective direction of the seven-coordinate defect at the separating end

This note concerns the choices $U V_1/h>0$ and $\delta<0$ in [RESIDUE-FIVE](RESIDUE-FIVE.md). Its purpose is to distinguish the scalar pole that would
be needed for full coverage from the actual coupled seven-coordinate
limit. Use $E=Z-Y$ for the defect in that note, and fix the order of
limits: first choose the divisor scale $p$ finite as there, then take
the first shift $s$ to either infinity.

**Proposition.** Write $x_3,z$ for the limiting scalar and two-vector
of [RESIDUE-THREE](RESIDUE-THREE.md) §§1,4 along this branch. Then
$$
 \lim_{s\to\pm\infty}s^{-8} E
      =-(3x_3^2-2x_3)\,P_z,\qquad
     z=\frac{\alpha}{2}(U,-V_1),\qquad x_3<0.                       \tag{1}
$$
Here and below use the representative after the free old readouts,
$$
 P_z=z_1 X^6+z_2 X^5+(e z_1+d z_2)X^3
    =L(z_1X^2+z_2X)-d z_1X^4-e z_2X^2.
$$
Therefore neither end of this parameterization can deliver a
vanishing simultaneous defect. The limiting directions on the
unit sphere of the seven entries, closed over the allowed shape
choices, form exactly the unit circle of the plane
$$
    E_{11}=E_{10}=E_9=E_7=0,\qquad
                   14 E_3=N_{53} E_6+N_{54} E_5.                 \tag{2}
$$
The whole circle occurs for either sign of $R_{11}/h$ separately
and either sign of $s$. In particular no real linear functional
that is nonzero on the plane can have one weak sign on all these
ends. One can take actual programs for every $N$ by [prescribing the separation](RESIDUE-SEPARATION.md).

**Proof.** Write $\widetilde G=G-xS-y\psi$ and
$$
 \widetilde F=P+b\widetilde G+[J(xS+y\psi+C_-)]_+,\qquad
            W_0=L+c_J-b,\qquad [J]_+=L+c_J .
$$
Then $G'=\widetilde G-z_0$, $F'=\widetilde F+x^2+z_0 W_0$.
In $V$ the old directions include constants. Modulo $V$ the
exact product is therefore
$$
   F'G'\equiv x^2 G+\widetilde F\widetilde G+
                   z_0(W_0\widetilde G-\widetilde F).             \tag{3}
$$
Here $W_0$ stays bounded. Along the end
$c,c_*,a,g\to0$, $r\to1$, $m\to2z$, $l\cdot z\to0$,
$z_0/s^5\to-x_3$ and $y/s^3\to0$. All changes from these
limits in the analytic variables are $O(1/s)$.
By the leading mark formulas
$$
 s^{-2}G\to (z\cdot X)L\bmod V,\qquad
 s^{-3}\widetilde F\to -(z\cdot X)L\bmod V .
$$
For the second conclusion use $\widetilde F\equiv P+bG\bmod V$
and $P=O(s)$. From the cap expansion of $C$ in RESIDUE-THREE (2)
one also obtains
$$
       s^{-3}\widetilde G\to z\cdot X-x_3 S\bmod\mathbb R ,
               \qquad \widetilde G=O(s^3).
$$
Indeed $[s^3]P_{16}$ is the polynomial part of $W_0'A^3/D^2$
with $W_0'$ the series called $W_0$ in that note. Its quartic
entry tends to zero, and its two entries at two and one tend to
$z$. At power four only a constant proportional to $g$ occurs,
so the whole polynomial is $O(s^3)$ on the branch.

We record the bound $\widetilde F=O(s^4)$ on **all** rows,
also before reduction by $V$. The term $b\widetilde G$ is
$O(s^4)$. In $[JS]_+$ the only possible order-two term is
the constant from $-2W_0'S/D$, proportional to $g$. It is
therefore $O(s)$ overall. The terms in $[J\psi]_+$ are also
$O(s)$. Finally $[JC_-]_+$ only uses the first four negative
entries of $C$. The only possible order-five term there is at
the fourth slot, and its coefficient is proportional to $g$.
The positive part uses only the strictly positive coefficients
of $J$, which are fixed at $L$. This proves the required bound.

Consequently the middle term of (3) is negligible at scale $s^8$.
Since $LH\in V$ and $S\to H+2z\cdot X$ modulo constants,
the three contributions left in (3) give
$$
    x_3^2 n-x_3\{(1-2x_3)n+n\}=(3x_3^2-2x_3)n
     \quad\bmod V,\qquad n=(z\cdot X)L.
$$
Taking the negative sign gives (1) because $Z$ stays bounded,
the pivot projection modulo $V$ is continuous on this bounded
family, and $n$ projects to $P_z$ on rows $6,5,3$. The formula for $x_3$ is
$2\alpha^2 U V_1/(h d_\tau)$ with $U V_1/h>0$ and $d_\tau<0$,
so the vector is nonzero.

Finally $U=(N_{54}-14d)/5$, $V_1=(N_{53}-14e)/5$.
This gives (2) identically. Every direction with both components
nonzero can be chosen by prescribing the ratio of $U,V_1$ and
then making both magnitudes large. The limit $h/(U V_1)\to9/14$
works also for opposite signs. The two signs of $\alpha$ are
available. The axis directions follow by closure. [RESIDUE-SEPARATION](RESIDUE-SEPARATION.md) gives the same limits with both positions distinct throughout the approximating sequence.

[DEFECT-CROSSING](DEFECT-CROSSING.md) varies the sign regime and cancels the leading coefficient transversely. For the consequences for every scalar test, including the missing normals, see [DEFECT-SECONDARY](DEFECT-SECONDARY.md) and its [independent audit](AUDIT-NORMALS.md).
