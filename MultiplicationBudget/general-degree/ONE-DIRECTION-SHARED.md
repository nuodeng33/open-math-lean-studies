# Obstruction to one shared six-product space, with unrestricted intermediate degrees

This uses the regular one-direction family of [ONE-DIRECTION](ONE-DIRECTION.md) and the
bilinear surjectivity in [PARALLEL-REPAIR](PARALLEL-REPAIR.md) §1. All distances in this note
are for the ordinary coefficient norm in $\Pi_{64}$, including every
coefficient above the intended degree. The same conclusions hold with
any norm on this finite-dimensional space. No truncation of outputs
is allowed.

Let $E=\langle1,X,X^2,X^4\rangle,\ U=E+\langle H\rangle,$
$V=U+\langle T\rangle,\ T=HL,\ L=X^4+dX^2+eX$.
Take the degree-24 product $A$ and the twenty $G$ of that family,
and $W=V+\langle A,G\rangle$.
Then every element of $W$ separately has a six-product evaluation.
However
$$
 \inf_{\mathscr S}\ \max_{F\in W,\ \|F\|=1}
                         \operatorname{dist}(F,\mathscr S)>0,       \tag{1}
$$
over spaces of linear readouts of six-product programs. In particular
even allowing products with degree above 24 does not supply a
sequence of shared spaces approaching this unit sphere.

For the separate evaluations the first four products give $V$.
Modulo $V$ every monic degree-24 element of $W$ has the form
$T^2+TP+M$, with $P\in U$, $M\in U^2$. For the two additional
products take $(T+P/2)^2$ and $fg$ where $f,g\in U$ and
$fg\equiv M-P^2/4\pmod V$. Such $f,g$ exist by bilinear
surjectivity. Similarly $G\equiv TR+N$ uses $TR$ and
$fg\equiv N$. Scaling and the old readouts suffice for all
other entries.

For the stronger simultaneous preservation of the high parts
and the dependence on the reference target see
[PENCIL-SELECTION](PENCIL-SELECTION.md). The
[budget comparison](../../StructureCompetition/SHARED-READOUT.md)
uses the obstruction for finite menus as well.

## 1. Ranks along an arbitrary approximating sequence

If (1) failed the approximating spaces would have dimension eight
eventually, and would converge to $W$. Indeed approximate one
orthonormal basis by their vectors. The approximated basis is
independent for small errors and spans the entire readout space.
Each product must then add one dimension. Pass to limits of flags
of the intermediate readout spaces. By degree bounds $2^j$
after $j$ products and the pivots of $W$, the spaces after
two, three and four products must tend to $E,U,V$, respectively.
Write them as $E_i,U_i,V_i$. After one product the space is
$\Pi_2$, and one can take
$$
  E_i=\Pi_2+\langle Q_i\rangle,\quad Q_i=X^4+\tau_i X^3,\quad
  U_i=E_i+\langle H_i\rangle,\quad V_i=U_i+\langle T_i\rangle
$$
with $\tau_i\to0,\ H_i\to H,\ T_i\to T$.
The representatives $T_i$ need not have degree 12.
In particular the argument allows degree 16 at the fourth step.

Now $E_i^2$ has dimension eight by the pivots $0,\ldots,6,8$.
Since $H_i\in E_i^2$ the span $U_i^2=E_i^2+H_i E_i+
\langle H_i^2\rangle$ has dimension at most twelve. Similarly,
using $T_i\in U_i^2$, the dimension of $V_i^2$ is at most 17.
The limiting ranks are twelve and seventeen by $h\ne0$ and
[PENCIL-44](PENCIL-44.md). Consequently both squared spaces converge and have
these precise dimensions for large $i$.

## 2. All base points of the perturbed square maps

Put
$$
       S_i=X^2+\tau_i X/2,\qquad L_i=Q_i+dX^2+eX,\qquad
       U_i^+=\langle H_i,L_i,S_i,X\rangle .
$$
Then $S_i^2\in E_i$ and $X^2\in E_i$. By continuity of the
limiting bases, for large $i$
$$
 E_i^2=U_i\oplus\langle L_iS_i,L_iX,X^3\rangle,\qquad
 U_i^2=V_i\oplus\langle H_i^2,H_i S_i,H_iX,L_iS_i,L_iX,X^3\rangle.
$$
The displayed six columns define the coordinates of the symmetric
product $\mu_i$ on $U_i^+$ modulo $V_i$. Complete the basis
of $V_i^2/V_i$ by $T_i^2,T_iU_i^+$, valid by the rank statement.
Let $q_i(z)=\mu_i(z,z)$ in these coordinates, and write
$[L_i^2]=(0,0,0,-u_i,-v_i,-h_i)$,
$\omega_i=[H_i L_i]$. Then $\omega_i\to0$ and
$(u_i,v_i,h_i)\to(u,v,h)=(H_6-2d,H_5-2e,\operatorname{res}(H/L))$.
We have the **exact** identity
$$
 \begin{aligned}
 q_i(a,b,c,d_1)&=\widetilde q_i(a,b,c,d_1)+2ab\omega_i,\\
 \widetilde q_i&=(a^2,2ac,2ad_1,2bc-u_i b^2,
                                 2bd_1-v_i b^2,2cd_1-h_i b^2).
 \end{aligned}                                                       \tag{2}
$$
Here $S_iX\equiv X^3$. This choice of quadratic direction is
useful because the limiting projective base points include both
$X$ and $X^2$, and can include a third point when $2h=uv$.

If $q_i(z_i)$ stays bounded and $\|z_i\|\to\infty$, pass
to a limit of $z_i/\|z_i\|$. It is a nonzero root of the
limiting $q$, hence its first entry vanishes and its last
two entries are not both zero since $h\ne0$.
The second and third entries of (2) now imply
$$
       |a_i|=O(1/\|z_i\|),\qquad
       q_i(z_i)-\widetilde q_i(z_i)\longrightarrow0 .              \tag{3}
$$
Indeed the pair $(c_i,d_{1i})+b_i(\omega_{i2},\omega_{i3})$
has norm bounded below by a positive multiple of $\|z_i\|$.
Every finite limit of these escaping squares therefore has first
entry zero and satisfies both homogeneous cubic identities
$R_1=R_2=0$ of ONE-DIRECTION §2. To see this, apply those
identities exactly to $\widetilde q_i$ using $u_i,v_i,h_i$
and take the limit. No base-point resultant or extra numerical
guard is required.

## 3. Nearby planes have at most one product line

Use any sequence of two-planes in $V_i^2/V_i$ tending to
$\langle A,G\rangle\bmod V$, with convergent representatives
$$
  A_i=T_i^2+T_iP_i+M_i,\qquad G_i=T_iR_i+N_i .
$$
Here $P_i,R_i\in U_i^+$, and $M_i,N_i$ are on the displayed
six-coordinate basis. This normalization just uses the nonzero
leading coefficient of $A$ on $T^2$. At the limit $R_H=1$.
Write
$$
        K_i(\ell)=q_i(P_i+\ell R_i)-4(M_i+\ell N_i)
$$
and $K$ for its limit. A product representing a finite line
$A_i+\ell G_i$ is equivalent to $q_i(z)=K_i(\ell)$.
Indeed normalize both operands to have coefficient one on $T_i$
and use their sum and difference. This uses only the independent
columns of §2, even if the original program has higher degrees.

The certified identities of ONE-DIRECTION say
$R_j(K(\ell))=\ell f_j(\ell)$ for two coprime quartics
$f_1,f_2$ of degree four, and $p(0)>0,\Delta(0)\ne0$,
where $p,\Delta$ are the first square entry and separating
linear form of that note. These properties persist in the
restored dilation coordinates by invertible scaling.

* For a bounded sequence of finite lines, every limit of the
positions is zero. This follows from the two cubic identities
for bounded differences or from (3) for unbounded differences.
The latter are then impossible since $p(0)>0$. The square
$K(0)$ has only the two opposite input differences by
$p(0)>0,\Delta(0)\ne0$. The differential $dq$ has rank
four there, since the local inverse on the image reads the
first coefficient by a signed square root, the last two by
linear division and the quartic coordinate by $aN/\Delta$ (with $a$ the signed first coordinate)
in the notation of ONE-DIRECTION. Also $K'(0)$ is outside
the image of this differential. In fact at least one
$f_j(0)\ne0$ and $R_j\circ q=0$. Hence the differential
of $q(z)-K(\ell)$ has rank five in $z,\ell$.
Choose five rows of nonzero determinant. Their implicit
uniqueness, with all coefficients treated as parameters,
proves local uniqueness of the solution up to opposite sign.

* A product representing $G_i$ itself must have one operand
in $U_i$. Thus $N_i\in\mu_i(R_i,U_i^+)$.
At the limit $dq_R=2\mu(R,-)$ has rank four. Indeed
$q(R)$ has first coordinate one and $\Delta(q(R))\ne0$.
If the latter vanished then also $N,W$ of ONE-DIRECTION
would vanish at $q(R)$, so the gradient of
$R_1=pN^2-W\Delta$ there would vanish. Homogeneity would
kill the degree-five term in $R_1(K(\ell))$, contrary to
the certified degree of $f_1$. Consequently the image
subspaces converge. But $N\notin\mu(R,U^+)$ by the
degree-five exclusion in ONE-DIRECTION §3.

* For nonzero finite positions tending to infinity put
$x_i=1/\ell_i$, and rescale the differences by $x_i$.
Their equations become
$$
 q_i(z_i)=q_i(R_i+x_iP_i)-4x_i(N_i+x_iM_i).
$$
The rescaled $z_i$ stay bounded by (3), since $q(R)$
has first coordinate one. Their only limits are $\pm R$
as just proved. Choose signs tending to $R$. The injective
differential near $R$, using a fixed four-row minor and the
inverse function theorem with varying coefficients, gives
$z_i-R_i=O(x_i)$. Subtract $q_i(R_i)$, divide by $x_i$
and pass to a subsequence. This gives
$dq_R(w)=dq_R(P)-4N$, again impossible.

All claims combine to prove that every such converging sequence
of planes has at most one product line for all sufficiently
large indices. Otherwise select two distinct lines at each bad
index. Both must approach the unique finite point and hence
coincide by the local uniqueness.

## 4. Why arbitrary successive gates cannot change this test

Let $\mathscr S_i$ be the full six-product spaces assumed
in §1. Any limit of the fifth spaces modulo $V_i$ is a line
in $\langle A,G\rangle\bmod V$. It is supplied by an actual
product, so the preceding compactness argument forces the line
to approach $A$ modulo $V$. To apply §3 initially to just
this one line, one may adjoin any complementary convergent
line in $V_i^2/V_i$ with the appropriate limit. This makes
no assertion about the sixth gate.

Choose a representative $A_i$ in the fifth space tending
to $A$. The square of that space is the direct sum
$$
       V_i^2\ \oplus\ A_i V_i^+\ \oplus\ \langle A_i^2\rangle,
       \qquad V_i^+=\langle T_i,H_i,L_i,S_i,X\rangle .
$$
Indeed the new pivot degrees in the limit are $25,26,28,32,36,48$,
all above the old 24. Thus the projection onto $V_i^2$
along the other factors is continuous on these varying spaces.
It tends to the identity on the limiting $W\subset V^2$.
Accordingly its restriction to $\mathscr S_i$ has rank eight
for large $i$, and the projected spaces still tend to $W$.
The fifth product lies in $V_i^2$, so is unchanged. The
projection of a sixth product $(aA_i+f_i)(bA_i+g_i)$,
with $f_i,g_i\in V_i$, lies in $f_i g_i+\mathbb R A_i$.
Hence the projected space modulo $V_i$ contains two distinct
actual product lines from $V_i$. This contradicts §3.

The compactness conclusion concerns an entire unit sphere with
one fixed readout space. It does not yield a lower bound on
the cost or approximation error of any one member of that sphere.
