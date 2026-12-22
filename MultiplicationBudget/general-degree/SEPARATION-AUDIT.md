# Separation audit and full differential of the prescribed outputs

This uses [RESIDUE-FIVE](RESIDUE-FIVE.md) and [RESIDUE-SEPARATION](RESIDUE-SEPARATION.md), with the large
divisor branch of RESIDUE-FIVE. The assertions below require
no genericity of the target.

The coefficient formulas are consistent with the original operand
order. In particular when retaining all five prescribed errors,
$E_{15}=M_5+C_{18}M_3$ and the two lower rows include
$(C_{17}M_3,C_{18}M_5+C_{16}M_3)$ besides the stated terms.
This is obtained by multiplying $C$ by its three initial
remaining negative entries, using $C_{19}=0$. The terms multiplied
by these bounded coefficients do not affect the first derivative
of the scaled equations at $1/s=0$.

Take the derivative with respect to the second quartic coordinate
$b_L$ at fixed other data. The differentiated Laurent formulas are
$\dot C=-(D+sA)L/J$ and
$\dot J=(D+sA)L/C-P\dot C/C^2$. The terms at caps twelve
and minus four are those displayed in RESIDUE-SEPARATION (4).
In the divided square pair, the direct derivative of the
coefficient of $1/s$ before division equals
$$
 -2(i-(2c-a)k)-2(i-ak)+4(i-ak)=4(c-a)k .
$$
Here the four comes from the polarization of $AB$. Division is
analytic at $c=a$, since the full square equality holds there for
the half-difference $A-B/s$ for every $s$ on the chosen root.
In the equations for $M_2,M_3,M_6,M_7$ the direct derivative
needed in the first pair vanishes after pairing with $l$, and
that of the second pair is $2x_3\,l\cdot k$. One way to check
the power extraction is to use weight $4+i-4a$ in
$[s^a]J_{-i}$, with an additional 8 or 20 when multiplying by
$S$ or $C_-$. The checker [residue_separation.py](residue_separation.py) uses precisely
these offsets and differentiates the symbolic coefficient in
the variable called b in [residue_five.py](residue_five.py), which is the quartic
coefficient of the second shift. Re-running both scripts together
verified all assertions.

At the limiting solution the only zeroth-order dependence on the
free $b_L$ is through $b_L+\omega$ in the remaining readout.
The square equations and quotient equations do not contain
$\omega$. Thus their first corrections differentiated in $b_L$
use their ordinary limiting differential with no additional
term from $\omega$. In the notation of RESIDUE-SEPARATION the
two $l$ projections give $c^\sharp-c_*^\sharp=1$ and
$g^\sharp=1$, so $(c-a)^\sharp=2$. The determinant factors
$x_3,l\cdot k$ used here are nonzero at the limiting point by
the specified head choices. The zero-order solution works for
all finite $b_L$, and its first correction is the unique
linearized solve. In particular at $1/s=0$ the extended function
$s\ell$ runs over the real line with derivative $-2$. Thus every
fixed nonzero value lifts from that limit, at both signs of the
large finite scale. The two products are distinct on the actual
solution. This applies also at the monomial and at every exceptional
choice of the fixed upper coefficients, with the size threshold
locally uniform.

## A stronger differential statement

Let $z_{\rm prog}$ denote the ordinary 55 coordinates used for
history 39 with ordered product factors, with actual upper output
$N'$ and actual divisor $D$. Allow $U$ in the twelve-dimensional
space $\mathcal T$ of [RESIDUE-PAIR](RESIDUE-PAIR.md), and put $N=N'+DU$. Use the
extension of the angular coordinate $\alpha$ obtained by writing
$m=\alpha(U_0,-V_1)+\lambda_0 b$ with a fixed complementary
vector $b$ satisfying $l\cdot b\ne0$ locally, where
$U_0=u-2d,V_1=v-2e$. The letter $U_0$ here denotes a scalar,
unrelated to the defect polynomial.

At the separated solutions the following 67 entries are local
analytic coordinates on the 67 variables $(z_{\rm prog},U)$:
$$
        N,\qquad U_{17,16,15,14,13},\qquad
         s\ell,\qquad d,e,j,\alpha,p,s .
$$
This holds for every fixed monic centered $N$ and every fixed
five-row prescription, at either divisor sign and either sign
of $s$, for sufficiently large consecutive choices of $p,|s|$.
To see this keep the six remaining free coordinates used in
RESIDUE-FIVE §5. Recover $s$ from the first shift, $\ell$ from
row twenty of the difference of the products,
$j=D_8-H_4-ud$ and $p=([D-H(L+j)]_1)^{1/11}>0$.
The prescribed $N,D$ determine $m$ and the indicated $\alpha$.
All entries are analytic near a given separated solution.
The ordinary coordinates retain the two marked products at
their actual distinct positions, and the old quotient correction
is a reversible triangular readout change. RESIDUE-SEPARATION
gives a local analytic right inverse for this entire list,
including the six free entries, by the last scalar implicit solve.
Differentiating gives a right inverse of a square matrix, hence
invertibility. In particular the first 61 entries are a submersion
without a genericity exception.

This conclusion concerns the augmented coefficient map. It does
not assert invertibility of the ordinary upper Jacobian with all
twelve defects fixed, nor prescribe all seven remaining entries
of the realized defect at every exceptional target.
