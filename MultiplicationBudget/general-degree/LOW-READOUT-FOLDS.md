# Two real folds while all coefficients from degree seven up stay fixed

Keep the notation of [the readout fold criterion](REFLECTION-COMPENSATION.md) §§1 and 3. There is a
nonempty **Euclidean open** set of real boundary data for each
$j=1,2,4$ on which another readout direction gives two simple real
folds. The corresponding target lines change only coefficients 3, 5
and 6 modulo $E$. At each fold there is an open half-interval of
compensation with a different canonical octic. The open set here is
not asserted to contain every Zariski general real choice.

### A fixed coordinate direction

Write $Q=[M/D]_+$ and $R=M-DQ$ using monic polynomial division.
Explicitly
$$
 Q=X^4+(m_{10}-A)X^2+(m_9-B)X+
          m_8-C-A(m_{10}-A).
$$
The displayed constraint on $M_7$ makes $R_7=0$ identically.
Consequently $R\bmod E$ belongs to
$U_0=\langle X^3,X^5,X^6\rangle$. Make the triangular source
change
$$
                 \widetilde V=V+\beta Q .
$$
It is global polynomial with polynomial inverse and determinant
one. The readout becomes $D\widetilde V+\beta R$. Vary **only**
$\beta$ in these new coordinates, writing $\beta=\beta_0+s$.
This is a fixed coordinate direction on the whole transformed
parameter space. In the old coordinates the increment is
$(\delta V,\delta\beta)=(-Q,1)$, evaluated at the given shape
and constant along that line. The target increment is exactly
$sR\bmod E$ for every $s$, not only at a reference point.
The four discarded readout coefficients may be adjusted freely
to keep the same assertion on the actual centered polynomial.
This gives a line with all other coefficients fixed. In uncentered
coordinates a fixed translation preserves the bound of degree six
on its direction.

The transformed Jacobian is an affine pencil in $s$ with varying
part in $U_0$. Its constant $\beta$-column is $R\bmod E$.
At a nonzero determinant this column cannot vanish. Thus the
degree of $\Delta$ is at most two. If the column vanishes the
determinant is identically zero, and the bound remains valid.
The adjugate entries in these coordinates have degree at most
three and the scalar $T$ has degree at most ten.

One can use the original source coordinates for all three test
polynomials $\Delta,U,T$. Indeed let $\Psi$ denote the inverse
source change and $B_0=d\Psi$. Then
$J_{\rm new}=J_{\rm old}B_0$ and
$\operatorname{adj}(J_{\rm new})=B_0^{-1}\operatorname{adj}(J_{\rm old})$.
The coordinate $t$ is unchanged, so the covector $\nu$ and the
scalar $U$ are unchanged, and $u_{\rm new}=B_0^{-1}u_{\rm old}$.
The extra term in the second derivative paired with $\nu$ is
$$
 \nu J_{\rm old}d^2\Psi[u_{\rm new},u_{\rm new}]
       =\Delta\,e_t^{\mathsf T}d^2\Psi[u_{\rm new},u_{\rm new}]=0.
$$
These are identities, including at singular points. In particular
the degree bound ten for $T$ also holds when it is computed in
the original coordinates along the corresponding line.

### Exact witnesses

Use the original 27-entry integer sample in REFLECTION-COMPENSATION
§3 with $\rho=5$ and $\beta_0=5$. Thus $(v_4,v_2,\rho,v_0,\beta)$
changes by $s(-1,1,-5,-1,1)$ in the original coordinates. For
$j=1,2$ the target direction in slots $(3,5,6)$ is $(-15,1,7)$,
and for $j=4$ it is $(-3,-11,7)$. The guard values $(h,\sigma)$
are respectively $(-12,-31)$ and $(-24,-79)$ and $x=2$.
For example $W=w_1X+w_2X^2+w_4X^4$ is obtained by solving
$\pi(LW)=-\pi(R)$ in SHARED-PREFIX notation. The triples
$(w_1,w_2,w_4)$ are $(-355,63,49)/12$ and $(-79,-21,49)/24$.
The coefficient $\sigma$ equals
$-4w_1+12w_2-(42+\chi)w_4$ at these data.

Writing $\Delta(s)=g(a+bs+cs^2)$ gives the following exact integers.

| $j$ | $g$ | $a$ | $b$ | $c$ |
| --- | ---: | ---: | ---: | ---: |
| 1 | 24576 | -18332203873482133751223 | -33660097041753416150 | -4635086254398015 |
| 2 | 49152 | 17725584101615144888593 | -54390420200826927547 | 10064431358680740 |
| 4 | 147456 | -1005659824695631 | 65536035217992 | 139159575831 |

[rational_fold.py](rational_fold.py) checks both readout directions over the rationals, including all six gcd tests. See the [replay](rational-fold-replay.txt). The quadratic coefficients can also be reproduced by taking the determinant at
$s=0,1,-1$ over the rationals. For each source coordinate use
the original polynomial formula $\Phi$ and the exact derivative
$$
 \partial_i\Phi(\theta)=
 \sum_{\ell=1}^{9}(-1)^{\ell+1}\binom9\ell
          \frac{\Phi(\theta+\ell e_i)-\Phi(\theta)}{\ell}.
$$
The degree bound nine is for the original coordinates.
In all three rows $b^2>4ac$ and $c\ne0$.

The modular calculation with the same target coordinate $Y_3$
gives the following coefficients in ascending order modulo 101.
The last two columns are remainders modulo $\Delta$.

| $j$ | $\Delta$ | $U\bmod\Delta$ | $T\bmod\Delta$ |
| --- | --- | --- | --- |
| 1 | 20,80,9 | 74,74 | 95,36 |
| 2 | 54,36,98 | 20,76 | 79,40 |
| 4 | 91,19,6 | 23,71 | 60,68 |

For this table use the original Jacobians at the sample and at
the sample plus the indicated five-coordinate increment. Form the
affine pencil in $s$ and use the original second directional
coefficient at the **moving** sample. Interpolation at eleven
nonsingular values suffices by the transformed bounds above.
Each row gives $\gcd(\Delta,\Delta'UT)=1$ over the prime field,
so also over the rationals. Since the leading coefficients,
the strictly positive discriminants and all guards persist on
a real neighborhood, both roots are ordinary real folds on that
neighborhood. The proof of REFLECTION-COMPENSATION §1 applies
at either root without any parity assumption once a simple
real root is known.

### What this implies in target space

Take a boundary point strictly inside one of the resulting
half-intervals, sufficiently near its fold. The two local inverse
charts are regular there. One has $t=0$ and the other has $t'>0$.
Their octics differ by the identity $K(Y,H)=t x^2$.
Shrink their common target neighborhood so the two octics remain
distinct and the second branch stays positive. Both sides of the
first branch occur in that neighborhood by local invertibility.
After removing the proper algebraic exceptions of [the space sign theorem](SPACE-DESCENT.md) §3,
the $t>0$ side gives two distinct real C spaces. On the $t<0$
side the first product pair is complex conjugate with purely
imaginary half-difference and gives a real space with intrinsic
negative sign, while the second space has a real realization.
The layer test makes the negative space impossible for every
real ordering. Thus both kinds of coexistence occur on nonempty
open target sets. This does not assert compensation on the whole
line or real density for the union of histories.
