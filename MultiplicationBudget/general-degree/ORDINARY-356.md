# Three unrestricted low coefficients and ordinary planes at 32 and 44

Work separately with six real nonscalar products at $n=32$ and
seven at $n=44$. Let $\mathcal R$ denote the real degree-$n$ outputs
having a smooth local section of the program map. Put
$E=\langle1,X,X^2,X^4\rangle$ and $I=\{3,5,6\}$. Use the centered
monic slice and ordinary coefficients throughout.

## 1. A three-dimensional family of regular programs

For **every** nonzero real triple $(a,b,c)$ and arbitrary $e\in E$,
$$
                   X^n+aX^3+bX^5+cX^6+e\in\mathcal R .
$$
In particular every affine plane in these three coordinates avoiding
the origin consists entirely of regular outputs. This extends
[the two-coordinate result](ORDINARY-35.md). More generally, for a
constant $C$ depending only on the budget, a miss of $\mathcal R$
must satisfy
$$
    \boxed{\displaystyle
        \max_{i\in I}|Y_i|^{1/(n-i)}\le
            C\max_{7\le j\le n-2}|Y_j|^{1/(n-j)} .}               \tag{1}
$$
Both claims follow from strict inverses on the entire surface
$\max(|a|,|b|,|c|)=1$, proved in §3. Indeed for a nonzero low
triple let $M$ be the maximum on the left of (1). Replace $Y$
by $M^{-n}Y(MX)$, discard $E$, and keep this dilation fixed at
the target for the local inverse. The normalized triple is on
the cube surface. The other active coefficients are uniformly
small if the right-hand maximum before the constant is small
compared to $M$. Compactness of the surface gives a uniform open
neighborhood of regularity. All scales and four free readouts
can then be restored. If the low triple vanishes, (1) is automatic.

## 2. Arbitrary planes, line estimates and volume

Let $P$ vary over a fixed bounded set in $\Pi_{n-2}$ and take
$r\to0$. Consider
$$
  Y=X^n+rP+\sum_{i\in I}\lambda_i X^i+e .
$$
Whenever this target is outside $\mathcal R$, necessarily
$$
 \begin{aligned}
 |\lambda_3+rP_3|&\lesssim |r|^{1+4/(n-7)},\\
 |\lambda_5+rP_5|&\lesssim |r|^{1+2/(n-7)},\\
 |\lambda_6+rP_6|&\lesssim |r|^{1+1/(n-7)} .
 \end{aligned}                                                     \tag{2}
$$
This follows from (1), whose right side is $O(|r|^{1/(n-7)})$
**independently of all three $\lambda_i$**. Thus the possible
exceptional set in the affine three-space of low coefficients
lies in an explicit shrinking box up to fixed constants.

In particular for any linear subspace $V\subset\mathbb R^3$
and any $P$ with $(P_3,P_5,P_6)\notin V$, there is a neighborhood
of $P$ and a uniform $r_0>0$ such that the entire affine family
with $\lambda\in V$ is regular for $0<|r|<r_0$. Otherwise divide
(2) by $|r|$ and use the positive distance to $V$ on a sufficiently
small direction neighborhood. This includes two unbounded
coefficients at once, with no restriction on the other layers.

In a fixed full-dimensional coefficient box with positive volume
the following are upper bounds on the fraction of bases $P$
with at least one failure in the indicated family. The same bounds
hold in balls. For a coordinate subspace take the product of the
widths from (2) for the fixed entries. No integration in the
unbounded coefficients is needed.

| entries allowed to vary without bound | fraction at six | fraction at seven |
|---|---:|---:|
| none | $O(r^{7/25})$ | $O(r^{7/37})$ |
| 3 | $O(r^{3/25})$ | $O(r^{3/37})$ |
| 3, 5 | $O(r^{1/25})$ | $O(r^{1/37})$ |
| 3, 6 | $O(r^{2/25})$ | $O(r^{2/37})$ |
| 5, 6 | $O(r^{4/25})$ | $O(r^{4/37})$ |

The first row is a density estimate at $X^n+E$. It carries over
to full coefficient space by smooth leading normalization and
centering translation with bounded local Jacobians. The two
extra coordinates each contribute $O(r)$ to the volume in a
radius-$r$ ball. This is a statement in ordinary coefficients.
The constant in (1) is uniform for the stated slice.

**Moving quartics.** Let $Q=X^4+a_2X^2+a_1X+a_0$ and
$\tau=\max(|a_2|^{1/2},|a_1|^{1/3},|a_0|^{1/4})$.
Replace $X^n$ in §2 by $Q^{n/4}$. On any failure,
$$
       |\lambda_i+rP_i|\lesssim
       \tau^{n-i}+|r|^{(n-i)/(n-7)},\qquad i\in I .                \tag{3}
$$
Indeed $[X^j]Q^{n/4}=O(\tau^{n-j})$ for $j<n$ by the weighted
expansion. Use (1) and subtract the low coefficients of the power.
Thus all the preceding exponents are uniform on the shrinking
family $\tau=O(|r|^{1/(n-7)})$. The full affine-plane assertion
for a fixed transverse direction remains valid even for
$\tau=o(|r|^{1/(n-6)})$, since the right sides of (3) are then
$o(|r|)$.

## 3. Ordinary products and a closed cube surface

Use the charts of [QUARTIC-POWERS-67](QUARTIC-POWERS-67.md).
Here $U=X$, $Z=X^4$, so $U^4=Z$ **exactly**. Multiplication
is ordinary convolution. Put $s=3$ at six and $s=4$ at seven.
To allow the three high entries $D_2,D_3,D_5$ at drops $2,3,5$
to vary, set
$$
 \begin{gathered}
 d=(D_2-sh)/(s-1),\quad e'=(D_3-sv)/(s-1),\quad
 w=hv+(D_5+(s-1)de'-D_2D_3)/s,\\
 H=Z^2+(hU^2+vU)Z+wU^3,\\
 T=Z^3+((h+d)U^2+(v+e')U)Z^2+
       ((w+he'+vd)U^3+b_1U^2+j_1U)Z+k_1U^3 .
 \end{gathered}
$$
The first two products give $U^2,Z$. Put
$\alpha=(h+1)/2$, $\beta=(h-1)/2$.
The third product
$$
  (Z+\alpha U^2+(\alpha v-w)U)(Z+\beta U^2+(w-\beta v)U)
$$
equals $H$ modulo $E$. For the fourth put
$$
 \begin{gathered}
 g=w-he'-vd+2de',\qquad
 b_0=b_1-ve'+h^2d,\qquad j_0=j_1-wd+hdv,\\
 R_0=(e'b_0+dj_0-hdw-k_1)/g .
 \end{gathered}
$$
Then
$$
 T\equiv (H+R_0Z+(b_0+(h-d)R_0)U^2+(j_0+(v-e')R_0)U)
         (Z+dU^2+e'U)-(R_0+hd)H\pmod E .
$$
At $D_2=D_3=D_5=0$, the actual coefficients of $U^3$ in $H$
and of $ZU^3$ in $T$ are $(2s-1)hv/(s-1)$ and $-hv/(s-1)$.
The denominator is $10hv$ or $77hv/9$ respectively.

For six products the last expression is
$$
         K(M^2-R^2+\beta_0)+V(M+R).
$$
Here $K\in H+E$, $M\in T+\langle H,E\rangle$,
$R\in\langle H,E\rangle$, $V\in E$.
Form $K(M-R)$, add $V$, multiply by $M+R$, then add $\beta_0K$.
For seven use $M\in T+\langle H,E\rangle$,
$R\in H+E$ and $P,Q\in\langle H,E\rangle$. Form both products
$$
   (M-P\pm\sqrt\kappa(R-Q))(M+P\pm\sqrt\kappa(R+Q)).
$$
Their half-sum is $M^2-P^2+\kappa(R^2-Q^2)$, and their
difference divided by $4\sqrt\kappa$ gives $MR-PQ$.
The last product multiplies the half-sum, plus a multiple of
this latter expression and an old readout, by the latter
expression plus an old readout. Final readout uses $T,H,E$.
The zero coordinates and variable order are as in the cited charts.
All required signs of $\kappa$ are checked strictly.

For both endings the top drops $2,3,5$ come from $HT^{s-1}$:
the corrections begin at drop four and have zero contribution
at drop five. Expanding gives $sh+(s-1)d$, $sv+(s-1)e'$ and
$s(w-hv)-(s-1)de'+D_2D_3$, as prescribed. Thus a nonsingular
inverse in the remaining $n-8$ active rows at zero upper entries
gives a local section in all active rows. Restoring the four free
readouts finishes the centered slice, then scaling and translation
give the full local inverse.

For the closed cover, reflection sends $(a,b,c)$ to $(-a,-b,c)$.
It suffices to cover $a=1$, $b=1$ with both remaining coordinates
running from $-1$ to $1$, and $c=\pm1$ with $0\le a\le1$ and
$-1\le b\le1$. This includes the entire axes of both signs.
The data at [32](ordinary356-32.txt) and [44](ordinary356-44.txt)
give each square as a signed fixed index, the two lower endpoints
in order of increasing remaining index, its side length, then
$n-7$ integers proposing a local inverse. Grid units are
$2^{-16}$ for the geometry and $2^{-47}$ for the seeds. The
unused seed with zero-based index five is zero. The geometric
tests cover every closed face, including all shared edges.

## 4. Integer proof and reproduction

The [wide integer driver](ordinary356_native.py) checks containment,
area and disjoint interiors independently on the four indicated
rectangles. A finite closed union missing any boundary point would
miss a relative neighborhood of positive area. On each square it
checks the strict inclusion of
[QFACE-CERTIFICATE](QFACE-CERTIFICATE.md), using the two varying
entries of the target as affine parameters. The [equations](ordinary356.cpp)
use ordinary convolution and an explicit transposed derivative.
The macro for the wider backend selects the arithmetic, the two
affine parameters and the unused coordinate at index five. The
product function uses ordinary powers throughout. In particular
$U^4=Z$, and no shift by one is added to either cubic prefix slot.

The unit $2^{-96}$ and signed 128-bit entries with signed 256-bit
accumulators are as in [the wide mode](NIL-GRADES-CHECK.md).
A checked entry or series has magnitude at most $2^{121}$ before
rescaling, giving an absolute product bound $2^{242}$. The bound
also applies to every summand of the product rule on triples.
Accumulated series are checked at each addition. The proposal
and corrected inverse row sums have bounds $2^{123},2^{124}$.
Consequently the matrix and error calculations use the same
bounds as in that mode. Here each guard is a coordinate, so only
its absolute constant (signed at $\kappa$), its series variation
and its error radius enter. All checks enable traps for signed
overflow and undefined behavior. Ball inversion is used only to
propose an integer matrix.

| degree | fixed index | squares | inclusion ratio at most | guard at least |
|---|---:|---:|---:|---:|
| 32 | 3 | 97 | 0.996924670 | 0.059410125 |
| 32 | 5 | 133 | 0.996354677 | 0.011183093 |
| 32 | 6 | 35 | 0.988107699 | 0.013225122 |
| 32 | −6 | 47 | 0.998542496 | 0.044558046 |
| 44 | 3 | 499 | 0.999797561 | 0.000603218 |
| 44 | 5 | 328 | 0.999976820 | 0.000341483 |
| 44 | 6 | 143 | 0.999772572 | 0.002541652 |
| 44 | −6 | 260 | 0.999996568 | 0.000084312 |

The final column bounds the magnitudes of $h,v$, together with
the positive parameter $\kappa$ at seven. The two
[32](ordinary356-native32-replay.txt) and
[44](ordinary356-native44-replay.txt) transcripts record the
complete wide-integer proof.

There is also a [Python verifier](ordinary356.py) using arbitrary
precision integers on the $2^{-128}$ grid. It sweeps vertical
strips for coverage, makes one center update before predicting,
and collects powers in the quartic basis with $U^4=Z$ before
testing strict inclusion. The two implementations read the
same dyadic seeds and can choose different predictors and radii.
Neither needs the numerical search that proposed the seeds.
The arbitrary-precision replays at [32](ordinary356-32-replay.txt)
and [44](ordinary356-44-replay.txt) pass on the same 312 and
1,230 squares, with maximum ratios at most 0.998187992 and
0.999887067 respectively. For the additional
[ordinary polynomial checks](ordinary356_physical.py) and
[the improved slice bounds](ORDINARY-356-SLICES.md), see the
latter note.

Use Python 3.12 and python-flint 0.9, with assertions enabled.
The first two commands require Clang with signed 256-bit integer
support. The variable `QFACE_CXX` can specify its path.

~~~text
python -B ordinary356_native.py 32
python -B ordinary356_native.py 44
python -B ordinary356.py 32 --jobs 3
python -B ordinary356.py 44 --jobs 3
~~~
