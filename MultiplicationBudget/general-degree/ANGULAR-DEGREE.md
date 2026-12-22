# Orientation of the projective line at drops two and five

Use the polynomial maps of [THIRD-DROP](THIRD-DROP.md) and [THIRD-DROP-32](THIRD-DROP-32.md). Fix
$\beta=Y_{n-3}\ne0$, write $A=Y_{n-2}$ and $\gamma=Y_{n-5}$, and
freeze every other centered monic coefficient. Suppress the four
free readouts at 32. At 44 and 56 keep all centered monic entries.
The result below concerns a compact continuation in these normalized
coordinates. It does not require the original program coefficients
to be bounded, nor does it identify a local degree with the full
number of inverses.

## 1. Signed scaling

Assign to any coordinate of ordinary weight $w$ the integer
$$
        d(w) = \begin{cases} w/2 & w\ {\rm even},\\
                             (w-3)/2 & w\ {\rm odd}.
               \end{cases}
$$
Write $D_r$ for diagonal multiplication by $r^{d(w)}$ and let
$S=D_{-1}$ on the input or output list as appropriate. In the
notation of THIRD-DROP §1, for every $r\ne0$ one has
$$
             G_{r^3}(D_r x)=D_r F(x),\qquad
             G_\omega(Sx)=S G_{-\omega}(x).                       \tag{1}
$$
Indeed an output monomial with $k$ odd factors has exponent
$\sum d_i=d_{\rm out}-3\lfloor k/2\rfloor$, and its multiplier
in $G_\omega$ is $\omega^{\lfloor k/2\rfloor}$. Thus signed
$r$ gives real programs wherever the usual guards permit.
In particular $\kappa$ has $d=4$, so its positivity is preserved.
At 32 the half-difference coefficient $q$ of A has $d=2$.

As $|r|\to0$, write $(A,\gamma)=(u,v)/r$ with $u^2+v^2=1$.
Every frozen row other than the third drop has positive exponent.
The angular equations are therefore
$$
              G_0(x)=u e_{n-2}+\beta e_{n-3}+v e_{n-5}.             \tag{2}
$$
The source coordinates here are the scaled ones. The equivalence of
$(u,v,r)$ and $(-u,-v,-r)$ glues the inputs by $S_{\rm in}$, the
rows by $S_{\rm out}$. This describes the normal coordinate of
the projective line at infinity in the affine $(A,\gamma)$ plane.
It uses only the even output and the first odd variation.

There is a genuine local real section of the scaled graph around
$[u:v]=[0:1]$. To see this, start at the regular third-drop profile
$e_{n-5}+a e_{n-3}$. The odd variation is linear in the odd inputs.
Multiply these inputs by $\beta/a$, then apply $D_{a/\beta}$ to the
inputs at $\omega=0$. This gives the right side of (2) at $(0,1)$.
The two operations preserve rank. The implicit function theorem
applies to (1) near $r=0$. At fixed bounded $A$ one may similarly
use $r=1/\gamma$, giving a meromorphic inverse at $\gamma=\infty$
after undoing the scaling. In particular a pole in one coordinate
does not preclude full rank of the scaled graph.

## 2. The orientation computation

Let $\mathcal E,\mathcal F$ be the two real vector bundles on
$S^1/\{\pm1\}=\mathbb{RP}^1$ with these transition matrices. Each
coordinate is trivial or is a Möbius line, according to $d\bmod2$.
Write $b$ for the generator of $H^1(\mathbb{RP}^1;\mathbb F_2)$.
Then
$$
 w_1(\mathcal E)+w_1(\mathcal F)=\nu b,\qquad
                   \nu=\sum_{\rm out}d-\sum_{\rm in}d\bmod2.
$$
Here are the counts, before any quotient by labels.

| chart | numbers of odd $d$ in, out | sum in | sum out | difference |
| --- | --- | ---: | ---: | ---: |
| 32 A | 10,14 | 108 | 182 | 74 |
| 32 B | 9,14 | 111 | 182 | 71 |
| 32 C | 9,14 | 119 | 182 | 63 |
| 44 | 12,21 | 280 | 463 | 183 |
| 56 history 39 | 14,27 | 466 | 757 | 291 |

At 32 the weights are printed in THIRD-DROP-32, and the output
weights are $2,\ldots,27,29$. At 44 the input lists, up to order,
are
$$
\begin{gathered}
(2,2,6,3,5,3,7,9),\\
(4,8,10,11),(4,6,7),(4,8,10,11),(0,4,6,7),8,\\
(4,12,16,20,22,24,23), (8,12,16,18,20,19),\\
(32,36,40,42,44,43).
\end{gathered}
$$
At 56 append $(4,8,10,12,11)$ and $(32,36,48,52,54,56,55)$.
The output weights are $2,\ldots,n$ in both cases.

For $\nu=1$ this gives three obstructions.

* An everywhere regular continuous section of (2) on the projective
  line is impossible. Its vertical differential would be an
  isomorphism $\mathcal E\simeq\mathcal F$. Equivalently the
  determinant at a lifted endpoint after one turn has the opposite
  sign from its initial value.
* Any compact group of solutions isolated in this bundle along the
  entire circle has zero total signed degree on each fiber. More
  precisely take a relatively compact open neighborhood in the total
  space avoiding zeros on its boundary. On the lifted half-turn the
  ordinary degree is constant by homotopy invariance and excision,
  but the endpoint changes sign in the two coordinate frames. It
  therefore vanishes. In particular the mod-two count of the isolated
  group at a regular fiber is even. This argument does not require
  the group to be pointwise regular.
* Suppose the equation is transverse **in total space**, allowing
  critical points of the projection to the angular variable. Each
  compact connected component $C$ of the resulting smooth zero
  set is a circle. For the projection $\pi:C\to\mathbb{RP}^1$,
  the tangent exact sequence gives
  $$
            w_1(TC)=\pi^*(w_1(\mathcal E)+w_1(\mathcal F)).
  $$
  The angular tangent bundle is trivial. Since $C$ is orientable,
  its winding is even, including in the presence of ordinary folds.
  In this transverse case no continuous section into the component
  exists, even if individual vertical derivatives are allowed to
  vanish. A section would give a right inverse on $H_1$.

These statements refer to the ordinary normalized chart or its
specified free quotients. They do not exclude a component with
even nonzero winding on the projective line, or a single oriented
turn on the *double cover*. They do not assert a zero signed count
for noncompact families whose branches leave the chosen chart.

## 3. Labels and guards

In C the exchange of the two inputs negates the four coordinates
of the difference $U$, so preserves orientation. In B there is no
corresponding exchange. At 44 and 56 the two half-differences at
the two positions have four coordinates each. Each within-position
exchange negates four coordinates in the local pair coordinates
$N\pm\sqrt\kappa K$ and preserves orientation. The changes commute
with the signed action at the seam, since $N$ and $K$ have
corresponding weights differing by four and $\sqrt\kappa$ is
unchanged. The position order is already fixed by the positive
square root of $\kappa$. Thus the same orientation arguments
apply after these label changes on the free locus. No regular
vertical point can be a fixed point of a nontrivial label
reflection, since the derivative would kill its negative
eigenspace. For small isolated groups on a free quotient, use
the ordinary fiber degree on the orientable quotient fibers.

In A the exchange of final factors negates exactly five
coordinates $q,j,n_4,n_2,n_1$ and **reverses** orientation.
On the ordered chart there is no sign obstruction from the
table. On the free quotient, for a loop whose projection winds
$m$ times, let $\varepsilon$ record whether the two labels are
exchanged on lifting the loop. The orientation character of the
input tangent relative to the row bundle is
$$
                         (-1)^{\nu m+\varepsilon}.
$$
This follows by multiplying the seam signs and the label signs
on the lifted path. In A it is exactly $(-1)^\varepsilon$.
A regular section or a transverse incidence circle therefore
cannot acquire an exchange. On the locus $q\ne0$ one may always
choose $q>0$ continuously since the seam preserves $q$.
Counting both ordered lifts makes their signs cancel even
locally. In particular a signed count in A must specify the
sheet or use a local orientation system.

In all five charts the fourth-gate triangular guard is an
additional obstruction for a *guarded* section. In the notation
of THIRD-DROP this is $\Delta$ or $h_p$. It has ordinary weight
five and every term has one odd input, so changes sign around
the seam. It is independent of the label changes just discussed.
A loop of odd winding cannot keep it nonzero. In A the same is
true of $h_L$. Their zeros can be allowed in the polynomial
extension for a closure argument: the nonzero guards form a
dense open subset of the ordinary parameter chart, and for
$\kappa>0$ all points there are approximated by actual guard-valid
ones. This last argument concerns the genuine coefficient map
after restoring nonzero signed scale. It is not a readback at
$\omega=0$ itself.

## 4. An additional restriction for A, without a nonvanishing assumption on q

Use the polynomial extension of A in J14 §2, writing the last output as
$$
                      Y=M^2-N^2+r_{12}T+r_8 H\bmod E,
 \qquad N=qT+jH+n_4X^4+n_2X^2+n_1 X .
$$
For first variations attach $\epsilon$ to each odd coefficient and
use $\epsilon^2=0$. The angular target is
$$
        X^{32}+uX^{30}+\epsilon(\beta X^{29}+v X^{27})\bmod E .
$$
The freedom in $E=\langle1,X,X^2,X^4\rangle$ does not affect
$R=[\epsilon X^{-1}]\sqrt Y$ for the monic Laurent square root.
If $q=0$, then $Y-M^2$ has degree at most 16 with zero coefficient
at 15, since $N$ has degree at most 8 with zero at 7. Also $M$ is
centered. It follows that $R=0$. The pullback of $R$ by the
angular chart is therefore a polynomial multiple of $q$.
Since the derivative of $R$ in the target row 15 is $1/2$, at
a vertically regular root with $q=0$ the second factor cannot vanish.

On this particular angular line the binomial expansion gives
$$
       R=\tfrac12\binom{-1/2}{6}u^6
                                  (v-\tfrac{13}{14}\beta u).     \tag{4}
$$
Indeed the coefficient of $\epsilon$ in the square root is, through
degree $-1$, that in
$\tfrac12(\beta X^{13}+vX^{11})(1+u/X^2)^{-1/2}$.

At $u=0$ no root with $q=0$ is vertically regular. Put
$S=X^{16}+\tfrac12\epsilon(\beta X^{13}+vX^{11})$, so that
$S^2=Y\bmod E$. Since $Y-M^2$ has degree at most 16, $M=S+c$
with scalar $c$. Scale $N$ by $t$ and $c,r_{12},r_8$ by $t^2$,
leaving the other coordinates fixed. This is allowed since $c$
is the free constant in $M$. The output is unchanged modulo $E$
because $E$ contains the constants. If $N$ is nonzero this gives
a nontrivial kernel on differentiation at $t=1$, and for $N=0$
a variation in $N$ already gives a kernel.

It follows that **any everywhere vertically regular A section**
on the projective line, even on the unlabelled polynomial extension,
has a lift with $q>0$ throughout. Indeed the labels cannot exchange
by §3, so choose a continuous ordering for the turn. The seam
preserves $q$. By (4) there is at most one parameter at which
$q$ could vanish, namely the simple zero $v=13\beta u/14$.
Such a zero would reverse the sign of $q$ by the nonzero factor
test above, impossible on a single turn. Change labels once if
necessary. This leaves a genuine orientation possibility for A,
with both triangular guards still required to have zeros. It does
not produce the section.

## 5. Why a bounded isolated filling by the angular map fails

The map to use inside the affine plane need not coincide with the
angular limit. For the latter, however, even an isolated group of
nonregular roots cannot provide a nonempty compact center fiber.
The center value is $\beta e_{n-3}$ and the action $D_s$ for
$s>0$ preserves its fiber by (1) at $\omega=0$. All exponents
$d$ in §2 are nonnegative. A root with any nonzero positive-exponent
coordinate lies on a connected unbounded orbit in that fiber.
The remaining fixed points have only ordinary weights 0 or 3
available. At 44 and 56 they are absent for $\kappa>0$.
At 32 the weight-three coordinates $(B,f,b)$ of A, or $(B,f)$
of B and C, satisfy just one linear equation:
$2(f+b)=\beta$ for A and $B+2f=\beta$ otherwise. Every other
row vanishes by homogeneity. Their solution spaces are unbounded
and connected, and the finite factor exchanges do not restore
compactness. Thus a compact isolated zero set cannot supply a
degree at the center. This does not apply to a compactification
which also incorporates limits of unbounded scaled variables.

## 6. A sufficient test on a genuine compactification

Suppose a closed surface $S$ of a compactified incidence projects
continuously by $\pi$ to $\mathbb{RP}^2$. Require every image over the
finite plane to belong to the closure of the genuine program image
for the prescribed frozen data, including all added boundary points.
For a transverse preimage of the projective line $D$ at infinity,
the mod-two degree of $\pi$ is the sum of the mod-two windings of the
circles of $\pi^{-1}D$ over $D$. This follows by counting at a regular
point of $D$ after transverse approximation, or by pulling back the
class dual to $D$ and restricting once more to $\pi^{-1}D$.
Odd total implies the whole affine plane is covered in closure.

An alternative test needs no count of other ends. If one closed
cycle in $S$ maps to $D$ with odd winding and represents a torsion
class in $H_1(S;\mathbb Z)$, then $\pi$ is surjective. Otherwise
a missing affine point gives a factorization through its complement,
which retracts onto $D$ and has integral first homology $\mathbb Z$.
A torsion class must then have winding zero. In particular, a local
section near $D$ does not by itself give this test. The core of a
Möbius band can have infinite order. Even on a closed surface the
double of such a band can project by folding onto the original band,
followed by inclusion into $\mathbb{RP}^2$. It has a complete local
section at infinity and misses an open disk.

For $\nu=1$ the compact transverse components in the particular
angular chart supply zero mod-two degree separately by §2. This
does not count extra components outside that chart. An integer
alternative can still work on a closed orientable component if the
pullback of the generator of $H^1(\mathbb{RP}^2;\mathbb F_2)$ vanishes.
Then the map lifts to $S^2$, and a nonzero signed sum of the windings
over its equator, with preimage orientations, proves surjectivity.
All these tests require information about the completed graph.
There is no deduction of a global program degree from a solitary
regular pole.
