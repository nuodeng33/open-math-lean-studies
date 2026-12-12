# O8 — a quadratic approach condition for mixed switching

Take the original simultaneous logistic iteration, $L=5$,
$0<\varepsilon<110/239$, any fixed finite width and an
absolutely continuous initial law. Consider exactly two
survivors after the last death, converging to the mixed rays
of [the length-five classification](TWO-BOUNDED-OVERLAP.md#1-classification-before-volume-estimates).
Both readouts are eventually negative, both ties recur,
row one has the symmetric fraction and row two has fraction
$2/3$. Use the actual step $\eta$ and actual half-gradients,
including their data weights. Write
\[
 A_j=-a_j,\quad A=(A_1,A_2)^\top,\quad
 Z_j=e_j\cdot u_j,\quad e_j=X_j/\|X_j\|,\qquad
 X_1=(1,0,3),\quad X_2=(1,2,4).
\]
For the limiting rectified gates $z_{ji,*}$ put
$C_{jk}=\sum_i\omega_i z_{ji,*}z_{ki,*}/4$.

**Theorem.** Fix $R<\infty$ and restrict to $\|C\|\le R$.
For sufficiently small fixed positive steps there are
$M,a>0$ depending only on the data and $R$ such that
almost every trajectory in this class satisfies
\[
 \liminf_{n\to\infty}\frac1n
    \#\{0\le i<n: |Z_{1,i}|\le M\eta\|A_i\|^2\}
                  \ \ge\ \frac{a\eta}{\log(1/\eta)} .          \tag{1}
\]
The threshold uses a sufficiently large fixed $M$.
There is no uniform lower
bound on overlap, upper bound on a mask period or fixed
gap between decay rates in the hypotheses.

For instance the event of an eventual lower bound
$|Z_{1,i}|\ge k\|A_i\|^{2-\alpha}$ with $k,\alpha>0$
is null in this class. The theorem does not exclude
the trajectories making the close approaches in (1).

## 1. Estimates along each trajectory

Exclude finite-time ties by [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md).
The endpoint hidden vectors have bounded norms because
each is a positive multiple of its own fixed ray with a
nonzero activation. Overlap is positive by the common
strict activations. Use the [individual scales](UNIFORM-TWO-BOUNDED-ROWS.md#3-two-individual-scales)
and [common ratio](UNIFORM-TWO-BOUNDED-ROWS.md#5-nonsymmetric-rational-switching)
before the word count. The ratio calculation applies also
to $1/2$ by the same quadratic identity for $F_j$ there.
Let $w_j$ be the component of the oriented half-gradient
perpendicular to $e_j$, $b_j=\|w_j\|$, $D_j=-w_j\cdot u_j/b_j$,
$\tau_j$ the jump size and $T_j$ the remaining orthogonal
hidden coordinate along the ray. Both $D_j$ and $Z_j$
vanish at the endpoint. Put
\[
   c_{j,i}=\alpha_j-\mathbf 1_{\{Z_{j,i}>0\}},\quad
   (\alpha_1,\alpha_2)=(1/2,2/3),\qquad
   x_{j,i}=Z_{j,i}/(\eta\tau_j A_{j,i}).
\]
There is a number $d\asymp\eta$ on each trajectory, with
uniform comparison constants, such that on a late tail
\[
 \begin{split}
 D_j&\asymp A_j,\qquad |x_j|\le2,\qquad
 x'_j=x_j+c_j+O(\eta),\\
 A'_j/A_j&=1-d+\eta^2\tau_j^2
                (\alpha_j(1-\alpha_j)/2+c_j x_j)+O(\eta^3).
 \end{split}                                                    \tag{2}
\]
For row two put $p=d-\eta^2\tau_2^2/9$. Its last equation
gives $x'_2=(x_2+c_2)/(1-p+\eta^2\tau_2^2 c_2 x_2)+O(p^3)$
by a further late reset making the numerator error small.
One has $d\ge\eta b_2-O(\eta^2)$ by summing
$D_2-D'_2=\eta(b_2+o(1))A_2$ forward and using
$A_2-A'_2\ge\eta b_2 D_2-o(A_2)$ as in
[the double odd proof](DOUBLE-ODD-RETURN.md#1-geometry-and-ratios).
This uses positivity of the other readout magnitude and
of the overlap. Thus $\eta\tau_2/p<0.51$ since
$b_2^2/\tau_2^2=2090/63$.

Row one eventually has a tiling by pairs of opposite signs.
Indeed with $y=2x_1$ the recurrence on bounded inputs is
$y'=(y-\operatorname{sgn}y)/(1-d)+O(\eta^2)$.
Apply the [first pairing step](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks)
with $\beta=1/(1-d)$ and error $o(\beta-1)$.
The eventual alternating case also has such a tiling.
Only this first doubling is used. Fix a common alignment
on the tail under consideration.

## 2. The cost of the second word

For every fixed $\xi>0$, the second signs can be covered
after countable localization by word lists with logarithmic
rate at most $(1+\xi)p$ per physical step. Here are details
of a refinement of [the weighted count](DOUBLE-ODD-RETURN.md#2-a-strict-word-estimate-at-actual-step-lengths).
Use the same section with positive word $(+,-,+)$, negative
word $(-,+,+)$ and positive start $z$. Its positive return
on a complete positive block satisfies
\[
 T(z)=(1+3p)z-k p^2+O(p^2 z+p^3),\qquad
          k=\tfrac13(1-2(\eta\tau_2/p)^2/9).
                                                               \tag{3}
\]
The constant term follows by substituting the three branches
in the scalar formula. The linear and higher dependence of
the second-order coefficient on bounded $z$ costs $O(p^2z)$.
The error can vary from one block to the next.

A forward exit after $n$ full positive blocks has length
$3n+1$, with $n\ge n_0$ where
$3pn_0\ge\log(1/p)-O(1)$ after rounding down as in the
weighted count. A backward exit uses $3n+3$ steps including
one negative block. Its next start is $p+O(p^2)$ and the
following exit must be forward. **The count of this next
forward exit has far fewer possibilities.** Set
$h=z-kp/3$. Initially $h=(1-k/3)p+O(p^2)$. Equation (3)
gives $h'=(1+3p+O(p^2))h$ whenever $h\ge p/2$, so the
condition persists. At the forward departure
$h=1/3+O(p)$. Taking logarithms shows that the number
of complete positive blocks is
\[
 n=\frac{\log(1/[3(1-k/3)p])}{3p}
                        +O(1+\log(1/p)).                      \tag{4}
\]
Only the integer part of this center and a rounded integer
error bound need be fixed for a whole list.

Choose a rational $\lambda$ strictly between
$(1+\xi/2)p$ and $(1+\xi)p$ and give a run of physical
length $l$ weight $e^{-\lambda l}$. Group at forward exits.
A forward run alone has summed weight at most
$O(p^{1+\xi/2}/p)$. A backward run followed by its forward
run has summed weight at most
$O(p^{-1}(1+\log(1/p))p^{1+\xi/2})$ by (4).
Their sum is less than one. Initial and terminal fragments
have at most polynomial prefix cost, since there is at
most one backward exit between successive forward ones.
Tails with no more forward exits are eventually periodic.
The geometric sum gives the asserted rate with polynomial
prefactor. All integer choices, initial prefixes, rational
rates and periodic alternatives give a countable family.

## 3. Comparing different first words

Work in a small ball about a single reference endpoint
with matrix $C_0$ and the fixed strict masks. Take its
radius at most $\eta$ and shrink it further to preserve
the strict gates. The endpoints of the trajectories need
not be the reference point. Put $Y=(A,D,Z_2,T)$ with
$D,T$ the two-vectors of these coordinates, and
$r=|Z_1|$. In linear formulas subtract the reference
$T$ from $T$. Write $B=\operatorname{diag}(b_1,b_2)$,
\[
 G=\begin{pmatrix}-C_0&-B\\-B&0\end{pmatrix}
\]
extended by zero on $Z_2,T$. Write $J$ for the symmetric
map coupling $A_2$ and $Z_2$ in both directions with
coefficient $\tau_2$, zero elsewhere.

Index **pairs** by $l$, starting at physical time $2l$.
Compare two trajectories staying in the ball with the
same second signs over the whole comparison window. Write
$\Delta$ for their difference, $S_l=\|\Delta Y_l\|+
|\Delta r_l|$, and $H_l$ for the larger of their two
squared readout norms at the start of the pair. Put
$I_l=1$ if their first signs differ at that start and
zero otherwise. For a uniform constant $K$ we claim
\[
 \begin{split}
 \Delta Y_{l+1}
   &= (I+2\eta G+\eta(c_{2,2l}+c_{2,2l+1})J)\Delta Y_l+E_l,\\
 \|E_l\| &\le K\eta^2 S_l+K\eta I_l H_l,\\
 |\Delta r_{l+1}|&\le|\Delta r_l|+K\eta^2 S_l+K\eta I_l H_l .
 \end{split}                                                    \tag{5}
\]
When $I_l=0$ the last estimate holds also for the signed
normal difference with its initial signed magnitude on
the right.

Indeed, in the endpoint derivative of each step the only
first-sign dependence is the symmetric coupling of $A_1$
and $Z_1$ with coefficient $-\eta\tau_1\operatorname{sgn}(Z_1)/2$.
The two opposite signs cancel to first order over a pair.
Replacing both signs by their negatives conjugates the
**exact derivative product** by $Z_1\mapsto-Z_1$. Thus
in the incoming orientation, with initial coordinate $r$
and outgoing coordinate the signed $Z_1$ multiplied by
that same incoming sign, the linear product is identical
for both first words. Its diagonal normal entry is
$1+O(\eta^2)$ and both normal cross blocks are $O(\eta^2)$.
The absolute value at the output is 1-Lipschitz.

For the nonlinear remainder, each prescribed analytic
pair extension in these oriented coordinates has second
derivative bounded by $K\eta$ on the ball. The bound
follows by differentiating the finite logistic update on
the bounded set, since the update is identity plus $\eta$
times a smooth function for each mask. The remainder
after subtracting the linearization at the reference
point has derivative $O(\eta^2)$ there and throughout the
ball. For opposite choices one must also compare the two
extensions at **the same** input. Their values and first
derivatives agree at every point of the endpoint plane
$A=D=Z_1=Z_2=0$ in the ball, by the same conjugacy at
each such point. Taylor expansion from the orthogonal
projection onto that plane therefore costs
$O(\eta(\|A\|^2+\|D\|^2+Z_1^2+Z_2^2))=O(\eta H_l)$
by (2). This proves (5), without any assumption that
a segment between two inputs has the specified signs.

Using just the first trajectory, let $x_l=x_{2,2l}$.
Equation (2) gives
$x_{l+1}-x_l=c_{2,2l}+c_{2,2l+1}+O(\eta)$.
Put $V_l=(I-\eta x_l J)\Delta Y_l$. All these changes
are uniformly $I+O(\eta)$ and invertible. Multiplying
(5) out cancels the first-order term in $J$, so
\[
 V_{l+1}=(I+2\eta G)V_l+F_l,\qquad
          \|F_l\|\le K\eta^2 S_l+K\eta I_l H_l .                \tag{6}
\]
This is a comparison along a given pair of paths and
requires no identification of their two normalized
coordinates.

## 4. Encoding only unusually close approaches

On a slice fix the initial readouts, $T$, $Z_2$ and
the **signed** $Z_1$. Let the two coordinates $D$ vary.
At each pair start give a blank symbol unless
$|Z_1|\le M\eta\|A\|^2$, in which case give the first sign.
Compare paths on the slice with the same partial encoding
and the same second word over $N$ pairs. If there is a
first differing first sign at pair $j<N$, both symbols
there are blank. Until $j$ the signed normal comparison
in (5) applies. At $j$ its absolute difference is the
sum of the two magnitudes, so
\[
           M\eta H_j\le|\Delta Z_{1,j}|
                   \le K\eta^2\sum_{l<j} S_l .                \tag{7}
\]
The case $j=0$ is impossible on this slice. After $j$
we use $H_l\le H_j$ by (2), even when orientations change
again.

The restriction of $G$ to $(A,D)$ has two strictly positive
and two strictly negative eigenvalues, bounded away from
zero by a constant $\gamma>0$ uniformly over the reference
matrices. Indeed the off-diagonal $B$ is invertible, so
there is no kernel, and one can deform $C_0$ to zero.
Compactness gives uniformity. Projection onto the positive
space is injective on the $D$-plane with uniformly bounded
inverse on its image. A nonzero vector on that plane has
zero quadratic form and cannot belong to the negative
space. Compactness again applies. Denote the positive
projection by $\Pi$, extended by zero on the extra variables.

Let $q=1+\gamma\eta$ and $U=\max_{0\le l\le N}q^{-l} S_l$.
By (7), $H_j\le K q^j U/M$. Consequently for every $l<N$,
including when there is no disagreement,
\[
   \|F_l\|,\quad |\Delta r_{l+1}|-|\Delta r_l|
                   \ \le\ K\eta(\eta+1/M)q^l U .              \tag{8}
\]
Constants may change but are independent of $N,M$.
At the initial time $V_0$ is exactly the $D$-plane
difference since $J$ annihilates that plane. Thus
$S_0\le K\|\Pi V_0\|$. Solve (6) backwards on the
positive space, where the inverse norm is at most
$(1+2\gamma\eta)^{-1}$. The geometric series with
ratio $q/(1+2\gamma\eta)$ gives
\[
  \max_{l\le N}q^{-l}\|\Pi V_l\|
       \le q^{-N}\|\Pi V_N\|+K(\eta+1/M)U .
\]
On the complementary space the forward norm of $I+2\eta G$
is at most one at small steps. Sum (6) forward there and
(8) forward for $\Delta r$, starting with $\Delta r_0=0$.
Their weighted maxima are bounded by
$K S_0+K(\eta+1/M)U$ using $\sum_{l<i}q^l\le q^i/(\gamma\eta)$.
The uniform coordinate equivalence therefore gives
\[
            U\le K q^{-N}\|\Pi V_N\|+K(\eta+1/M)U .
\]
Choose $M$ large, then $\eta$ small to absorb the last term.
Take a common rational upper bound $\rho=1-d+O(\eta^2)$
on all the single-step ratios in (2) on the localization.
Since $J$ leaves $T$ alone and $\Pi$ kills $T$, the bound
on $\|\Pi V_N\|$ uses just $A,D,Z_2$ at time $2N$.
They are all $O(\rho^{2N})$, with a common tube constant.
The initial set of $D$ values for these two words (one
only partially specified) therefore has diameter at most
\[
                       K q^{-N}\rho^{2N}.                     \tag{9}
\]
In particular we have not assumed an inverse estimate
for a discontinuous map between different full words.

## 5. Area count

Take $\xi=1/4$ in §2 and $\lambda<(5/4)p$ as there.
For all sufficiently small steps, $2\log\rho+\lambda$
is at most $-k_0\eta$ for some uniform $k_0>0$.
If at most $hN$ of the $N$ pairs are marked, the number
of partial encodings is at most
\[
      \sum_{j\le hN}\binom Nj 2^j
               \le (N+1)\exp(N h\log(2e/h)) .
\]
Choose $h=4a\eta/\log(1/\eta)$ with $a$ sufficiently
small that $h\log(2e/h)<k_0\eta$. By (9), the sum of
the areas of the corresponding initial sets on each
slice is at most a polynomial in $N$ times
\[
       \exp\{N(2\lambda+h\log(2e/h)+4\log\rho-2\log q)\}.
\]
This is summable. Thus infinitely many such prefixes form
a null set, by Fubini and the summable union bound. Failure
of (1) yields infinitely many of these prefixes even after
any fixed reset, by rounding to complete pairs and using
the factor four.

To specify countably many localizations use fixed survivor
labels, tail start and alignment, rational balls contained
in the derivative neighborhoods (one reference endpoint
per chosen ball), the second-word lists of §2, rational
ratio bounds and integer tube constants. For each list
retain the strict rate inequality used above. Tail
conditions and all finite words can be expressed by Borel
tests, or one can impose just the stated trajectory
inequalities on each finite segment. The slice estimate
does not fix the limiting $T$ values. Integrate the
remaining initial coordinates in the bounded ball and
use finite-time absolute continuity at the reset.
The result follows for any absolutely continuous initial
law. This does not yet show nullity of the class obeying
(1), or give a uniform step for unbounded $\|C\|$.

## 6. Verification scope

Independent AI review checked the reset count and the
comparison across different first words, including the
choice of slice, the weighted norm and countable localization.
Run `python -B verify_o8_quadratic_approach.py`. In addition
to the three-step expansion it checks 16 oriented pair
and coordinate identities, 144 perturbed affine return
counts, 18 positive projections and four numerical examples
of the rate and area estimates. These tests do not establish
the infinite-time assertion by simulation.
