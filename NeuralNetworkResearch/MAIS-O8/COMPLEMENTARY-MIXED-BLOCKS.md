# O8 — complementary mixed scripts at any fixed block length

Take $L=5$, $0<\varepsilon<110/239$. Suppose that exactly
two units survive after the last training death, both have
eventually negative readouts, and they form the mixed pair
of the [length-five table](TWO-BOUNDED-OVERLAP.md#1-classification-before-volume-estimates).
Use the original simultaneous update at any fixed finite width.
Assume convergence to finite endpoints with the displayed
single ties and two nonempty strict sets. Use
$t=\eta\varepsilon/50$, the step-scaled endpoint Gram $Q$
and the unscaled vectors $w_j$ of
[the mixed calculation](MIXED-WEAK-RETURN.md#1-realizing-the-coefficients).
Thus $X_1=(1,0,3)$ has fraction $1/2$ and
$X_2=(1,2,4)$ has fraction $2/3$. Put $C=Q/t$, $c=C_{12}>0$.
Let
\[
      L_0=\begin{pmatrix}-C&K^\top\\K&0\end{pmatrix},
      \qquad K A=(w_1A_1,w_2 A_2)
\]
in the physical coordinates $(A_1,A_2,\xi_1,\xi_2)$ of
[the logistic correction](MIXED-LOGISTIC-CORRECTION.md).
Write $-\lambda$ for the least eigenvalue. Its unit eigenvector
$v_0$ is oriented with positive readout entries. Indeed for
a negative eigenvalue $-d$ the readout vector is an eigenvector
of $C+\operatorname{diag}(\|w_j\|^2)/d$ with eigenvalue $d$.
The largest root corresponds to the larger eigenvalue by
monotonicity, so both entries are positive. The hidden blocks
are $-w_j A_j/d$.

Fix $R<\infty$ and $g>0$. Impose
\[
       \|C\|\le R,\qquad
       \operatorname{gap}(-\lambda)\ge g,\qquad
                           (v_0)_{A_1}\ge g .                   \tag{1}
\]
The gap is the distance to the next eigenvalue, counting
multiplicities. This includes bounded $C$ with overlap
bounded away from zero, choosing $g$ suitably. It also
includes a whole fixed neighborhood of the limiting data
$C=\operatorname{diag}(2683/80,0)$ of the 48-step example,
intersected with the actual mixed rays, since there the
limiting smallest eigenvalue is $-40$ with next eigenvalue
$-\sqrt{2090/3}$. In particular there is no lower bound
on positive overlap in (1).

**Theorem.** Fix a positive integer $N$ and two length-$N$
scripts as follows. The first script $s$ has entries $\pm1$,
starts with $+1$ and sums to zero. The second script $c_i$
uses $2/3,-1/3$ and sums to zero. At each aligned block
allow either $s$ or its termwise negative for the first
row, using the **same** second script every time. At every
sufficiently small fixed step the basin of all trajectories
satisfying (1) and eventually concatenating such blocks
is null for absolutely continuous initialization. Any fixed
finite collection of lengths may be used, with a common
step bound depending on that collection. All $N$ at once
at a fixed step are not claimed.

The exact linearized normal translation on the selected
line may vanish or be arbitrarily small. The conclusion covers
both the tuned and untuned cases. The restriction to a fixed
pair of scripts up to first-row complementation is essential
to the proof given here.

## 1. Common coordinates

Take $Z=X_1\cdot\xi_1/\|X_1\|$ and $Y$ all orthogonal
remaining coordinates, including both readouts. At a
block start $\sigma=\operatorname{sgn} Z$ selects the first
script. In the endpoint derivative, changing all first
signs negates just the couplings between $Z$ and $A_1$.
This follows from the equal and opposite transverse jumps
about $w_1$. Conjugating by $Z\mapsto-Z$ therefore gives
the other block product. By the two zero sums, the exact
linearized products are
\[
 M_\sigma=\begin{pmatrix}P&\sigma a\\
                         \sigma b^\top&d_0\end{pmatrix},
 \qquad M_\sigma=I+Nt L_0+O(t^2).                              \tag{2}
\]
Here and below use the order $(Y,Z)$ for matrices, so $L_0$
is zero on the last coordinate. In particular $a,b=O(t^2)$
and $d_0=1+O(t^2)$. Constants can depend on $N,R,g$ and
the fixed data. The actual block recurrence has remainder
$O(t\|(Y,Z)\|^2)$ by uniform smoothness of each prescribed
extension on bounded neighborhoods. The activation heights
on the two fixed rays and the full hidden endpoints are
bounded by (1).

The reduced block $P$ has a simple real least multiplier
$l=1-Nt\lambda+O(t^2)$ separated in real part by at least
$k t$, with right and left eigenvectors $\varphi,\psi$
near $v_0$ in the $Y$ coordinates. Take $\|\varphi\|=1$,
$\psi^\top\varphi=1$ and positive first orientation. This
follows by perturbing $(P-I)/(Nt)$ from the symmetric
restriction of $L_0$, whose gap is fixed. The right and
left vectors are each $O(t)$ from $v_0$ by projection
off its line. On $\ker\psi^\top$ the least expansion of
$P$ is at least $l+k t$ by the Rayleigh bound for $L_0$
and (2), after a possible decrease of $k$.

We give the uniform small-row detail for these estimates.
In row two the errors in the left and right eigenvectors
relative to the corresponding entries of $v_0$ are $O(ct)$
in absolute norm. It suffices to show this for small $c$.
Set $c=0$ while keeping the diagonal entries fixed. For
small $c$ the least eigenvalue continues to have a fixed
gap, and at zero belongs to row one by (1) and continuity.
Regard (2) as a polynomial in $t,c$ with the diagonal entries
fixed. The generator $(P-I)/(Nt)$ extends to $t=0$. Simple
normalized left and right eigenvectors are smooth with
uniformly bounded mixed derivatives on these compact parameter
neighborhoods, by the implicit function theorem with the
simple eigenvalue normalization. The row-two components
are identically zero when $c=0$ since all couplings vanish.
Taking a difference first in $t$ and then in $c$ gives the
claimed factor. By the readout equation above, the row-two
readout of $v_0$ is at least $k c$, since the first is at
least $g$ and all coefficients are bounded.

Let $D_j=-w_j\cdot\xi_j/\|w_j\|$. As in
[the quadratic bound](MIXED-LOGISTIC-CORRECTION.md#2-a-quadratic-bound-for-the-transverse-part),
$D_j>0$ and $\|\xi_j\|\le C' D_j$ by summing the individual
increments. At successive block starts define $s_i=\psi^\top Y_i$,
using $s_i$ for this positive scalar only in what follows.
The eigenvector estimates imply
\[
    s_i\ge k(A_1+D_1+c(A_2+D_2)),\qquad |Z_i|\le C' s_i .
\]
At fixed $c>0$ the full norm divided by $s_i$ is therefore
bounded, initially with a path-dependent constant. By
projecting the actual update and resetting late enough that
the remainder is at most $t^2s_i$, we have
\[
                       s_{i+1}/s_i=l+O(t^2).                   \tag{3}
\]
Write $Y_i=s_i\varphi+W_i$. On $\ker\psi^\top$ the next
$W$ is $P W_i+O(t^2s_i)$ by (2). Summing backwards gives
$\|W_i\|\le C'ts_i$ on the tail: the normalized inverse
factor is at most $(l+C't^2)/(l+kt)<1-k't$ and the terminal
normalized error was bounded at this fixed endpoint. Thus
\[
                     \|(Y_i,Z_i)\|\asymp s_i                  \tag{4}
\]
with uniform constants. The block-start remainder can now
be taken as $O(t s_i^2)$.

## 2. Zero translation

If $b^\top\varphi=0$, $(\varphi,0)$ is a common eigenvector
of both $M_\sigma$ with eigenvalue $l$. In this case the
calculation of [the signed logistic correction](MIXED-LOGISTIC-CORRECTION.md#3-a-strictly-signed-gain-at-the-ambiguous-gate)
applies. We check the needed uniformity. The least expansion
of the orthogonal complement compressed to itself is at least
$l+kt$ by (1)–(2). By (3)–(4), projecting the remainder and
summing backwards gives distance $O(s_i^2)$ to the common
line, since
\[
          t\sum_{j\ge0}(l+kt)^{-j-1}(l+C't^2)^{2j}=O(1).
\]
The first readout is at least a fixed multiple of $s_i$
throughout the block since $(v_0)_{A_1}\ge g$ and the
number of steps is fixed.

The first ray height is bounded below. Otherwise take
a limiting matrix with $C_{11}=0$ and hence $c=0$.
Its first row has contraction exponent $\sqrt{517/2}$
whereas the second has at least $\sqrt{2090/3}$. This
contradicts (1) by continuity. Hence the strictly active
input $(1,0,1)$ of row one gives a negative term bounded
above by $-k t s_i^2$ in the quadratic logistic correction
to $Z$ on each step, since both readouts are negative.
The linear change in $Z$ vanishes on the common eigenvector
and costs $O(t^2 s_i^2)$ off it by (2) and the distance
bound. Transport of the local remainder costs the same,
and the Taylor errors are $O(t s_i^3)$. Thus $Z$ strictly
decreases to zero at late block starts. Only the positive
first script can occur there, an eventually periodic word.

## 3. Nonzero translation

The remaining argument uses actual translations rather
than a lower cutoff on $|b^\top\varphi|$. This is needed
even in a fixed neighborhood of the mixed example.

Use dyadic block counts $m$, $p=mt\le p_0$ for a sufficiently
small fixed $p_0$. Pair the signs of the original length-$N$
blocks by the words $W_1(\sigma)=\sigma$,
$W_{2m}(\sigma)=W_m(\sigma)W_m(-\sigma)$.
Their products have the same block form as (2), with
entries $P_m,a_m,b_m,d_m$. In particular
\[
 \begin{split}
 P_{2m}&=P_m^2-a_m b_m^\top,\qquad d_{2m}=d_m^2-b_m^\top a_m,\\
 a_{2m}&=(P_m-d_m I)a_m,\qquad
 b_{2m}^\top=b_m^\top(d_m I-P_m) .
 \end{split}                                                     \tag{5}
\]
No symmetry of $P$ or equality of $a,b$ is required.
Write $F_m=\max(\|a_m\|,\|b_m\|)$. Then
\[
   F_m\le C't^2,\quad
   \|P_m-P^m\|\le C'mt^4,\quad |d_m-1|\le C'mt^2 .              \tag{6}
\]
Indeed products of $m$ factors $I+O(t)$ differ from identity
by $O(p)$. Thus each column norm is multiplied at doubling
by at most $C'p$, less than one for small $p_0$. Compare the
diagonal blocks with $P^m,d_0^m$. The maximum error at $2m$
is bounded by $2e^{C'p}$ times the previous error plus $C't^4$.
Divide by $2m$ and sum along the dyadic levels, using the
bounded sum of $p$ and $\sum_m 1/m$ on these levels. This
gives (6).

By (6) and perturbation of the rescaled generator, $P_m$
has a simple real eigenvalue $l_m=l^m+O(mt^4)$,
with normalized right and left vectors $\varphi_m,\psi_m$
within $O(t^3)$ of $\varphi,\psi$. Indeed
$(P^m-I)/p$ has the same selected vectors and a fixed gap
since it is $N L_0|_Y+O(p+t)$, and the rescaled perturbation
is $O(t^3)$. Use the compact family with uniform gap as
before. The least expansion on $\ker\psi_m^\top$ is at
least $l_m+k p$ by the same Rayleigh argument. Also
$d_m-l_m\ge k p$.

On an attained alignment use $+$ for the next start and
$s$ for the corresponding positive scalar from (3).
The actual recurrence is the block product applied to
$(Y,Z)$ up to $o_i(s)$ at fixed step, since the number
of physical steps is then fixed. By (3)–(4)
\[
   s_+/s=l^m+O(mt^2),\qquad \psi_m^\top Y/s=1+O(t^3).
\]
Put $z_*=\limsup |Z|/s$ on these starts and
$w_*=\limsup\|Y-\varphi_m\psi_m^\top Y\|/s$. Both are finite.
The transverse recurrence rearranged backwards gives
$k p\, w_*\le C' F_m z_*$ by the least expansion just proved.
Writing $T=-b_m^\top Y$, $u_m=-b_m^\top\varphi_m$,
the scalar normal recurrence is
\[
               Z_+=d_m Z-\sigma T+o_i(s),\qquad
                            \sigma=\operatorname{sgn} Z .
\]
Solving this inequality backwards in absolute value gives
$k p\, z_*\le C' |u_m|+F_m w_*$. Since $F_m/p=O(t)$,
\[
         z_*\le C'|u_m|/p,\qquad w_*\le C'F_m|u_m|/p^2 .         \tag{7}
\]
In particular a zero $u_m$ would imply $T/s\to0$.
For nonzero $u_m$ take a later start. The ratios $T/s$
then have its sign and magnitude comparable to $|u_m|$
since $F_m^2/p^2=O(t^2)$. Furthermore
\[
        |b_m^\top(P_m-l_m I)Y|\le C' F_m^2 |u_m|s/p             \tag{8}
\]
because $\|P_m-l_m I\|\le C'p$ and (7) applies off the
eigenline. Time thresholds may depend on $|u_m|$.

At level one $u_1\ne0$ in this case. A negative $u_1$
would give $|Z_+|\ge d_1 |Z|+k|u_1|s$ eventually by
the sign in the recurrence, contradicting boundedness
of $|Z|/s$ because $d_1>s_+/s$. Hence $u_1>0$.
If $u_m>0$ at an attained level, (5) and (8) give
\[
              T_{2m}=(d_m-l_m)T+O(F_m^2 |u_m|s/p)
\]
at the same start, with $T_{2m}=-b_{2m}^\top Y$. Thus
$T_{2m}/s$ is bounded below by $k p|u_m|$ on late
starts. If a doubled level is attained it has $u_{2m}>0$
by (7) at that level. This proves positivity inductively.

By (7)–(8) and the actual block recurrence,
\[
          T_+/T=l_m+O(F_m^2/p)+o_i(1)
                          =l^m+O(mt^2)+o_i(1).
\]
Consequently with $x=Z/T$ and $\beta=l^{-m}$,
\[
 x_+=\frac{d_m x-\operatorname{sgn}x+o_i(1)}
                 {\beta^{-1}+O(mt^2)+o_i(1)},\qquad
 x_+=\beta(x-\operatorname{sgn}x)+O(mt^2)+o_i(1)
                                         \quad(|x|\le3).        \tag{9}
\]
The first equality has no size restriction. There are
finitely many levels at fixed $t$. Their time errors can
be made small compared even to the least nonzero translation
by late resets.

## 4. Count and conclusion

Choose $p_0$ with $0<\beta-1\le0.02$ throughout.
Since $\beta-1\asymp p$ and $mt^2=tp$, (9) satisfies
[the opposite-pair bounds](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks)
after decreasing $t$ and resetting late. A sign change gives
entry to $|x|\le1+2(\beta-1)$, a repeat then gives a
start with $|x|\le1/4$, and such starts persist under two
steps with opposite signs in each pair. Already alternating
tails pair directly. Thus a tail is periodic or reaches
the largest dyadic count $m$ with $mt\le p_0$.

At that level $\beta$ ranges over a compact subinterval of
$(1,\infty)$ since $mt>p_0/2$. The
[weak scalar bound](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test)
gives at most $O_\beta((j+1)\beta^j)$ words on bounded starts
for the exact scalar map. Choose a finite $j$ giving a
strict bound below $\beta^{5j/4}$. The same finite list
works for nearby multipliers at sufficiently small errors by
compactness and closed weak inequalities. Allow a factor
$3/2$ instead of $5/4$ in the exponent, and take a finite
cover. Each sign now determines $mN$ physical steps in
both masks. The physical word rate is at most
$\tfrac32\log(\beta)/(mN)=\tfrac32 t\lambda+O(t^2)$.

The rational upper decay ratio for the hidden coordinates
can be taken as $1-t\lambda+O(t^2)$ per physical step by
(3)–(4) and bounded products at intermediate steps.
As in [the four constraints argument](MIXED-LOGISTIC-CORRECTION.md#4-volume-and-scope)
the logarithmic volume rate is thus at most
$-(4-3/2)t\lambda+O(t^2)<0$ for sufficiently small step.
The periodic cases, including zero translation, have no
exponential word cost. Localize by the two scripts, initial
prefix and alignment, derivative balls, integers $m,j$,
the finite word list, rational upper rate and tube constant.
The rate test uses the entire localized list and can be
checked on any path producing those choices. This gives
countably many pullbacks, without fixing a continuum of
endpoints. The hidden slice, Fubini and finite-time
absolute continuity give the theorem.

The result does not supply a decomposition of arbitrary
mixed itineraries into a fixed pair of complementary scripts.
In particular it cannot take a union over unbounded $N$
while keeping the same step restriction.

## 5. Review and finite comparison

A separate AI review checked the small-companion estimate,
the case of zero translation, the products without symmetry,
and the localization. Run `python -B verify_o8_complementary_blocks.py`
with SymPy and mpmath. It checks the exact reflection and
balanced first-order identities, then 72 spectral examples
and 720 doubled levels over four physical block lengths.
These are formal mask products. Realization on an actual
orbit is not assumed in these finite tests.
