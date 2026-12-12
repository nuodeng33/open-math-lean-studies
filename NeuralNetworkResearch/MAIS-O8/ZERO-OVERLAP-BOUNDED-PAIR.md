# O8 — two bounded activation rows with zero limiting overlap

Take the original simultaneous logistic update, at any initial
finite width. Fix an activation bound $R>0$ and one of
\[
 L=4,\ 0<\varepsilon<28/55,\qquad
 L=5,\ 0<\varepsilon<110/239,\qquad
 L=6,\ 0<\varepsilon<16/37 .
\]

**Theorem.** For every sufficiently small fixed positive step the
following event is null under any absolutely continuous initialization.
Exactly two units survive, both their training activation rows
eventually have all entries at most $R$, and
\[
 \liminf_k\sum_i\omega_i [u_{1,k}\cdot x_i]_+
                            [u_{2,k}\cdot x_i]_+=0 .
\]
The step bound can depend on the displayed data and width. A row
whose limiting activations are all zero is allowed. The proof has
no lower bound on a positive activation of either row, nor any
upper bound on the size of a negative preactivation.

This complements [the positive-overlap proof](TWO-BOUNDED-OVERLAP.md).
The zero-overlap result alone does not give uniformity for positive
overlaps tending to zero. We first exclude repeated reversals.
For the remaining switching problem the other unit supplies a
scalar forcing with its own exponential rate. We allow resonance
of that rate with the switching unit's decay rate.

## 1. Estimates for the two rows

Remove dead units and discard finite-time zero readouts and gate
ties by [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md).
Write $z_{ji}=[u_j\cdot x_i]_+$ and mark limiting quantities by
a star. By [convergence under an activation cap](VANISHING-ACTIVATION-ROWS.md)
we have geometric convergence to $(0,u_*)$, balance of each row
and disjoint strict sets
\[
 J_j=\{i:z_{ji,*}>0\},\qquad T_j=\{i:u_{j,*}\cdot x_i=0\},
                 \qquad J_1\cap J_2=\varnothing .
\]
If both strict sets are empty the assertion already follows from
that proof. A row with empty strict set has eventual strict readout
sign and eventually fixed mask. Throughout use $v_j=u_j-u_{j,*}$,
$s_j=\|(a_j,v_j)\|$ and $r^2=s_1^2+s_2^2$. Unit indices and time
indices will also be distinguished in words.

In formulas involving training data, $y_i$ is the label, $x_i$
the input and $\omega_i$ its weight. In estimates, $c,C$ denote
positive data constants that can change between uses. Errors
$o_i(1)$ with a time index tend to zero on the actual trajectory
at its fixed positive step.

The [angular estimates](BOUNDED-ANGULAR-MODES.md) apply. We give
the uniformity details since hidden limits can be arbitrarily large.
The joint block inequality, Lipschitz bounds and vanishing loss
improvement hold by §1 of the activation-cap proof. Summing the
joint block inequalities over order $1/\eta$ steps as in §1 of
the angular proof gives $c r^2\le -G\le C r^2$ for the joint
improvement $G$ and consequently
\[
               r_{n+k}\le C e^{-c\eta k}r_n .                 \tag{1}
\]
All Taylor bounds after fixing the strict statuses use only
bounded rectified limits, increments from those limits and the
finite training data. The vanishing-step compactness argument
needs convergence of the Gram matrices and fixed gate classes
along a subsequence. Both are available. Newly vanishing strict
activations in that subsequence retain their chosen class.

For row $j$ put $C_j=\sum_i\omega_i z_{ji,*}^2/4$, and
\[
 H_j(v)=\tfrac12\sum_{i\in J_j}\omega_i y_i x_i\cdot v
       +\tfrac12\sum_{i\in T_j}\omega_i y_i[x_i\cdot v]_+ .
\]
Write $h_{j,M}$ for its branch gradient. For every row with
$J_j\ne\varnothing$, all convex averages of these gradients have
norm bounded below by a positive data constant, by projection
on $(0,-1,1)$. At a limiting critical direction in the angular
argument, in normalized coordinates, we have
\[
 -\gamma v_j=a_j\bar h_j,\qquad
 -\gamma a_j=-C_j a_j+H_j(v_j),\qquad c\le\gamma\le C .       \tag{2}
\]
The off-diagonal Gram entry vanishes. The average uses masks
compatible with all nonzero tie tests on $v_j$.

Here and below, uniform estimates on late tails allow their
starting times to depend on the path and the actual fixed step.
At times when $s_j\ge r/2$ and $J_j\ne\varnothing$, (2) implies
on such tails
\[
 |a_j|\ge c r,\qquad
 \operatorname{sgn}(a_j)H_j(v_j)\le-c r,\qquad
                  0<a'_j/a_j\le1-c\eta .                    \tag{3}
\]
Indeed the first bound follows from the hidden equation and
the bound on $\bar h_j$. The second uses
$H_j(v_j)=\bar h_j\cdot v_j$. For the last use the actual readout
increment divided by $\eta$, equal to $H_j(v_j)-C_j a_j+O(r^2)$.
A failure of any of these strict margins for arbitrarily small
steps on arbitrarily late states would yield a violating critical
direction by §§2–3 of the angular proof. One can take the chosen
states arbitrarily close to their own angular accumulation sets
before passing to the step limit. For $J_j=\varnothing$ the
same conclusions follow from (5) of the activation-cap proof
and its relative error bound.

### A row at a reversal

Suppress the index of row 1 and write $z=(a,v)$, $s=\|z\|$,
$H=H_1$, $C_1=\sum\omega_i z_{1i,*}^2/4$. Put
\[
 F(z)=aH(v)-C_1a^2/2,\quad M(z)^2=a^2+(H(v)-C_1a)^2,\qquad
 B_k=\tfrac12\sum_i\omega_i z_{1i,*}
                           \tanh(|a_{2,k}|z_{2i,k}/2).
\]
The quantity $B_k$ is nonnegative and $O(r_k^2)$ by disjointness.
The exact readout increment can be written
\[
 \frac{a'-a}{\eta}=H(v)-c_k a-\operatorname{sgn}(a_2)B_k+E_k,
 \quad 0\le c_k\le C,\quad c_k=C_1+O(r_k),\quad
                          |E_k|\le C r_k s_k .               \tag{4}
\]
To obtain (4) use $y_i\beta_i=\omega_i(y_i-\tanh(f_i/2))/2$,
where $f_i$ is the network logit and $\beta_i$ the positive
logistic residual including its training weight. First set
the chosen readout to zero, then integrate in that readout.
Replacing $z_{1i}$ by $z_{1i,*}$ in the offset term costs
$O(r_k s_k)$. The hidden increment divided by $\eta$ is
$a(h_{1,M_k^{\rm mask}}+O(r_k))$. Thus the row follows the
branch gradient of $F$ with error bounded by $C r_k s_k+B_k$.

Suppose at a late time $n$ this readout reverses on the next
step. For any bound
\[
         B_{n+k}\le P e^{-c'\eta k}\quad(k\ge0)
\]
with a fixed data constant $c'>0$ we claim, allowing $C$ to
depend on $c'$,
\[
                     S_n:=\sup_{k\ge n}s_k\le C P .           \tag{5}
\]
We justify the additive-error version of the
[modified energy argument](VANISHING-ACTIVATION-ROWS.md#3-a-lower-bound-at-the-individual-scale).
Put $h=\eta T$ for a large fixed block length. On the block
starting at $n+lT$ the error is at most
$e_l=C(r_n S_n+P)e^{-c''hl}$ by (1), with $c''>0$.
Writing $M_l$ for the start value of $M$, the gain of $F$ is
at least $c h M_l^2-C h e_l^2$, and displacement to any state
in the block is at most $C h(M_l+e_l)$. Indeed freeze the
piecewise linear function as in §2 there, replacing the frozen
readout coefficient $H(v)$ by $H(v)-C_1a$. For $M_l\ge K e_l$
and $M_l>0$ the normalized velocities differ from the frozen
gradients by $O(h+1/K)$. The common direction is the normalization
of $(H(v)-C_1a,a(0,-1,1))$, with positive projection bounded
below on every pre-step mask. For $M_l<K e_l$ the gradient norm
is $O_K(e_l)$ throughout the block and its total length is
$O_K(h e_l)$. The case $M_l=e_l=0$ is stationary on the block.

With $U_l=-F(z_{n+lT})+A e_l^2$, summation to infinity and then
a sufficiently large fixed $A$ give $U_l\ge e_l^2$ and
$U_l-U_{l+1}\ge c h(M_l^2+e_l^2)$. Since $|F|\le C M^2$,
$U_l$ decreases geometrically with ratio at most $1-c h$.
Cauchy–Schwarz in batches of $\lceil1/h\rceil$ blocks bounds
the sum of the displacement bounds by $C\sqrt{U_0}$, including
any unfinished first block. Thus
\[
            S_n^2\le C[-F(z_n)+C r_n^2 S_n^2+C P^2].
\]
At a reversal (4) gives $|a_n|\le C\eta(s_n+P)$, so
$|F(z_n)|\le C\eta(s_n^2+P^2)$. Absorbing proves (5).
In particular $S_n\le C r_n^2$ by (1). A second consequence,
without requiring a reversal, is that if $B$ vanishes on a
tail then $|a|\ge c s$ eventually, by the same energy bound
with $P=0$ at every start and $|F|\le C|a|s$.

## 2. Which limiting ties can see the other strict set?

Call a tie of row 2 shared if its input belongs to $J_1$.
Assume first that both strict sets are nonempty. At times
$s_2\ge r/2$, on a sufficiently late tail, every shared tie $i$
satisfies
\[
                |v_2\cdot x_i|\ge c r .                      \tag{6}
\]
Moreover, if active it decreases in preactivation by at least
$c\eta r$ at that step. Here is the geometric check.

A balanced row with nonempty strict set has position coefficient
strictly larger than its coin coefficient. For otherwise each
negative has a positive mirror of at least the same weight and
at least its activation. With strict coefficient inequality a
strict negative gives a strict gain. With equal coefficients
balance forces every top activation off by the extra top weight
and every position-zero activation off. The maximum of $p+c$
is attained on the top row, and the minimum at $(0,1)$, excluding
any strict activation. We use $\varepsilon<1$ here.

The [unrestricted tie sieve](POSITIVE-DIVERSITY-FINITE-DECISION.md#1-excluding-all-bounded-survivors)
gives the following inputs with a single tie and weakly opposite
projections. The last column is the normal fraction for a negative
readout.

| Length | Input $(p,c)$ | Fraction |
|---|---|---|
| 4 | $(0,3)$ | $1/10$ |
| 5 | $(0,3)$ | $1/2$ |
| 5 | $(2,4)$ | $2/3$ |
| 6 | $(0,3)$ | $9/10$ |
| 6 | $(1,4)$ | $1/18$ |

Every one of those rays is strictly active at both $(0,1)$ and
$(L,1)$. The same holds at the length-five persistent exceptional
ray $(10,-1,-3)$ with the possible zero-slope gate $(1,3)$.
In the presence of one of these rays a disjoint nonempty row must
therefore be nonpositive on the whole bottom edge, have strictly
positive coin coefficient, and have a still larger position
coefficient. At each of the indicated ties its preactivation is
strictly less than at $(L,1)$ because $p<L$ and $c-1\le L-p$.
Thus none of those ties can be shared.

For all remaining single ties the two projections have the same
strict sign. At the isolated multiple ties every projection is
strictly positive on every mask by the
[finite checks](verify_o8_positive_decision.py). The persistent
rays at lengths five and six have the
[projection table](L56-PERSISTENT-RAYS.md#1-local-equations-and-directions)
with common strict signs except for the already treated gate.
At length four the persistent ray $(16,-1,-4)$ has ties $P=(1,0,4)$
and $N=(1,4,3)$. In units $\varepsilon/(2L^2)$ the unoriented
gradient is $(1,-12,7)+p\alpha P-nN$ with the two activity bits
$p,n$ and $\alpha=(4-3\varepsilon)/\varepsilon>4$.
The $P$ projection is always positive. At a critical direction
with the second row present, (2) therefore fixes the strict sign
of $v_2\cdot P$ and hence the bit $p$. With that bit fixed the
two $N$ projections $-26+13p\alpha-26n$ have one strict sign.

It follows at every such critical direction that the compatible
gradients on a shared tie have a common strict projection sign.
Equation (2) makes its displacement nonzero and gives opposite
signs for that displacement and its actual leading increment.
The same subsequence argument as for (3), keeping the actual
mask fixed along a further subsequence, gives (6) and the decrease
claim. While $s_2\ge r/2$, the shared bits cannot change on the
next step by (6) and the $O(\eta r)$ increment bound.

## 3. Excluding infinitely many entries into agreement

After a late reversal of either row, (5) makes its size
$O(r_n^2)$. Thus both rows cannot reverse on the same late step.
If signs change infinitely often, infinitely many of those changes
make the two signs agree. Pass to such steps $n$ of row 1. Its
strict set is nonempty by the vanishing-row theorem. Orient both
readouts and all labels by the sign of row 2 at $n$. Use $a,H$
in that orientation for row 1, so $a_n<0<a_{n+1}$. The quantity
$B_k$ in (4) is unchanged.

Let $t$ be the first time after $n$ with $s_1>s_2$, or infinity.
Up through the step into $t$ row 2 keeps its sign by (3).
In particular $t>n+1$ on a late tail, by (5) and
$r_{n+1}/r_n=1+O(\eta)$. If the second strict set is nonempty,
its shared bits remain fixed through this time by (6).
If empty, its entire mask is already fixed.

There must be an active shared tie at $n$. Otherwise $B_k=0$
from $n$ up to $t$. If $t$ is infinite this contradicts (5)
since a surviving row has $s_n>0$. If $t$ is finite, then
$B_k\le C r_k^2\le C r_t r_n e^{-c\eta(k-n)}$ for $k\ge t$
by applying (1) from both starts. Hence (5) gives
$r_t/\sqrt2\le S_n\le C r_t r_n$, impossible at late times.

Stop at $m$, the earlier of $t$ and the next pre-step reversal
index of row 1 after $n$. If neither occurs use $m=\infty$.
Up to $m$ the second magnitude decreases by (3). In the case
of two nonempty strict sets $B$ is nonincreasing on $[n,m]$
and
\[
             B_n-B_{n+1}\ge c_*\eta r_n^2,\qquad
             \sup_{n\le k\le m}|E_k|\le C r_n^3              \tag{7}
\]
by (6), (1), (4) and (5). The positive constant $c_*$ may
depend on the smallest positive activation of row 1 at this
particular endpoint. The starting time in the argument can
depend on it, but the step restriction does not.

### The case of an empty second strict set

For the oriented fixed mask of row 2 write $w$ for its limiting
half-gradient. For every active input $x$, $w\cdot x\le0$ by
convergence of that gate to zero and the strict readout sign.
At least one active height is at least $c r_k$ while $k<t$
by the negative level in the vanishing-row proof. During
agreement the correction to $w$ in the actual oriented gradient is
\[
 -\tfrac12\sum_{i\ {\rm active}}\omega_i x_i
             \tanh\big((|a_2|z_{2i}+a z_{1i})/2\big) .
\]
Its projection on every training input is at most $-c r_k^2$
by positivity of all input products, (3) and small logits.
This bound also holds at time $n$ with a smaller constant.
Indeed $|a_n|\le C\eta r_n^2$ by (4),(5), and its adverse
effect on the correction is at most $C\eta r_n^2$.
Thus $B$ is again nonincreasing up to $m$. If any active shared
tie has $w\cdot x<0$, (7) holds as before.

Otherwise all active shared ties are perpendicular to $w$.
Their preactivation changes on the entire future, regardless
of signs of row 1, have absolute value at most
$C\eta r_k(r_k^2+s_{1,k})$, using the zero second activation
row at the limit. By (1),(5), summing to infinity bounds all
such heights for $k\ge n$ by $C r_n^3$. Consequently
$B_k\le C r_n^4 e^{-c\eta(k-n)}$ and (5) improves to
$S_n\le C r_n^4$. The preceding strict correction at $n$
gives a decrease of each active shared height of at least
$c\eta r_n^3$. In this case we therefore have
\[
             B_n-B_{n+1}\ge c_*\eta r_n^4,\qquad
             \sup_{n\le k\le m}|E_k|\le C r_n^5 .            \tag{8}
\]

### The agreeing excursion

Write $E=\sup_{n\le k\le m}|E_k|$,
$D=\sum_{k=n+1}^{m-1}\eta a_k$ and
$A=\sup_{n<k\le m}a_k$. For $m=\infty$ use limiting values
zero at infinity. The sums converge by (1). Along the positive
excursion the polyhedral drift bound gives
\[
          H(v_m)-H(v_{n+1})\ge cD-C\eta A .                  \tag{9}
\]
For detail, assign each step weight $a_k/A$.
If the total of these weights is bounded,
the Lipschitz estimate suffices after increasing $C$. Otherwise
the argument of [the small-logit drift estimate, (23)](REVERSAL-ENDPOINTS.md#6-infinite-reversals-need-a-large-limiting-scalar-curvature)
applies: the actual hidden directions approach the corresponding
oriented half-gradients uniformly, with separator projection
bounded below. For a direct proof by contradiction take segments
with total weight tending to infinity and residual errors tending
to zero. Interpolate on $[0,1]$ with lengths $\eta a_k/D$
and scale hidden displacements by $D$. The limiting Lipschitz
path has separator projection of its velocity bounded below.
Extract extended-real limits of the initial tie preactivations
divided by $D$. The normalized $H$ change is the endpoint
difference of a continuous piecewise linear function with those
shifted tie tests and the same strict linear part. The limiting
velocity is a convex combination of the occupied gradients,
by taking uniform limits of the mask indicator primitives.
Along a tie its normal pairs to zero with velocity almost
everywhere on the tie set. Thus the derivative of that function
is the squared speed, bounded below by a positive constant.
This proves (9) uniformly, first on finite segments, then by
limits. For the empty segment it is immediate.

At the entry (4) and the one-step Lipschitz bound give
\[
       H(v_{n+1})-B_n\ge a_{n+1}/\eta-E ,
\]
since $|a_n|/(2\eta)$ absorbs $C\eta |a_n|$. At the end,
$H(v_m)-B_m\le E$. Indeed use (4) at a reversal, (3) for
row 1 if $m=t$, or convergence at infinity. Therefore
\[
             cD+a_{n+1}/\eta+B_n-B_m\le C\eta A+2E .         \tag{10}
\]
For $n<k<m$ the Lipschitz bound and monotonicity of $B$ show
$H(v_k)-B_k\le E+CD$, hence
$a_{k+1}-a_k\le C\eta(D+E)$. Sum the positive changes of
$a^2$ up to a maximizing time to get
$A^2\le a_{n+1}^2+C(D+E)(D+\eta A)$, so
$A\le C(a_{n+1}+D+E)$. Absorbing in (10) yields
$B_n-B_{n+1}\le C E$. Either (7) or (8) contradicts this at
arbitrarily late entries for the fixed positive step. This proves
eventual strict signs for both rows.

## 4. Reduction to one forced scalar gate

Apply the fixed-sign geometry in
[the two-survivor proof](TWO-BOUNDED-OVERLAP.md#1-classification-before-volume-estimates).
Only balance, vanishing logits and the stabilized signs are needed
for the projection and finite potential tests. At this stage
**retain** the zero-on-slope possibility at $(10,-1,-3)$.
The remaining possibilities for any changing row are precisely
among the five entries of §2 and that additional one, with the
negative readout sign and exactly one recurring gate. Two such
rows are impossible since they are both active at $(0,1)$.
If neither changes we have a null set by the fixed-mask argument.

Take row 1 to be the changing row, with recurring input $X$.
Write $A=|a_1|$, $A_2=|a_2|$, and let $\chi$ be the product of
their eventual signs. Row 2 has a fixed mask. No strict input
of row 2 is tied on row 1. For the five entries this was proved
in §2. At $(10,-1,-3)$ the other tie $(4,2)$ is likewise
strictly negative on any disjoint nonempty row, since
$2-1\le5-4$. For an empty second strict set the assertion
is automatic. Thus the forcing $B$ **into row 2** in (4) is zero.
By §1, $A_2\ge c s_2$ on a tail.

Let $w_2$ be the fixed oriented half-gradient of row 2,
$b_{\rm fix}=\|w_2\|>0$ and $D_2=-w_2\cdot v_2/b_{\rm fix}$.
Then
\[
 \binom{A_2'}{D_2'}=
 \begin{pmatrix}1-\eta C_2&-\eta b_{\rm fix}\\
                    -\eta b_{\rm fix}&1\end{pmatrix}
 \binom{A_2}{D_2}+o_i(\eta A_2).
\]
Indeed its oriented linear form equals $-b_{\rm fix}D_2$ and the
relative errors in §1 tend to zero. For fixed step the direction
tends to the stable eigenline, by the spectral estimate of
[the coupled symmetric proof, §1](COUPLED-SYMMETRIC-RETURN.md#1-coordinates-and-a-spectral-estimate)
with arbitrarily small late errors. The expanding eigenline is
excluded by convergence. Hence for a fixed $\gamma_2$ uniformly
bounded above and away from zero
\[
  A'_2/A_2\longrightarrow d_{\rm fix}=1-\eta\gamma_2,\qquad
  v_2/A_2\longrightarrow -w_2/\gamma_2 .                    \tag{11}
\]
The latter follows by summing future steps, using geometric
domination of the ratios and $\eta/(1-d_{\rm fix})=1/\gamma_2$.

Let $e=X/\|X\|$ and $\tau=\omega_X\|X\|/2$. With off and on bits
the oriented gradients of row 1 are
$w+\alpha\tau e$ and $w-(1-\alpha)\tau e$ as in the
[coupled rational proof](COUPLED-RATIONAL-RETURNS.md).
Here $\alpha$ is as in §2, or $1$ in the persistent case.
Set $b=\|w\|>0$, $D=-w\cdot v_1/b$, $Z=e\cdot v_1$.
One has
\[
     D'=D-\eta A(b+O(r)),\qquad
     Z'=Z+\eta A(\tau c_Z+O(r)),\qquad
                c_Z=\alpha-\mathbf1_{\{Z>0\}} .              \tag{12}
\]
In particular $D\asymp\eta\sum_{k\ge i}A_k>0$ and
$\|v_1\|\le C D$ by summation. For the exceptional case $w$
in units $\varepsilon/(2L^2)$ is $(0,15,-5)$.
For every other row in the table $b>2\tau$ by the same
finite projections as in the two-survivor proof.

### A scalar for the forcing

There is a nonnegative sequence $J$, either identically zero or
a constant positive multiple of $A_2^p$ with $p=2$ or $4$, such that
\[
 B_i=J_i+o_i(D_i+J_i),\qquad
 J'=(\rho+o_i(\eta))J,\qquad \rho=d_{\rm fix}^p .             \tag{13}
\]
Use $p=2$ if $J=0$. Here $B$ is the forcing into row 1.
If no shared gate is active on row 2 take $J=0$. If any active
shared input has $w_2\cdot x_i\ne0$, (11) and the first derivative
of $\tanh$ give (13) with $p=2$ and a strictly positive coefficient.
For a nonempty second strict set, at the fixed mask the
common-sign projection checks of §2 exclude
zero on a shared input, including either fixed bit of the length-four
top tie. Thus only an empty second strict set can leave active
shared inputs all perpendicular to $w_2$.

In that case take any such input $x_i$. Projection of the hidden
increment of row 2 on $x_i$ gives
\[
 \Delta (u_2\cdot x_i)=-\eta(\sigma_i+o_i(1)) A_2^3
                                  +O(\eta A_2 A),\qquad
 \sigma_i=\tfrac14\sum_{l\ {\rm active\ on\ row\ 2}}
       \omega_l(x_i\cdot x_l)[-w_2\cdot x_l/\gamma_2]_+>0.
\]
This uses (11), the exact zero projected half-gradient and
the Lipschitz bound for the logit contribution from row 1.
Some active height has a strictly positive limiting ratio by
the vanishing-row estimate. The increment error summed over
the future is $O(A_2 D)$ by (11),(12). Summing the cubic part
gives gate height
$\eta(\sigma_i+o(1))A_2^3/(1-d_{\rm fix}^3)+O(A_2 D)$ for fixed
step. Substitution into $B$ proves (13) with $p=4$, since
$A_2^2 D=o_i(D)$. Positive coefficients in (13) need no uniform
lower bound: the remainder is taken late at the actual endpoint.

### Comparability on the forced row

Put $\Psi=A+D+J$ and $g=(1-\rho)/\eta$, bounded above and
away from zero. Equations (4),(12),(13) give
\[
 A'=A+\eta[-C_1 A-bD+\tau c_Z Z-\chi J+o_i(\Psi)] .          \tag{14}
\]
Here $\tau c_Z Z\le0$. We claim $A\ge c\Psi$ on a late tail,
with a uniform positive constant. Otherwise choose steps tending
to zero and arbitrarily late states with $A/\Psi\to0$. On
a fixed two-sided time window around each such state use time
spacing $\eta$ and divide $A,D,Z,J$ by the central $\Psi$.
Take states late enough that the relative errors tend uniformly
to zero on the windows. Since $|Z|\le C D$ and
$\Psi'/\Psi=1+O(\eta)$, the linear interpolants are bounded
and uniformly Lipschitz. Take a subsequential uniform limit,
with converging coefficients. It has $A,D,J\ge0$,
$A(0)=0$, $D(0)+J(0)=1$, and
\[
 \dot A=-C_1 A-bD+\tau c_Z Z-\chi J,\qquad
 \dot D=-b A,\qquad \dot J=-gJ,\qquad |\dot Z|\le C A .
\]
The product $c_Z Z$ is a continuous Lipschitz function of $Z$.
At the interior minimum, $\dot A(0)=0$, so $J(0)>0$ and
$\chi=-1$ since $b>0$. But $Z(t)-Z(0)=o(|t|)$ there,
hence $\ddot A(0)=-gJ(0)<0$, a contradiction. This proves
the claim and also $A'/A=1+O(\eta)$.

If $\alpha=1$, an exit from $Z>0$ now has undershoot at most
$C\eta A r$, and the next step restores height at least
$c\eta A$ by (12). The remaining adverse motion is bounded by
$C\sup_{k\ge i}r_k\sum_{k\ge i}\eta A_k=o_i(A_i)$ by (12)
and comparability. There is no further exit on a sufficiently
late tail at fixed step. Thus we may assume $0<\alpha<1$.
Reverse the normal and swap side names if necessary for the
noncentral and odd arguments, sending $\alpha$ to $1-\alpha$.

## 5. A triangular mode estimate including resonance

We isolate the elementary estimate needed at two different
scales. Let $Y=(A,D)$ with positive coordinates,
$q=(1,0)^\top$, $J\ge0$, and $A\ge c(\|Y\|+J)$. Consider a
sequence satisfying
\[
       Y_+=P Y+f J+O(\theta\epsilon A),\qquad
       J_+=(d+O(\theta\epsilon))J .                         \tag{15}
\]
Here $0<\theta\le\theta_0$ and $\epsilon>0$ is small. The real
symmetric $P$ has eigenvalues $\lambda,\mu$ with
$1-\lambda,\mu-1\asymp\theta$, and a unit $\lambda$-eigenvector
$v$ with both coordinates uniformly positive. Also
$1-d\asymp\theta$, $\|f\|\le C\theta$ and
$|\xi|=|v^\top f|\ge c\theta$. All coefficients are constant
along the sequence. Then there is an eigenvector $V$ of
\[
                    P_*=\begin{pmatrix}P&f\\0&d\end{pmatrix}
\]
with first coordinate one and eigenvalue $l=\lambda$ or $d$,
such that on a tail
\[
            (Y,J)/A=V+O(\epsilon),\qquad
                          A_+/A=l+O(\theta\epsilon).          \tag{16}
\]
No lower bound on $|\lambda-d|$ is required.

Indeed put $t=v^\top Y\asymp A$ and $p=J/t$, uniformly bounded.
If $J=0$ use $p_0=0$. Otherwise
\[
 p_+=p\,\frac{d+O(\theta\epsilon)}
                   {\lambda+\xi p+O(\theta\epsilon)} .
\]
Denominators are bounded below for sufficiently small cutoff.
The upper and lower comparison maps, taking the errors at
their extreme values with a common constant, are increasing
on the bounded interval of interest. Outside a band of radius
$K\epsilon$ about $p_*=(d-\lambda)/\xi$, the sign of the drift
is the sign of $\xi(p_*-p)$ and its magnitude is at least
$c\theta\epsilon p$ for large fixed $K$. If $\xi>0$ the band
is invariant at its positive boundaries by the comparison maps,
and any positive sequence remaining outside approaches the band
or zero. More explicitly, outside the band the ratio is separated
from one, so indefinite increase is impossible and indefinite
decrease gives zero. A crossing cannot jump over the band by
monotonicity of the comparisons at the far boundary. If $\xi<0$
each exterior region persists, with the upper one impossible
by boundedness and the lower one tending to zero. The same
comparisons apply when an end of the band is outside the allowed
range, ignoring inaccessible boundaries. Thus eventually
$p=p_0+O(\epsilon)$ with $p_0=0$ or $p_*$.

Put $l=\lambda+\xi p_0$. For a unit $\mu$-eigenvector $w'$
the ratio $u=(w')^\top Y/t$ satisfies
\[
 u_+=\frac{\mu u+(w')^\top f\,p_0}{l}+O(\theta\epsilon).
\]
Since $\mu/l\ge1+c\theta$, backward summation on this bounded
sequence gives $u=(w')^\top f\,p_0/(l-\mu)+O(\epsilon)$.
These two limiting coordinates specify an exact eigenvector
of $P_*$ before normalizing its first coordinate, which is
bounded away from zero by comparability. The ratio in (16)
uses $\|P_*-I\|=O(\theta)$ on the direction error. This proves
the estimate.

## 6. Noncentral and central odd fractions

Now use $Y=(A,D)$, $x=Z/(\eta\tau A)$,
$c_x=\alpha-\mathbf1_{\{x>0\}}$. The one-step ratio bound
and (12) give $|x|\le2$ on a tail. A crossing gives entry
and the absolute value on a noncrossing step decreases within
this interval. More precisely
$\alpha-1-O(\eta)\le x\le\alpha+O(\eta)$.
Put
\[
 L_0=\begin{pmatrix}-C_1&-b\\-b&0\end{pmatrix},
 \quad F_0(x)=\tfrac12(x^2-(2\alpha-1)x),\quad
                          b_0=\alpha(1-\alpha)/2 .
\]
Use the diagonal change of variables of the
[coupled rational proof, §2](COUPLED-RATIONAL-RETURNS.md#2-a-common-decay-exponent-with-third-order-errors),
\[
                 \widehat Y=(I-\eta^2\tau^2 F_0(x)q q^\top)Y.
\]
Indeed $c_x x=F_0(x')-F_0(x)-b_0+O(\eta)$ by (12).
Equations (12)–(14) give (15) for $\widehat Y$ with
\[
 P=I+\eta L_0-\eta^2\tau^2 b_0 q q^\top,\qquad
 f=-\chi\eta q,\quad d=\rho,\quad
                   \theta=\eta,\quad \epsilon=\eta^2 .
\]
All time errors can be taken sufficiently small at fixed step,
including $r_i\le\eta^3$. We use the first coordinate of
$\widehat Y$ for (15). The eigenvalue estimates follow from
$b>0$ bounded below, bounded $C_1$ and the two eigenvalues
of opposite signs of $L_0$. The contracting eigenvector has
both entries uniformly positive. Undoing the change in (16)
yields
\[
 \begin{split}
 A'/A &= 1-\delta+\eta^2\tau^2(b_0+c_x x)+O(\eta^3),
                                      \qquad \delta=1-l\asymp\eta ,\\
 x' &=\frac{x+c_x}{1-d_0+\eta^2\tau^2 c_x x}+O(d_0^3),
                                  \qquad d_0=\delta-\eta^2\tau^2 b_0 .
 \end{split}                                                 \tag{17}
\]
This is precisely the scalar input for
[the physical word counts](COUPLED-RATIONAL-RETURNS.md#3-from-returns-to-physical-word-counts).
For any prescribed $\epsilon'>0$ the logarithmic word rate per
actual step is therefore at most $(1+\epsilon')\delta$ in the
noncentral cases and $(2+\epsilon')\delta$ for $2/3$, after the
countable localizations in that argument. The constants are
uniform since $d_0/\eta$ ranges in a compact positive interval.
Only the scalar count is used, independently of what rate the
companion has.

## 7. The symmetric fraction

Use the [dyadic products](COUPLED-SYMMETRIC-RETURN.md#3-dyadic-translations-in-the-selected-mode)
with the extra forcing coordinate. In the order $(Y,J;Z)$ the
one-step matrix at $\sigma=\operatorname{sgn} Z$ is
\[
 \begin{pmatrix}P_{*,1}&\sigma a_1\\
             \sigma b_1^\top&1\end{pmatrix},\qquad
 P_{*,1}=\begin{pmatrix}I+\eta L_0&-\chi\eta q\\0&\rho\end{pmatrix},
 \qquad a_1=b_1=-\eta\tau(q,0)/2 .
\]
The letters $a_N,b_N$ below denote product columns. At each
fixed step the actual remainder is $o_i(A)$ by (12)–(14).
Use $W_1(\sigma)=\sigma$ and
$W_{2N}(\sigma)=W_N(\sigma)W_N(-\sigma)$ for dyadic $N$.
For $\theta_N=N\eta\le\theta_0$ the product through the word is
\[
 \begin{pmatrix}P_{*,N}&\sigma a_N\\
                 \sigma b_N^\top&d_N\end{pmatrix},\qquad
 P_{*,N}=\begin{pmatrix}P_N&f_N\\0&\rho^N\end{pmatrix},
\]
where $d_N$ denotes a scalar matrix entry. The recursion gives
\[
 \begin{split}
 P_{*,2N}&=P_{*,N}^2-a_N b_N^\top,\qquad
        d_{2N}=d_N^2-b_N^\top a_N,\\
 a_{2N}&=(P_{*,N}-d_N I)a_N,\qquad
 b_{2N}^\top=b_N^\top(d_N I-P_{*,N}).
 \end{split}
\]
The last coordinate of $a_N$ is zero. The first two coordinates
of $a_N,b_N$ agree up to sign and $P_N$ is symmetric by induction.
The full triangular block need not be symmetric.

Write $F_N=\max(\|a_N\|,\|b_N\|)$. Products of matrices
$I+O(\eta)$ differ from the identity by $O(\theta_N)$.
As in (5)–(6) of the dyadic proof,
\[
 F_{2N}\le K\theta_N F_N,\qquad
 \|P_{*,N}-P_{*,1}^N\|+|d_N-1|\le C\eta\theta_N .           \tag{18}
\]
Indeed take $K\theta_0<1/2$ and divide the maximum error
recursion $E_{2N}\le2e^{C\theta_N}E_N+F_N^2$ by $2N$.
In particular $f_N=-\chi\theta_N(q+O(\theta_N+\eta))$.
The symmetric $P_N$ differs by $O(\eta\theta_N)$ from
$(I+\eta L_0)^N$. Its two eigenvalues are separated from
one in the required directions by order $\theta_N$ and its
contracting eigenvector is within $O(\eta)$ of the one for
$L_0$, by projecting the eigenvector equation onto the other
eigenline. Thus all matrix hypotheses of §5 hold with constants
independent of a sufficiently small cutoff.

Assume a tail assembled from $W_N$ blocks, starting with $N=1$.
Time errors through each word are $o_i(A)$ at fixed step, since
there are finitely many levels and $A'/A=1+O(\eta)$. At level
one $|Z|\le2F_1 A$ on a tail as in
[the initial scale argument](COUPLED-SYMMETRIC-RETURN.md#2-the-initial-scale-and-decay).
Use (15)–(16) with $\theta=\eta,\epsilon_1=\eta$. This gives
$A'/A=l_1+O(\eta^2)$ with $\delta=1-l_1\asymp\eta$.
Consequently $A_{i+k}\le C e^{-c\eta k}A_i$.
At level $N\ge2$ we get $|Z|\le C F_N A/\theta_N$ at block
starts. Indeed solve the last row of the product backwards
using $d_N^{-1}\le e^{C\eta\theta_N}$, $|Z|\le C A$ and the
just proved exponential decay. The geometric sum is $O(1/\theta_N)$.
The first three rows therefore give (15) with
$\theta=\theta_N$, $\epsilon_N=F_N^2/\theta_N^2$.
The $J$ equation has separately the relative error in (13).
Take all time errors smaller than the indicated positive scales
by a late reset. Positivity of $F_N$ in this induction follows
from the translation bound below.

Thus at each attained level there is an eigenvector $V_N$ with
first coordinate one, eigenvalue $l_N$ and
$(Y,J)/A=V_N+O(\epsilon_N)$ on actual block starts.
Define $t_N=-b_N^\top V_N$. We have $t_1=F_1$, and when
the next pairing has been attained,
\[
 \|V_{2N}-V_N\|\le C(\epsilon_N+\epsilon_{2N}),\qquad
 t_{2N}=(d_N-l_N)t_N+O(F_{2N}(\epsilon_N+\epsilon_{2N})).
                                                               \tag{19}
\]
The first estimate uses common late starts of the two alignments.
Here $d_N-l_N\ge c\theta_N$ and
$\epsilon_{2N}\le C\epsilon_N$ by (18), including $N=1$.
To clarify the order of induction, before using (15) on the
doubled level, $-b_{2N}^\top V_N=(d_N-l_N)t_N>0$, so $F_{2N}>0$.
Choose $H\ge\max(2,2K/c)$ and shrink $\theta_0$ so
$H(K\theta_0)^2<1/2$. Induction gives
\[
          t_N>0,\quad F_N/t_N\le H^j\quad(N=2^j),\qquad
               H^j\epsilon_N=O(\eta^2)\quad(N\ge2).
\]
Indeed $F_N\le C\eta^2(K\theta_0)^{j-1}$ for $j\ge1$ by the
first factor in (18). This proves the last estimate. In (19)
the relative error is at most $C H^j\epsilon_N$, also small
at $N=1$ since $\epsilon_1=\eta$. Hence
$t_{2N}\ge c\theta_N t_N/2$, proving the induction.

Use $x=Z/(t_N A)$ at each attained level. The jump
$b_N^\top(Y,J)/(t_N A)$ equals $-1+O(\eta^2)$ by these
bounds for $N\ge2$ and is exactly $-1$ for $N=1$.
The base ratio gives $A_{i+N}/A_i=l_1^N+O(\eta\theta_N)$.
With $\beta_N=l_1^{-N}$ the block map therefore satisfies
\[
 x_+=\frac{d_N x-\operatorname{sgn}x+O(\eta^2)}
              {\beta_N^{-1}+O(\eta\theta_N)},\qquad
 x_+=\beta_N(x-\operatorname{sgn}x)+O(\eta\theta_N)
                                     \quad(|x|\le3).
\]
These are exactly the two bounds of
[the pairing proof, §5](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks).
In particular at a late change one enters $|x|\le1+2(\beta_N-1)$.
After a repeat one obtains $|x|\le1/4$ and opposite signs within
each subsequent pair. An alternating tail is already paired.
Thus either there is an eventually periodic word or the induction
reaches the largest dyadic $N$ with $N\eta\le\theta_0$ and bounded
normalized starts there. The multipliers at this last level are
in a compact subinterval of $(1,\infty)$. By the
[weak word estimate](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test)
the logarithmic rate of physical words is at most
$(1+\epsilon')\delta$ for any prescribed $\epsilon'>0$ and
small enough steps. Indeed choose a block count of length $j$
less than $\beta_N^{(1+\epsilon'/2)j}$ at each limiting multiplier.
Closed weak words, compactness and the vanishing error give the
same upper lists in a finite cover with strict slack, as in §6 of
the pairing proof. Each symbol specifies its entire $N$-step word
and $\log(\beta_N)/N=\delta+O(\eta^2)$. Periodic words are
listed separately.

## 8. Volume at the two different rates

The fixed row has hidden distance $O(d_*^n)$ from the hyperplane
$w_2^\perp$ with a rational $d_*=1-\eta\gamma_2+O(\eta^2)<1$
above its late ratios, by (11). The changing row has hidden
distance $O(d^n)$ from $w^\perp\cap e^\perp$ with a rational
$d=1-\delta+O(\eta^2)<1$ above its late ratios, by (12)–(17)
or the symmetric argument and $D\le C A$. All three equations
are homogeneous in the actual hidden variables by balance and
the training tie. The terminal hidden volume on a bounded
localization is therefore $O((d^2 d_*)^n)$.

The [hidden-slice lemma](HIDDEN-SLICE-VOLUME.md) applies with
the displayed $w,w_2$, since $b>2\tau$ and row 2 is fixed.
Its inverse volume cost is bounded by $O((1-D_*\eta^2)^{-3n})$
with a uniform $D_*$, since the activation cap bounds the Gram
matrix even for unbounded families of endpoints. Choose
$\epsilon'>0$ so small that $\epsilon'\delta\le\eta\gamma_2/2$
uniformly. Using the larger word-rate bound of the cases above,
the logarithmic upper rate for the initial hidden volume on a
fixed initial-readout slice is at most
\[
        (2+\epsilon')\delta+2\log d+\log d_*
                             -3\log(1-D_*\eta^2)
        \le -\eta\gamma_2/2+O(\eta^2)<0 .
\]
Use countably many bounded rational balls inside the common
derivative neighborhoods, integer tube constants and starting
times, rational upper rates, mask and orientation choices and
the finite word lists or countable length and weight choices of
the cited counts. The lists and rational bounds on a localization
have the indicated strict inequality for any trajectory supplying
those choices. There is no conditioning on an individual endpoint
or on a real decay exponent. Borel supersets can use the ball,
tube and finite-word tests at all required times. Fubini and
finite-time absolute continuity give nullity. This completes
the proof.

The finite geometric inputs are checked by
`python -B verify_o8_positive_decision.py` with the persistent
projections in [the two-gate tables](L56-PERSISTENT-RAYS.md).
The comparison at sign changes and the estimates with a triangular
forcing coordinate are analytic arguments.

Independent AI review checked the two-rate reduction, resonance
and paired dyadic products. Run `python -B verify_o8_zero_overlap.py`
for the finite geometry, ratio, volume and matrix checks including
240 dyadic products. This does not simulate the limiting event.
