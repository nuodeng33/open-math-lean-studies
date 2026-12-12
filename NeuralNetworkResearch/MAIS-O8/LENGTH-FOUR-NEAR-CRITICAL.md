# O8 — length four, one live neuron near the critical curvature

Use the notation and hypotheses of [the two-step exclusion](PERIOD-TWO-EXCLUSION.md)
and [the alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md).
Here $L=4$, $m=1$, and
\[
 0<\varepsilon<28/55,\qquad
 \varepsilon\notin\{4/27,2/11,6/29,8/35,16/45,4/11,12/29,24/53,9/19\}.
                                                               \tag{1}
\]
Use a sufficiently small **fixed** positive step depending on
$\varepsilon$. In addition to the earlier restrictions a finite
slope-gap restriction is specified in Section 2.

**Claim.** Almost surely the readout changes sign only finitely
often under the original Gaussian law. In particular the ordinary
limit exists and equals the
probability of finite training death with positive probe. We give
a classical proof, using the earlier endpoint and mask theorems.
The latter probability is a countable disjoint sum over first death
times. An effective two-sided truncation bound is a separate question.

## 1. Pair identities on an alternating tail

It suffices to treat infinitely reversing trajectories after removing
the earlier null sets. Let $Q=Q_\infty$, $\kappa=2-Q$, so that
$0<\kappa<4\eta B$, and use $\kappa<1/4$. We have convergence to
$(0,u_*)$, $H(u_*)=0$, strict alternation and $\sum_i a_i^2<\infty$
by [the endpoint theorem](REVERSAL-ENDPOINTS.md). The gradients
$h_M$ are as in the preceding notes. We may orient the scalar by
$b=y a$, $y=\pm1$, and write $k_M=y h_M$. For a positive and
the following negative $b$ write the consecutive magnitudes
$A,C,A_+,C_+,\ldots$ and $d=A-C$, $d_+=A_+-C_+$.
The plus subscript denotes the next pair. Write $u,u',u_+$ for
the corresponding hidden states. The exact recurrence in the
alternation theorem shows that consecutive magnitudes have ratios
bounded above and bounded away from zero on a tail. Indeed
\[
 0<A_{i+2}=(r_i+\delta_i)A_i-(1-r_{i+1})A_{i+1}
\]
with $1-r_i\to\kappa>0$, and $r_i+\delta_i$ bounded above and
bounded below by a positive constant. First get an upper bound on
$A_{i+1}/A_i$, then divide the equality by $A_{i+1}$ to get a lower
bound. Constants in all tail estimates may depend on the trajectory.

Let $H_y=yH$. For any occurring mask $M$, $k_M\cdot u_*=0$ and
$H_y(u)=k_M\cdot u$ on its chamber. On a pair beginning with mask
$i$ the equations give
\[
 \begin{split}
 d&=\kappa A+\eta H_y(u)+o(A),\\
 u'&=u+\eta A k_i+O(A^2),\\
 A_+&=(1-\kappa)C+\eta H_y(u')+o(A).
 \end{split}                                                   \tag{2}
\]
If the two steps use the same mask $i$, set $c_i=\eta^2\|k_i\|^2$,
$\lambda_i=c_i-2\kappa$. Then
\[
 \begin{split}
 A_+&=(1+\lambda_i)A+\kappa d+o(A),\\
 u_+&=u+\eta k_i d+O(A^2),\\
 d_+&=(1+\kappa^2+c_i)d+\kappa\lambda_i A+o(A)
 \quad\text{if the next pair also starts on side }i .
 \end{split}                                                   \tag{3}
\]
The last line uses the first line and the change of $H_y$ over the pair. In particular if
$x=d/A$, then on such an unchanged side
\[
 d_+-x A_+=\kappa[(2+\kappa)x-x^2+\lambda_i]A+o(A).        \tag{4}
\]

## 2. A single tie with the two slopes of the same strict sign

For a tied input $X$ with label $y$, use $b=ya$. Orient a unit
normal $e$ to its gate and label the two sides by $m=0,1$ for
$z=e\cdot u<0$ and $z>0$, respectively. Reversing $e$ interchanges
the roles of the masks. In either orientation $k_1=k_0+\tau e$,
$\tau=\omega_X\|X\|/2>0$, and
$H_y=k_0\cdot u+\tau[z]_+$. Take $0<\gamma_0<\gamma_1$ where
$\gamma_i=e\cdot k_i$, reversing the normal if required. Impose
\[
             4\eta B < (1-\gamma_0/\gamma_1)/4           \tag{5}
\]
for all such pairs, a finite strictly positive threshold at fixed
data. We have linear independence by the length-four sector check
in the preceding note.

First, the side at the positive starts stabilizes. If $z<0$ at
a positive start and $z_+>0$ at the next positive start, then
$z'>0$ at the middle and $\gamma_1 C\le\gamma_0 A+O(A^2)$.
Consequently $d/A\ge 1-\gamma_0/\gamma_1-o(1)$ and
$\eta H_y(u)\ge (1-\gamma_0/\gamma_1)A/2$.
At the next start the margin is at least
$(1-\gamma_0/\gamma_1)A/4$ in terms of the original $A$. Indeed
$|\eta\Delta H_y|\le\eta^2 B^2(A+C)$ over the pair. By (5) the
latter is smaller than a quarter of the initial gap times $A$.
Only positivity of $H_y(u_+)$ is needed.

Once $z>0$ and $H_y(u)\ge0$ at a late positive start, the middle
stays on and $d\ge\kappa A/2$. Then $z_+>z$ and $H_y(u_+)>H_y(u)$
by (3). Iterating contradicts convergence. Hence entry into the
positive side at positive starts is eventually impossible.
If those starts all have $z>0$, the middle also has $z'>0$ and
the fixed-mask exclusion applies. Therefore take $z<0$ at every
positive start below.

Call a pair exceptional if $z'>0$. Nonexceptional pairs use mask
zero twice. We show that either the mask becomes periodic of period
at most two, or the trajectory lies in a null set.

### Nonneutral case $\lambda_0\ne0$

Suppose infinitely many exceptional and nonexceptional pairs occur.
On any run of zero masks from step $l$ through step $t$,
\[
                \sum_{j=l}^{t}a_j^2=O(A_l^2+A_t^2).        \tag{6}
\]
For proof, on this run the coordinates $(b,H_y)$ are updated by
the constant matrix with rows $(-(1-\kappa),\eta)$ and
$(\eta\|k_0\|^2,1)$ plus an error $o(|b|)$ on each step leading
to another such state. This follows from the actual readout
coefficient and hidden expansion. The two real eigenvalues are
one strictly above one and one negative, the latter equal to $-1$
only if $\lambda_0=0$. On each eigencoordinate iterate forward for
modulus below one and backward for modulus above one. The finite
sequence Euclidean norm is bounded by a geometric-series constant
times the initial or terminal magnitude plus the error sequence
norm, by the triangle inequality applied to the shifted errors.
Absorb the error on a late tail. The endpoints satisfy
$|H_y|\le C'|b|$ by the ratio bounds and the readout step.
This proves (6) uniformly in run length.

Let $l=k_0-\|k_0\|^2 e/\gamma_0$, so $l\cdot k_0=0$ and
$l\cdot k_1<0$ by independence. Over a pair,
\[
 \Delta(l\cdot u)=\eta |l\cdot k_1| C\,{\bf1}_{z'>0}+O(A^2).
\]
Start at the middle of the last nonexceptional pair before an
exceptional pair. The first step there has error $O(C^2)$ and zero
linear term. From this time on, (6) bounds the sum of squared
amplitudes by a constant times the sum of squares at the future
exceptional middles. Indeed the runs of zero masks between consecutive
such middles have endpoints adjacent to those middles, and the
initial run here has bounded length. Use the consecutive ratio bounds.
Thus the total quadratic error is $o(1)$ times the sum of the future
exceptional middle magnitudes, where the factor tends to zero as
the start moves out. That sum is finite since the projection converges
and errors are summable. As $l\cdot u_*=0$, the chosen middle has
$l\cdot u<0$, hence $H_y=l\cdot u+\|k_0\|^2 z/\gamma_0<0$ there.
But a negative step with this property leads to a positive amplitude
at most $(1-\kappa/2)$ times its own. Both steps up to the next
middle start on side zero, so the net gate change is strictly
negative. This contradicts entry at the next middle.

### Neutral case $\lambda_0=0$

We give a volume argument instead of assuming a rate at a neutral
eigenvalue. Put $x=d/A$ and let $I$ indicate an exceptional middle.
Using $z<0,z_+<0$, the pair equations now read
\[
 \begin{split}
 A_+ &= A+\kappa d+\eta\tau[z']_++o(A),\\
 d_+ &= (1+\kappa^2+c_0)d+\kappa\eta\tau[z']_+
                      -\eta^2\tau\gamma_0 C I+o(A).
 \end{split}
\]
The first additional term comes from $H_y(u')$ and the last from
the extra hidden update in direction $e$. Since
$[z']_+\le\eta\gamma_0 A I+O(A^2)$, for $x\le\kappa$ we get
\[
 d_+-x A_+\le\kappa[(2+\kappa)x-x^2]A
              -(1-\kappa)\eta^2\tau\gamma_0 A I+o(A).       \tag{7}
\]
All ratios are bounded and $A_+/A$ is bounded above and below.
For any fixed $\delta>0$ a sufficiently late $x\le-\delta$
would force $x_+\le x-c_\delta$ for some $c_\delta>0$, perpetually,
contradicting boundedness. Thus $\liminf x\ge0$. On exceptional
pairs $x$ must be bounded below by a fixed positive constant on
a tail, since a subsequence with $x\to0$ would force $x_+$ bounded
strictly below zero by (7). The first equation gives
$\liminf A_+/A\ge1$, and on exceptional pairs $A_+/A\ge1+c'$
eventually for some $c'>0$. As $A\to0$, the exceptional pairs
have upper density zero: sum the logarithmic increments, using
an arbitrarily small negative lower bound on all the other pairs.

At the limiting point the single-step Jacobian for mask $i$ has
absolute determinant $1-\kappa+c_i$, by the block determinant
formula. Since $c_1>c_0=2\kappa$, both determinants are strictly
larger than one. On a bounded neighborhood both analytic extensions
are injective and expand volume by at least some factor $b_*>1$,
by the inverse function theorem and continuity. Restrict to a tail
in this neighborhood with the specified parity. In $n$ pairs there
are at most $\sum_{j\le\delta n}\binom nj$ words with at most
$\delta n$ exceptional pairs. For $0<\delta<1/2$ this is at most
$\exp(n[-\delta\log\delta-(1-\delta)\log(1-\delta)])$, by the
binomial theorem. Choose $\delta$ small enough that the base is
less than $b_*^2$. For each fixed word its initial volume is at
most the volume of the bounded neighborhood times $b_*^{-2n}$ by
injectivity and change of variables. Take the union over words and
let $n$ tend to infinity. Localize to countably many neighborhoods,
tail times and thresholds for the density bound, then use finite-time
absolute continuity. This proves nullity also in the neutral case.

## 3. Opposite slopes at a single tie

Using the original orientation $e=X/\|X\|$, the remaining single ties
have $\gamma_0\le0\le\gamma_1$. This includes possible zero slopes.
These are exactly the weak inequalities in
[the single-tie enumeration](BOUNDED-OFFSETS-AND-DIAGONAL.md).
In (1) its only possible ray is $(33,-3,-11)$ with $X=(1,0,3)$,
$y=1$. The two gradients, in units of $\varepsilon/32$, are
$(-1,-11,0)$ and $(0,-11,3)$. Thus the slopes are strictly opposite,
$\lambda_0<\lambda_1$ and the two gradients have strictly positive
inner product. The positive step always goes strictly away from the
tie. Both steps use the same mask. A change of side from one pair to
the next requires $d\le O(A^2)$ by the formula for $u_+$.

Assume changes recur infinitely often. The
first two lines of (3) hold, and its last line becomes
\[
 d_+=(1+\kappa^2+c')d+\kappa\lambda_i A+o(A),                \tag{8}
\]
where $c'$ lies between $c_i$ and $\eta^2 k_0\cdot k_1$, and hence
is bounded below by a positive constant. Indeed the change of $H_y$
uses the average of the two gradients on the segment between pair
starts. For an unchanged side $c'=c_i$.

Two observations will be useful.

* On a side with $\lambda_i\ge0$, there cannot be arbitrarily late
  $x=d/A\ge\delta>0$. Such a pair keeps the side, and (4) increases
  $x$ by a fixed amount since $x<1$ and $A_+/A$ is bounded. Iterating
  contradicts $x<1$. If $\lambda_i>0$, a late pair on that side with
  $x$ sufficiently close to zero must therefore exit immediately,
  since otherwise (8) forces a positive ratio bounded away from zero
  on that same side. Consequently every late nonexiting pair on a
  side with $\lambda_i>0$ has $d\le-\delta A$ for some fixed
  $\delta>0$.
* If both $\lambda_i\le0$, any late $d\le-\delta A$ propagates with
  strictly increasing absolute magnitude. Indeed (8) gives
  $d_+\le(1+c_*)d$ for a fixed $c_*>0$ and (3) gives $A_+\le A$,
  after absorbing the errors. This is impossible at a converging
  endpoint. An exit from side zero forces just such a negative ratio
  on the next pair by $\lambda_0<0$ and $d\le O(A^2)$.

It remains to treat $\lambda_1>0$. Use
$l=k_0-\|k_0\|^2 X/(k_0\cdot X)$.
In the same units $l=(121,-11,366)$ and $l\cdot k_1>0$.
Every input has $l\cdot x_j>0$. On each step the correction to the
linear displacement along $l$ is strictly negative: the hidden
update is its zero-logit term minus $\eta a^2$ times a sum of active
inputs with strictly positive coefficients. Thus over a pair
\[
 \Delta(l\cdot u)\le\eta (l\cdot k_1)d\,{\bf1}_{i=1}.        \tag{9}
\]

For $\lambda_0\ge0$ an exit from side one with $d>0$ would have
$d=O(A^2)$ and force a strictly positive ratio on side zero by (8),
contradicting the first observation. Thus (9) is nonpositive on
the late tail. For $\lambda_0<0$, an exit from side zero forces
the next ratio to be strictly negative and bounded away from zero.
Hence any side-one exit with $d>0$ cannot be the first pair of that
side-one run. Its preceding pair on side one was nonexiting and
had $d_{\rm prev}\le-\delta A_{\rm prev}$ by the first observation.
This dominates the exiting $O(A^2)$ positive term in (9), since
successive pair magnitudes have bounded ratios. The charges are
disjoint. Thus between successive visits to side zero the net
change of $l\cdot u$ is nonpositive in either case.

At late side-zero visits $l\cdot u\ge0$ since its limit is zero.
Here $H_y(u)=l\cdot u+\|k_0\|^2 X\cdot u/(k_0\cdot X)>0$.
Equation (2) gives $d\ge\kappa A/2$, excluding an exit. This
contradicts recurring changes and finishes the single-tie proof.

## 4. The persistent multiple tie

Under (1) the only balanced multiple-tie ray with nonempty strict
active set is $(16,-1,-4)$. Use pairs starting with $a=A>0$.
Write $P=(1,0,4)$, $Z=(1,4,3)$, $Y=P\cdot u$, $V=Z\cdot u$
with statuses $p,z$. Put $\sigma_0=\varepsilon/32$,
$\alpha=(4-3\varepsilon)/\varepsilon>4$. As in the two-step proof
\[
 h_{pz}=\sigma_0[(4+\alpha p)P-(3+z)Z],\quad
 H=\sigma_0[(4+\alpha p)Y-(3+z)V].
\]
The projections of $h_{pz}/\sigma_0$ on $P,Z$ respectively are
$29+17\alpha p-13z$ and $-26+13\alpha p-26z$.

At a late positive start, $p=1$ and $H\ge0$ cannot coexist.
Indeed $d\ge\kappa A/2$ and the first step increases both gates.
Thus $p'=1$, $z'\ge z$, and
\[
 u_+-u=\eta[d h_{1z}+C\sigma_0(z'-z) Z]+O(A^2).
\]
Both projections increase strictly. So does $H$, since its two
possible slopes along the segment between starts are $h_{10}$ and
$h_{11}$, both strictly positive on $Z$ and having strictly positive
inner products with both $h_{10},h_{11}$. The latter follows from
$h_{10}=h_{11}+\sigma_0 Z$. This would persist and contradict
convergence.

Entry to $p=1$ at positive starts from $p=0$ is therefore impossible
on a late tail. Such entry requires $p'=1$, since a negative step
decreases $Y$. The first step from $p=0$ increases $Y$ by at most
$29\eta\sigma_0 A+O(A^2)$ and the second decreases it by at least
$(16+17\alpha)\eta\sigma_0 C+O(A^2)$. Hence
$C/A\le29/(16+17\alpha)+o(1)<1/2$ and (2) gives
$\eta H(u)\ge A/5$. The pair changes $\eta H$ by at most
$\eta^2 B^2(A+C)$, so $H(u_+)>0$. If $p=1$ at every late positive
start, $H<0$ at those starts forces $z=1$, and the middle retains
both gates, a fixed mask. Therefore assume $p=0$ at all positive
starts.

The following concave function resolves the two remaining gates
simultaneously:
\[
       F(Y,V)=Y+\min\{29V/26,\,16V/52\}.
\]
Use the slope at the pre-step state. Its linear functional on $u$
is $P+bZ$ with $b=29/26$ if $z=0$, $b=16/52$ if $z=1$.
It annihilates $h_{0z}$, and has strictly positive product with
$h_{1z}$. The latter can occur only on a negative step. The
logistic correction is strictly negative on $P+bZ$ at every step.
Concavity therefore makes $F$ strictly decreasing. Its limit is
zero, so it is positive. Since $Y<0$ at positive starts this forces
$V>0$ there. At a middle with $p'=0$ the same argument gives
$V'>0$. At a middle with $p'=1$ the negative step decreases $V$
strictly since $\alpha>4$ and ends at $V_+>0$, again giving $V'>0$.

Thus $z=1$ at all steps. At any middle with $p'=0$, $H(u')<0$.
The next positive amplitude is at most $(1-\kappa/2)C$, and
the steps from this middle and the next positive start both use
$h_{01}$. The net change in $Y$ to the next middle is strictly
negative. Such a middle would recur perpetually with decreasing
negative gate, a contradiction. The only remaining masks therefore
alternate between $(0,1)$ and $(1,1)$, excluded almost surely by the
two-step theorem.

## 5. Conclusion

Take the original Gaussian initialization of any positive scale.
The restrictions on the step are those of the cited effective
one-live and curvature arguments, (5) over finitely many same-sign
single ties, and $4\eta B<1/4$. They depend only on the data.
The three arguments cover all balanced endpoints with a nonempty
strict set under (1), since the only endpoints with no ties already
have fixed masks. Infinite sign changes therefore have probability
zero. Applying [the eventual-sign verdict](ALL-DIVERSITY-ORIGIN-MASKS.md)
gives
\[
 \lim_{k\to\infty}q_\varepsilon(k;1,\sigma,4,\eta)
 =\sum_{t=0}^\infty \Pr\{\text{first training death at }t,\
                                  f_t(X_{\rm probe})>0\}.
\]
Here training death means that no training gate is active. A positive
probe at that time remains positive. The terms are disjoint and
are finite-time Gaussian integrals. This is an exact probability
representation, with no claim here of a computable convergence
modulus. The argument is confined to the stated parameters.

## 6. Reproducing the finite parts

Run `python -B verify_o8_near_critical.py` with SymPy. It checks the
pair and neutral ratio identities, the signed projection on the
single-tie ray, both slopes of the concave function, the list of
exceptional parameters and the symbolic two-step determinant.
For $\varepsilon=1/50,1/5,1/2$ the minimum positive gaps
$1-\gamma_0/\gamma_1$ in (5), scanning all nonempty same-sign
sectors, were $1/1980,1/180,1/60$ respectively. For each one,
$\eta=2^{-32768}$ and all smaller positive steps pass the combined
sufficient tests. These very conservative witnesses do not certify
a larger practical step. The arithmetic replay alone does not prove
the asymptotic or null-set arguments.
