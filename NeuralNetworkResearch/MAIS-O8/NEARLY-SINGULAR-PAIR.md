# O8 — a nearly singular positive-overlap pair

Use the data of [the uniform two-row theorem](UNIFORM-TWO-BOUNDED-ROWS.md)
and the step-scaled limiting activation matrix $Q$ of
[the curvature proof](CONVERGENT-PAIR-CURVATURE.md). Assume
exactly two survivors, finite convergence of their parameters
and $Q_{12}>0$. Denote the two eigenvalues by
$\sigma\le\theta$, independently of the initialization scale.

**Result.** Fix any $K<\infty$. There is a fixed small
$\theta_0>0$ such that at sufficiently small fixed steps
the conclusion of the uniform two-row theorem holds on
\[
                 0\le\sigma\le K\eta,\qquad\theta\le\theta_0.   \tag{1}
\]
Namely this event is null at lengths four and six and has
eventual verdict equal to positivity of the frozen offset at
length five, up to a null set. Rank one is included.

Combining this with [comparable eigenvalues](COMPARABLE-PAIR-SCALES.md)
and [separated eigenvalues](SEPARATED-PAIR-SCALES.md) gives that
conclusion for **every** convergent pair with positive overlap
and sufficiently small step-scaled largest eigenvalue. Indeed
use the comparable case for $\sigma\ge\theta/4$, then choose
$K$ from the separated case and apply this result for the
remaining interval. There is no fixed bound on unscaled
activations. As before the data ranges are
$L=4,5,6$ and $0<\varepsilon<28/55,110/239,16/37$ respectively.

## 1. A tail inequality valid at zero minimum eigenvalue

Use $a$, $A=\|a\|$, $w=u-u_*$, $H$ and $h=\eta H$ from
§1 of the curvature proof. Write
$F=a\cdot h-a^\top Q a/2$. The update on the tail is
\[
 d=a'-a=-Q a+h+e,\quad \|e\|=o_i(A),\qquad
                  \|\Delta w\|\le C\eta A .
\]
Balance gives $\|h\|\le C\eta\|w\|$. The rowwise bound
holds too. All time errors can be made as small as needed
on each fixed trajectory. Constants may depend on $K$ and
the data but are uniform for small cutoffs.

The [block drift (6)](CONVERGENT-PAIR-CURVATURE.md#2-a-drift-estimate-forces-fast-decay)
uses only nonempty masks, convergence and separation of the
training examples. For some fixed block length $T$,
$\sum a\cdot\Delta h\ge\eta^2\sum(k A^2-C\|d\|^2)$.
Since $\|\Delta h\|\le C\eta^2 A$, the identity
\[
 \Delta F=\|d\|^2-d\cdot e-\tfrac12 d^\top Qd+
                         a\cdot\Delta h+d\cdot\Delta h
\]
gives for late complete blocks
\[
           \Delta_{\rm block} F
                   \ge k\sum(\|d\|^2+\eta^2 A^2).             \tag{2}
\]
Here choose $\theta_0\le1/2$ and $\|e\|\le\eta^2 A$.
As $F\to0$, this gives $F_n\le0$ and the same bound on
the entire future sum from $n$ by $-F_n/k$.
Also $-F\le A(\|d\|+\|e\|)$ by substituting for $h$.
Thus (2) gives geometric decay of $-F$ with factor
$1-k\eta$ on these blocks. Group consecutive blocks in
batches of $\lceil1/\eta\rceil$ blocks. Cauchy–Schwarz
and (2) bound the total displacement in a batch by
$C\sqrt{-F_{\rm start}/\eta}$. The successive bounds
decrease geometrically with a uniform ratio below one.
Hence at each sufficiently late $n$
\[
 \|a_n\|^2+\|w_n\|^2\le C(-F_n)/\eta,\qquad
              -F_{n+l}\le C e^{-k\eta l}(-F_n).              \tag{3}
\]
For the second bound use $\Delta F\ge-C\eta^2 A^2$ from
the displayed identity on the incomplete last block,
together with (2). No inverse of $Q$ is needed.

## 2. Fast and slow cones

If $\theta\le K_1\eta$ for a large fixed $K_1$, all limiting
activations are at most $2\sqrt{K_1/\omega_{\min}}$. Invoke
the activation-cap theorem with a further unit of slack.
Take $\theta>K_1\eta$ below, with $K_1$ sufficiently large
depending on $K$. Write $\nu=\eta/\theta$. In an orthonormal
basis of slow and fast eigenvectors $v_s,v_f$ of $Q$ write
$a=xv_s+yv_f$. Use $R^2=x^2+\|w\|^2$. Then
\[
 |R'-R|\le C\eta(R+|y|),\qquad
      |y'-(1-\theta)y|\le C\eta(R+|y|).
\]
On a tail either $R\le C'\nu |y|$ throughout or
$|y|\le C'\nu R$ throughout, for a fixed large $C'$.
Indeed for $r=|y|/R$ between $C'\nu$ and $1/(C'\nu)$
the upper comparison
\[
        r'\le\frac{(1-\theta)r+C\eta(1+r)}
                         {1-C\eta(1+r)}
\]
gives a factor at most $1-\theta/2$. The comparison is
increasing and the lower exit persists. A zero $R$ is allowed
in the fast region. Zero total displacement is excluded off
the finite-time null sets.

In the fast cone, $\|w\|\le C\nu A$ gives
$y'/y=1-\theta+O(\eta^2/\theta)$ and exponential decay
at rate at least $k\theta$. In the slow cone, by (3),
\[
     k R^2\le -F/\eta
      \le C(|x|R+\nu R^2).
\]
Indeed $a^\top Q a/\eta\le K x^2+\theta y^2/\eta$
and the second term is at most $C\nu R^2$.
Thus $|x|\asymp R$, $x'/x=1+O(\eta)$ and
$A_{n+l}\le C e^{-k\eta l}A_n$ by (3).
Let $p=\theta$ on the fast cone and $p=\eta$ on the slow.
In either case $A_{n+l}\le C e^{-kp l}A_n$ and the dominant
readout coordinate in the eigenbasis keeps its sign. In
particular $|h_{j,n}|\le C\eta^2\sum_{i\ge n}|a_{j,i}|$.

Put $c=|(v_s)_1(v_s)_2|=Q_{12}/(\theta-\sigma)>0$.
We will need the bound on the ratio of the nondominant to
dominant eigenbasis coordinates
\[
                 O(c\,\eta^2/(p\theta)).                     \tag{4}
\]
Write $U_n$ for the supremum of this absolute ratio over
the future. The future bound on the two $h_j$ projected
onto the nondominant axis costs $C(\eta^2/p)(c+U_n)A_n$
because $\sum_j |(v_s)_j(v_f)_j|=2c$.
Take also $\|e\|\le c\eta^2 A$. The two absolute multipliers
are separated by at least $\theta/2$. Just as in
[the separated-scale projection](SEPARATED-PAIR-SCALES.md#2-the-selected-eigenline-and-the-smaller-coordinate),
take upper limits of the forward ratio on the slow cone,
or of the rearranged backward ratio on the fast cone.
The dominant multiplier differs from its diagonal entry by
$O(\eta^2/p)$, so
$\lim U_n\le C(\eta^2/(p\theta))(c+\lim U_n)$.
Absorb for small $\nu$ and reset to obtain (4).
Consequently both readout signs stabilize and
$A_j=|a_j|\asymp |(v_{\rm dom})_j| A$. In the fast cone
$A'_j/A_j=1-\theta+O(\eta^2/\theta)$, in the slow cone
$A'_j/A_j=1+O(\eta)$. Indeed the correction in (4) enters
the ratio multiplied by the eigenvalue difference, and the
projected error estimates above apply to each coordinate.

The fixed-sign geometry now applies, with the exceptional
zero slope removed using the individual exponential bounds
exactly as in §3 of the separated proof. Its geometry and
notation give $U=(A_1,A_2)^\top$, $D_j>0$, the diagonal
matrix $B$ of positive projected gradient norms, and the
oriented Gram matrix $G$. The normalized recurring normals
$x_j=Z_j/(\eta\tau_j A_j)$ eventually satisfy
$|x_j|\le2$ with representative interval error $O(p)$.
Also $D_j\le C\eta A_j/p$ by summation.
On the fast cone the proofs of §§3–5 there apply verbatim
with $\lambda=\theta$ and the **smaller** eigenvalue
$\sigma$ allowed to be zero. In detail the fixed-point
equation uses the larger eigenvalue, and its absorption
needs only $\eta/\theta$ small by the decay just proved.
The smaller contracting exponent for the dyadic gap is
at most $\sigma+C\eta$ by the symmetric eigenvalue
perturbation bound on the one-step matrix. This is below
$\theta/2$ for large $K_1$. We supply a common volume
estimate for both cones in §5 below.

## 3. A componentwise estimate on the slow cone

Use the constant symmetric matrix
\[
       P=I-\begin{pmatrix}G&\eta B\\ \eta B&0\end{pmatrix}.
\]
Write $v,f$ for unit slow and fast eigenvectors of $G$,
with $v$ positive. Then $|v_1v_2|=c$.
The contracting eigenvalues of $P$ are $1-d_*$ and
$1-d_f$, where $k\eta\le d_*\le C\eta$ and
$|d_f-\theta|\le C\eta$. Indeed $d_*$ solves
\[
          d_*=\lambda_{\min}(G+\eta^2 B^2/d_*).
\]
For small positive $d$ the right side is at least
$\eta^2\min b_j^2/d$, and at $d=C\eta$ it is at most
$K\eta+\eta\max b_j^2/C$. Use continuity and monotonicity.
Here $b_j=B_{jj}$. The larger solution uses the maximum
eigenvalue. There are exactly two expanding directions,
with multipliers in $(1,1+C\eta]$, by comparison to the
block diagonal matrix and inertia (or eliminate the
invertible cross block by a change of variables).
A unit eigenvector $V$ for $l=1-d_*$ has readout portion
proportional to the positive smaller eigenvector of
$G+\eta^2B^2/d_*$ and hidden portion $\eta B V_U/d_*$.
The readout portion has norm bounded below. In the basis
$v,f$ the added off-diagonal entry is $O(c\eta)$,
so $|f^\top V_U|\le Cc\eta/\theta$ by the fast coordinate
of the eigenvector equation. Also $|f^\top V_D|\le Cc$,
using $f^\top Bv=O(c)$. Thus each entry of $V_U,V_D$
is $O(|v_j|)$ in row $j$.

We use the following observation for $Y=(U,D)$, or with
the first two entries changed by factors $1+O(\eta^2)$.
One may also change $G$ by a diagonal matrix with entries
$O(\eta^2)$, provided its eigenvalues remain nonnegative.
The same bounds hold in the new eigenbasis since the
off-diagonal perturbation there is $O(c\eta^2)$ and the
gap is of order $\theta$. Equivalently use the former
$v,f$ and include the diagonal change in the matrix entries.
Suppose
\[
      Y'=P Y+e_*,\quad |(e_*)_{U_j}|+|(e_*)_{D_j}|
                       \le C\epsilon A_j,\qquad
                                 0<\epsilon\le C\eta^2 .
\]
Then eventually
\[
                      (Y'-lY)_{U_j,D_j}=O(\epsilon A_j).     \tag{5}
\]
Here $P,l,V$ refer to the actual constant matrix including
any such change. Estimates are on the slow cone where
$A'/A=1+O(\eta)$, $\|Y\|\asymp A$ and
$A_{n+i}\le C e^{-k\eta i}A_n$.

Indeed put $E=(I-VV^\top)Y$, so
$E'=PE+\tilde e$, $\tilde e=(I-VV^\top)e_*$.
Each row of $\tilde e$ retains its $O(\epsilon |v_j|A)$
bound. The two expanding projections of $E$ are
$O(\epsilon A/\eta)$ by solving backwards with the future
exponential decay. The fast contracting projection is
$O(\epsilon A/\theta)$ eventually by its forward recurrence
divided by $A'$: the multiplier after division is at most
$1-k\theta$ since $A'/A\ge1-C\eta$. Thus
$\|E\|\le C\epsilon A/\eta$ and
$\|(P-lI)E\|\le C\epsilon A$, retaining the different gaps.

To get the small row at its own scale, let
$F_n=\sup_{i\ge n}|f^\top E_{U,i}|/A_i$. Sum the hidden
error equation backwards using the same decay. Since the
$n$-th velocity on this component is
$-\eta f^\top B E_U+f^\top\tilde e_D$ and
$f^\top Bv=O(c)$, we have
\[
          |f^\top E_{D,n}|\le C(F_n+c\epsilon/\eta) A_n .
\]
The fast readout projection then obeys
\[
 |f^\top E_{U,n+1}-(1-\theta) f^\top E_{U,n}|
                        \le C(\eta F_n+c\epsilon)A_n .
\]
Use the actual larger eigenvalue for $\theta$ if perturbed.
Taking upper limits divided by $A_{n+1}$ gives
$F_\infty\le C(\eta F_\infty+c\epsilon)/\theta$.
Absorb and take a later tail to get
$F_n\le C c\epsilon/\theta$. Hence both $f$ components of
$(P-lI)E$ are $O(c\epsilon A)$. The $v$ components cost
$O(\epsilon A)$ as already proved. This gives (5) in each
row since $|v_j|\ge c$ and $(P-lI)V=0$.

## 4. Switch estimates

For a recurring row use $c_j=\alpha_j-\mathbf1_{\{x_j>0\}}$
with $\alpha_j$ from the fixed-sign classification. The exact
recurrence in these coordinates gives the readout correction
$\eta^2\tau_j^2 c_j x_j A_j$ beyond $P Y$, up to arbitrarily
small time errors relative to the individual $A_j$. In
particular (5) with $\epsilon=\eta^2$ gives
$A'_j/A_j=l+O(\eta^2)$.

For the nonsymmetric cases use also the
[diagonal change of variables](UNIFORM-TWO-BOUNDED-ROWS.md#5-nonsymmetric-rational-switching)
with $\Phi_j(x)=(x^2-(2\alpha_j-1)x)/2$ and
$\nu_j=\alpha_j(1-\alpha_j)/2$. Replacing $A_j$ by
$(1-\eta^2\tau_j^2\Phi_j(x_j))A_j$ adds
$\eta^2\tau_j^2\nu_j$ to $G_{jj}$ and leaves errors
$O(\theta\eta^2 A_j)$ in each row. Indeed the normalized
gate ratio gives $x'_j=x_j+c_j+O(\eta)$ and
$c_j x_j=\Phi_j(x'_j)-\Phi_j(x_j)-\nu_j+O(\eta)$.
Cross terms have size at most $C\theta c\eta^2 A_\ell$
with $\ell$ the other row, which fits since $c A_\ell\le C A_j$.
Fixed rows use no diagonal correction.

Apply (5) to this new system. Undo the diagonal change.
For the new smaller exponent $d_*\asymp\eta$, set
$d_j=d_*-\eta^2\tau_j^2\nu_j$. With arbitrarily late resets,
\[
    x_j'=\frac{x_j+c_j}{1-d_j+\eta^2\tau_j^2 c_j x_j}
                                     + O(\theta\eta^2).
\]
The coefficient $\eta\tau_j/d_j$ stays bounded by the fixed
data and $K$. As $\theta_0$ is decreased the last error is
arbitrarily small compared to $d_j^2$. Thus the
[physical word argument](COUPLED-RATIONAL-RETURNS.md#3-from-returns-to-physical-word-counts)
applies with the error adjustment in
[the separated proof, §4](SEPARATED-PAIR-SCALES.md#4-nonsymmetric-returns).
For precision, on the noncentral returns the accumulated
error over $O(1/d_j)$ steps divided by the entry size $d_j$
is $O(\theta_0)$, absorbed by the fixed slack in the finite
word lists. For the sole central odd denominator three the
second-order constant is at most $1/9$, including the
quadratic coefficient. It is bounded below by a fixed
possibly negative number. The backward reset $d_j+O(d_j^2)$
still leads to strictly increasing forward steps, and the
same forward length bound follows from the upper recursion.
These estimates are uniform for sufficiently small cutoffs.

For the symmetric gate with a fixed companion use §5 of
[the separated proof](SEPARATED-PAIR-SCALES.md#5-one-symmetric-row-without-a-common-time-scale)
with $p_N=Nd_*$ in place of its $N\lambda$.
Use the **uncorrected** $P,l$ here. The selected contracting
multiplier is separated at level $N$ by at least $k p_N$,
since the faster exponent is at least twice $d_*$ for
large $K_1$ and the remaining multipliers exceed one.
The uniform matrix estimate in that proof becomes
$\|P_N-P^N\|+|d_N-1|\le C N\eta^2$ as before, using the same
norm bound $1+C\eta$. Here $d_N$ denotes the scalar normal
entry of the block product, distinct from a row exponent.

The column norm $F_1=\eta\tau_1/2$ need not be small relative
to $d_*$. Instead, by the first doubling formula,
\[
               F_2\le C\theta\eta,\qquad
               F_N\le C\theta\eta\quad(N\ge2)
\]
since $\|I-P\|\le C\theta$ and subsequent factors are at
most $1+C N\eta$. Choose $Nd_*$ below a sufficiently small
fixed cutoff (depending on $K$), so that $N\eta$ is also
small. At level one the translation $T_1$ equals $F_1 A_1$
on the switching row, and $T'_1/T_1=l+O(\eta^2)$ by (5).
For the next translation the exact product identity gives
\[
 T_2/F_1=A_1-(P Y)_{U_1}=(d_*+O(\eta^2))A_1 .
\]
Thus it is positive with positive lower ratio to $A$ on
a tail at fixed positive overlap. No smallness of $F_1/d_*$
is required for the first pairing or the first doubling.

From level two onwards $F_N/p_N\le C\theta_0$. Thus the
relative translation estimates (9)–(12) of the separated
proof apply: the off-line eigencomponents are bounded using
their individual gaps, the term $C F_N^2/p_N^2$ can be
absorbed, and the translation stays positive at each
attained level. The ratio error compared to $l^N$ is at most
$C(N\eta^2+F_N^2/p_N)\le C(\eta+\theta_0^2)p_N$ on a
sufficiently late tail, including the scalar block entry.
Hence the same opposite-pair and weak-word counts hold,
first choosing the duration cutoff and then $\theta_0,\eta$
sufficiently small. This gives logarithmic rate at most
$(1+\xi)d_*$ for any prescribed small $\xi>0$ in this case.

## 5. The slice estimate with a step-scaled cap

The hidden-slice estimate used in
[the earlier proof](HIDDEN-SLICE-VOLUME.md) still has
logarithmic cost $O(\eta^2)$ when the **step-scaled** Gram
matrix $Q$ has norm at most $\theta_0$. We spell out the
uniformity. Use the symbols $K_M,W$ for the half-gradient
and test matrices of that lemma and $A_0$ for its fixed
large coefficient. The linear map is
\[
        a'=(I-Q)a+\eta K_M^\top v,\qquad v'=v+\eta K_M a
\]
on differences, with $W^\top K_M=I$.
In the change of $\|v\|^2-\|a\|^2+A_0\eta a\cdot W^\top v$
the new terms relative to the calculation at $Q=0$ are
\[
  2a^\top Qa-\|Qa\|^2+2\eta(Qa)\cdot K_M^\top v
       -A_0\eta(Qa)\cdot W^\top v-A_0\eta^2 a^\top Q a .
\]
Since $\|Qa\|^2\le\theta_0 a^\top Q a$, these are bounded
below by $-C_{A_0}\theta_0\eta^2\|v\|^2$ by Young's
inequality. Fix $A_0$ and the strict slack of that lemma
at $Q=0$ first, and then decrease $\theta_0$ and $\eta$.
The same comparison holds, with the same order of cost.
Use local derivative balls as before.

Every fixed row supplies one balance hyperplane and every
changing row supplies a second independent gate equation.
The strict rates of [the coupled volume proof](COUPLED-RATIONAL-RETURNS.md#4-hidden-volume-conclusion)
therefore apply, since the common decay exponent is at least
$k\eta$ and inverse volume costs $O(\eta^2)$. Use its countable
localizations, including balls and rational rate slack. The
only case not excluded by these counts has two changing
negative rows at length five, with positive limiting probe
gates and thus the asserted verdict. This proves (1)'s
conclusion. The step-scaled cap, positive overlap and convergence
remain hypotheses, and the result gives no uniform conclusion
for $Q$ of arbitrary size.

## 6. Checks

Two independent AI reviews checked the inverse-free drift,
small row estimates and dyadic translations including the
first doubling. Run `python -B verify_o8_near_singular.py`.
The replay passed 64 exact positive-definiteness checks of
the scaled slice defect and 36 high-precision spectral and
first-doubling examples including rank one. The examples test
matrix identities and inequalities, without asserting that
the matrices occur on training trajectories. The dynamical
and measure conclusions use the classical argument above.
