# O8 — one sufficient step on each closed positive-diversity range

For any rational $0<d\le1$ we give a computable $e(d)>0$ such that
[the length-four width-one selection formula](LENGTH-FOUR-SELECTION.md)
holds for every fixed $\varepsilon\in[d,1]$, every $0<\eta\le e(d)$
and every $\sigma>0$. This makes the existence statement uniform
away from zero diversity. It does not give uniform convergence in
time, or a threshold independent of $d$ down to zero.

Use $B=9$. Compute $p$ by `certificate(4,d)` from
[the earlier step verifier](verify_o8_effective_step.py). Take
\[
 e(d)=\min\{2^{-p},\ d/(1024B^2),\ 1/(512B^3)\}.          \tag{1}
\]
For example $e(1/50)=2^{-32768}$. This is an existence witness.
The proof does not certify comparably good behavior at ordinary
numerical training steps.

### 1. From one-live convergence through alternation

Use $d/16$ as a lower bound on the minimum weight throughout the
[effective block proof](EFFECTIVE-REVERSAL-BLOCKS.md) and the
[curvature argument](REVERSAL-CURVATURE-WINDOW.md). The proofs
only require lower bounds on positive residual masses of active
wrong inputs, on the residual of an input with logit in the unit
range, and on separator projections at a nonempty mask near zero
logit. Total weight remains one. In particular use $d/32$ for
the wrong-input lower bound and $d/64$ for the light-step cutoff.
The corresponding choices and all inequalities for the step are
those checked at $d$. Reducing the light cutoff still ensures that
every active gate on a light step is correct with logit above one.
The apparent use of an exact minimum in the [endpoint proof](REVERSAL-ENDPOINTS.md)
can thus be replaced by this common lower bound. The upper tests
are all monotone in decreasing $\eta$ with the other constants now
fixed. The [alternation proof](ALTERNATION-AND-NULL-FAST-LIMITS.md)
uses $D=\eta^2 B^2/4<1/(512 L^2)$ and gives
$1/(256 L^2)<q=Q_\infty-1<1$ on the surviving reversal event
outside a null set.

### 2. Slopes, isolated rays, and the two curvature ranges

The eventual-sign verdict, tilted barrier, mixed triple-tie
exclusion and middle-range bounds use the explicit condition
$\eta\le1/(512B^3)$ after the preceding reductions.
In the near-critical same-sign argument with unit normal to the
gate, the difference of the two oriented slopes is at least
$d/(2L^2)$ and the larger is at most $B/2$. Consequently the
gap in (5) of [the pair argument](LENGTH-FOUR-NEAR-CRITICAL.md)
is at least $d/(16 B)$, even when another tie has fixed status.
This covers $4\eta B<d/(64B)$ by (1). The remaining strict
inequalities at fixed data concern tail indices, not an additional
lower bound on the distance of a slope or curvature from equality.

There are only eleven isolated rays requiring the
[positive multiple-tie test](POSITIVE-MULTIPLE-TIES.md).
The companion verifier checks both extra step inequalities at
$1/(512B^3)$ over all eleven, including the cases with three
or four ties. The [mixed case](MIXED-FOUR-ELEVENTHS.md) uses
$\eta^2 B^2<10^{-8}$, also true at that upper bound.

### 3. Making the persistent-ray cutoff explicit

Use the notation of [the persistent-ray argument, §§5.1–5.2](SINGLE-TIE-AND-PERSISTENT-RAY.md).
Write $\alpha=4/\varepsilon-3$, $r=C/A$ for the ratio of negative
middle magnitude to positive starting magnitude, and $\kappa=1-q$.
Set
\[
 r_c=29/(29+17\alpha),\qquad r_0=30/(29+17\alpha).
\]
The gap is at least $d/68$ since $29+17\alpha=68/\varepsilon-22$.
Use $1/100$ as the cutoff on $\kappa$.

For $\kappa\ge1/100$ we have $\kappa\ge4\eta B$, so the
[middle-range estimate](PERIOD-TWO-EXCLUSION.md) gives
$|r-q|\le\eta B$ eventually and likewise for the following
one-step ratio. Infinitely many off-to-on entries of the positive
tie at starts would give $q\le r_c+\eta B$ by (18) of the cited
argument. All late ratios would then be below $r_0$ since
$2\eta B<d/68$. This is the required invariant region.

For $\kappa<1/100$, an off-to-on entry gives $r\le r_c+o(1)$.
For $r\le30/46$ the denominator $A_+/A$ in the ratio identity
(5) is eventually above $0.98$ and
$q+\delta_i-\kappa r-r^2>0.55$. Here
$|\delta_i|\le\eta^2 B^2$ directly by the Lipschitz estimate.
Thus at an entry $r_+\le r_c+3\eta^2B^2+o(1)<r_0$.
Once inside, the projection comparison and (17) in the persistent
proof give a ratio numerator bounded above by
$(46-0.55\cdot97)\eta^2(\varepsilon/32)^2+o(1)<0$.
This proves exactly the invariance used there.

For §5.2, in the upper $\kappa$ range the error $\eta B$ in the
two ratios is smaller than $0.01$, well within the gap of $1/4$
to either boundary at the midpoint comparison
$(39-13\alpha)/52$. In the lower range the recurrence gives
$A_+/A\le1+\eta^2 B^2+o(1)<1.01$. When the middle status of
the negative tie is off, (19) gives $r<1.28$, whence
$A_+/C>(0.99-0.01\cdot1.28-10^{-8})/1.28+o(1)>1/2$.
These suffice for (19)–(20) and the subsequent middle comparison.
The linear projection and zero-slope arguments use only the eventual
strict inequalities already established.

Finally, in the equal-norm neutral case the explicit remaining
condition is $966\kappa<112$ at $\kappa=\eta^2(\varepsilon/32)^2
521/2$, implied by (1). All volume arguments fix the step first and
allow their tail times, derivative neighborhoods and word-density
bounds to depend on the individual limit. They require no uniform
lower bound on the curvature gaps. This verifies the stated order
of quantifiers.

### Replay

Run `python -B verify_o8_uniform_step.py`. It checks the numerical
inequalities in Sections 2 and 3, invokes the rational certificate
at $d=1/50$, and uses the exact eleven-ray comparison. For another
rational lower endpoint use `sufficient(Fraction(a,b))` from the
same module with $0<a\le b$. In particular the routine returns a
rational number for the step bound. It is not a time cutoff for
the probability sum.
