# O8 — simultaneous rational returns of bounded interacting units

Use the original positive-diversity model on a prescribed terminal
ball for a fixed number $s\ge1$ of surviving units. The step is
positive, fixed, and sufficiently small depending on the data,
radius and separation bounds below. Work on a nonstationary
convergent tail as in [the angular argument](BOUNDED-ANGULAR-MODES.md).
Finite-time ties and zeros are discarded under an absolutely
continuous law.

## 1. Hypotheses

Write $r_i$ for total distance from the limiting parameters at
time $i$. Assume fixed eventual readout signs $s_j$, with positive
magnitudes $A_j=s_j a_j$ satisfying $A_j\ge\kappa r_i$ for
some fixed $\kappa>0$ on the tail. Each unit has either a fixed
mask or exactly one recurring gate. In a recurring unit its
gate has label $-s_j$ and the limiting oriented half-gradients
are
\[
  k_{j,0}=w_j+\alpha_j\tau_j e_j,\qquad
  k_{j,1}=w_j-(1-\alpha_j)\tau_j e_j,\qquad e_j\perp w_j ,
\]
where $e_j$ is the unit gate normal, $\tau_j$ is the positive
jump magnitude and $\alpha_j\in(0,1)$. The labels 0 and 1
correspond to negative and positive preactivations. The
orientation multiplies each gradient by $s_j$. On a fixed mask
take $w_j$ equal to its oriented half-gradient. Assume all
$w_j\ne0$ and the strict gap in
[the hidden-slice estimate](HIDDEN-SLICE-VOLUME.md), namely
$\max_l\|k_{j,l}-w_j\|<2\|w_j\|$.

Take $C$ to be the activation Gram matrix in the angular proof
conjugated by $\operatorname{diag}(s_j)$. Put $B=\operatorname{diag}
(\|w_j\|)$ and
\[
                  L=\begin{pmatrix}-C&-B\\-B&0\end{pmatrix}.
\]
Assume a fixed positive lower bound on its spectral gaps, including
multiplicities, so that all eigenvalues are simple. All are
uniformly separated from zero by invertibility and compactness of
the bounded Gram family. For two units it suffices that the
absolute off-diagonal overlap be bounded below: in an eigenvector
of eigenvalue $-\gamma\ne0$, the upper part is in the kernel of
$\gamma^2 I-\gamma C-B^2$, of dimension at most one by its
off-diagonal entry. The lower part is then determined. Symmetry
and compactness give the gap.

**Theorem.** Suppose the recurring fractions are rational in
lowest terms $p/q$ and $|2p-q|>1$ for every one of them.
Then the basin under these hypotheses is null. A second case
with the same conclusion has just **one** recurring fraction
with $|2p-q|=1$, $q\le23$, and at least one fixed companion.
Other recurring fractions in this second case must satisfy
$|2p-q|>1$. There is no independence assumption on the input
sequences to the different gates.

## 2. A common decay exponent with third-order errors

Balance at the endpoint gives $w_j\cdot u_{j,*}=0$ on either
kind of unit. Define
\[
 D_j=-w_j\cdot u_j/\|w_j\|,\quad Y=(A,D),\qquad
 x_j=\frac{e_j\cdot u_j}{\eta\tau_j A_j},\quad
 c_j=\alpha_j-\mathbf1_{\{x_j>0\}}
\]
where $x_j,c_j$ are used only on recurring units. By reversing
the chosen normal and swapping the side names we may always
assume $p/q>1/2$. The signed half-gradient then has the same
form with fraction $1-\alpha_j$ if reversed. The expansion of
the update in §1 of the angular proof gives
\[
 \begin{split}
 Y'&=(I+\eta L)Y+\eta^2 P(x)Y+O(\eta r_i^2),\\
 R_j x'_j&=x_j+c_j+O(r_i),\qquad R_j=A'_j/A_j ,
 \end{split}                                                 \tag{1}
\]
where the diagonal $P(x)$ has entries $\tau_j^2 c_j x_j$ on
recurring readouts and zero elsewhere. Indeed the normal component
of the oriented hidden step is $\eta A_j(\tau_j c_j+O(r_i))$.
We have $\kappa r_i\le\|Y\|\le r_i$ and $R_j=1+O(\eta)$
by the original bounded linearization, even before bounding $x_j$.
Every $x_j$ is eventually bounded by two. A crossing gives entry
to this interval, and each noncrossing step therein decreases
absolute value by at least half the smaller translation magnitude
until the next crossing. In particular on a tail,
\[
        \alpha_j-1-O(\eta)\le x_j\le\alpha_j+O(\eta).
\]

The following removal of the oscillatory diagonal term is essential
for controlling whole return words, whose lengths grow with
$1/\eta$. Put
\[
 F_j(x)=\tfrac12(x^2-(2\alpha_j-1)x),\qquad
 b_j=\alpha_j(1-\alpha_j)/2 .
\]
Since $x'_j=x_j+c_j+O(\eta)$ on a late tail, the identity
$c_j^2=(2\alpha_j-1)c_j+\alpha_j(1-\alpha_j)$ gives
$c_jx_j=F_j(x'_j)-F_j(x_j)-b_j+O(\eta)$.
Define $\Phi(x)$ by the same diagonal convention as $P$ with
entries $\tau_j^2 F_j(x_j)$ and let $P_0$ have entries
$-\tau_j^2 b_j$. With $\widehat Y=(I-\eta^2\Phi(x))Y$,
(1) yields
\[
 \widehat Y'=(I+\eta L+\eta^2 P_0)\widehat Y
                              +O(\eta^3\|\widehat Y\|).       \tag{2}
\]
Take a tail with $r_i\le\eta^3$ so the scalar-normal error in (1)
also has third order. All constants may depend on
the fixed finite mask data, which include only finitely many
choices of fractions at fixed diversity.

### Separation of a single mode

For clarity, on a tail satisfying (2), the direction of
$\widehat Y$ is within $O(\eta^2)$ of one fixed eigenline of
$L+\eta P_0$ on all sufficiently late steps. The matrix is
symmetric with a uniform gap for small $\eta$. At each spectral
cut take the ratio $t$ of the norm on the faster-growing subspace
to that on its slower-growing complement. For the unperturbed
step let $a>b>0$ be respectively the smallest and largest
multipliers on these two subspaces. They are $1+O(\eta)$
with $a-b\ge g\eta$ for some fixed $g>0$. Thus for a data
constant $K$,
\[
            t'\ge\frac{at-K\eta^3(1+t)}
                          {b+K\eta^3(1+t)}
\]
whenever the numerator is positive, including by limit at infinity.
On $H\eta^2\le t\le1/(H\eta^2)$ for large fixed $H$, the right
side is at least $(1+g\eta/4)t$. It is increasing in $t$, so the
region above this interval persists. Each cut is therefore
eventually either below or above the interval. Nested cuts and
simplicity give the claimed line. Its eigenvalue must be
$-\gamma<0$, or else the norm would grow. Here $\gamma$ stays
uniformly in a compact subinterval of $(0,\infty)$.

The direction of $Y$ obeys the same $O(\eta^2)$ bound. Since
each $A_j$ is comparable to $\|Y\|$, projecting (1) onto that
readout gives
\[
 R_j=1-\eta\gamma+\eta^2\tau_j^2(b_j+c_jx_j)+O(\eta^3)
\]
for recurring units, and $R_j=1-\eta\gamma+O(\eta^3)$ for
fixed ones. In particular, writing $\delta=\eta\gamma$ and
$d_j=\delta-\eta^2\tau_j^2 b_j$,
\[
 x'_j=\frac{x_j+c_j}{1-d_j+\eta^2\tau_j^2 c_jx_j}
                     +O(d_j^3),\qquad d_j=\delta+O(\eta^2). \tag{3}
\]
The constants $\gamma,d_j$ do not change along the trajectory.
The remainders need not be autonomous or independent.

## 3. From returns to physical word counts

We need counts in **actual steps** because different units need
not return at the same times. The only dynamical inputs in this
section are the bounded representative interval after (1) and
the scalar recurrence (3). Constants are uniform for $\gamma$
in its compact range. Given any fixed $\epsilon>0$, after
countable localization the exponential rates (natural logarithm
of word count divided by physical length, taking upper limits)
are at most
\[
      (1+\epsilon)\delta\quad (|2p-q|>1),\qquad
      (2+\epsilon)\delta\quad (|2p-q|=1,\ q\le23).
                                                               \tag{4}
\]
We detail the localization to keep arbitrarily varying phases
from contributing an extra exponential factor.

### Noncentral fractions

Use [the rotation section, §§3–4](RATIONAL-SWITCH-RETURN.md#3-a-return-section-near-a-rational-rotation)
with its $r,d,k$ replaced by $q,d_j,\eta\tau_j$.
It applies to (3): its estimates use only bounded third-order
local errors and the representative interval. The latter also
follows with error $O(d_j)$ by comparability. Let $M>1$ be
the fixed rational return slope of that section. A return
takes $(\log M)/d_j+O(1)$ steps, and its integer label fixes
the physical word and length after fixing
$N_0=\lfloor(\log M)/(qd_j)\rfloor$. Fix a limiting phase.
The weak word rate gives a block of $l$ returns with count
$V_l<M^{(1+\epsilon/4)l}$. A phase neighborhood and a sufficiently
small step give the same upper list by the closed-word argument
there. Take a finite cover. Specify the list, $N_0$, and a finite
initial offset to the first entry. A fixed finite initial word
can also be specified.

The lower duration per return is an integer
$D_*=(\log M)/d_j+O(1)$, obtained by using $N_0$ minus the
uniform integer slack in the full-block count. For a physical
word of length $n$ there are at most $n/(lD_*)$ complete blocks
and one more possibly truncated block. The latter can always
be completed on the infinite path. Thus a polynomial factor
times $V_l^{1+n/(lD_*)}$ suffices for its count. This gives
the first bound in (4) for small enough step.

### Central odd fractions with small denominator

Use [the odd argument, §§2–4](ODD-SWITCH-RETURN.md#2-the-two-words-at-zero),
with the same replacements. Here the ratio $\eta\tau_j/d_j$
is bounded but may exceed $1/2$. The second coefficient $\theta$
in (2) of that note has a uniform upper bound strictly below one
for $q\le23$, and a finite lower bound which may be negative.
The positive-block expansion, the two possible departure types
and the reset $d_j+O(d_j^2)$ after a backward segment all still
hold. In particular two consecutive backward segments remain
impossible since from that reset the drift is at least a positive
constant times $d_j^2$ until forward departure. The first entry
argument from a negative value within half a grid spacing uses
only the first-order terms.

With $d=d_j$, replace the previous positive-block upper estimate
by $T_+(z)\le(1+qd+C d^2)z+C d^2$ for $z>0$. Hence from
$z\le d+O(d^2)$ the value after $n$ such blocks is at most
$C' d(1+qd+C d^2)^n$. Any forward segment has at least
\[
             n_{\min}=\frac{\log(1/d)-O(1)}{qd+O(d^2)}
\]
complete blocks. Weight words of length $n$ by $\exp(-\lambda n)$
for a rational $\lambda$ between $(2+\epsilon/4)d$ and
$(2+\epsilon/2)d$. The sum of forward weights is
$O(d^{1+\epsilon/4})$ and the sum of backward weights is
$O(1/d)$ by geometric summation. Thus the sum of weights of
groups through the next forward departure is less than one
for small steps, since at most one backward segment intervenes.
Specify also the integer lower bound for the forward count,
a first reset time and any initial prefix. The sum of weights of
all concatenations of full groups is finite by a geometric
series. An unfinished group of length at most $n$ has at most
polynomially many prefixes of that length bound: it consists of
runs of one prescribed rotation word, at most one negative word
and a bounded prefix at departure. Therefore the total count at
length $n$ is at most a polynomial times $\exp(\lambda n)$.
A tail without further departures is periodic and can be listed
separately. This proves the second bound in (4).

## 4. Hidden-volume conclusion

Write $b$ for the number of recurring gates, $a$ for the number
of central odd ones ($a=0$ or $1$). Multiplication of the
per-unit counts, even allowing inconsistent combinations, gives
rate at most $(b+a+b\epsilon)\delta$. Here $s>a$. Fix
$\epsilon>0$ small enough that $s-a-b\epsilon>0$.
The hidden endpoint lies in a fixed subspace of codimension
$s+b$. There is one equation from each $w_j$ and an additional
independent one from each recurring normal. These equations use
different hidden blocks for different units. By the ratio bounds
and comparability of all readouts, distance to the subspace at
time $n$ is $O(d_*^n)$ for a rational
$d_*=1-\delta+O(\eta^2)<1$ chosen strictly above the tail
ratios. We can specify this rational and a tube constant as
part of the countable localization.

On a fixed initial-readout slice the logarithmic upper volume rate
from [the hidden-slice lemma](HIDDEN-SLICE-VOLUME.md) is at most
\[
 (b+a+b\epsilon)\delta+(s+b)\log d_*
                  -\tfrac{3s}2\log(1-D\eta^2)
 \le -(s-a-b\epsilon)\delta+O(\eta^2)<0 .
\]
Here the word-rate bound refers to the **whole localized list**.
In applying the displayed estimate, the integer duration bound
and block list (or rational $\lambda$) are fixed on the
localization. Their numerical rates satisfy (4) for any one
trajectory there. The same observation applies to the upper
bound $d_*$. There is no union over fixed real eigenvalues or
endpoints. Fubini, countable unions and finite-time absolute
continuity give the theorem.
