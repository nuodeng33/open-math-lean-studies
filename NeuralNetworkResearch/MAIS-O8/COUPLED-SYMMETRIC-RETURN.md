# O8 — one symmetric switching gate with coupled readouts

Consider the original simultaneous logistic update with fixed finite
width, length $L\ge4$ and $0<\varepsilon\le1$. Remove training-dead
units on a tail. Write $m\ge1$ for the number of survivors. Assume
the surviving parameters converge to $(0,u_*)$ with balanced
hidden limits in a fixed bounded set. This convergence follows in
particular under the radius and step hypotheses of the
[bounded convergence theorem](MULTI-LIVE-BOUNDED-CONVERGENCE.md).
Set
\[
 r_i^2=\|a_i\|^2+\sum_{j=1}^m\|u_{j,i}-u_{j,*}\|^2 .
\]
Fix $\kappa>0$. Suppose that on a tail the readouts have fixed
strict signs $s_j$ and satisfy $A_{j,i}=s_j a_{j,i}\ge\kappa r_i$.
For two survivors the [angular argument](BOUNDED-ANGULAR-MODES.md)
gives these properties under its radius and step hypotheses when the
unoriented overlap is bounded below by a positive constant.

Suppose exactly one training gate changes status infinitely often,
at input $X$ of unit 1. Other gates, including other limiting ties,
have fixed status on a tail. The oriented half-gradient of a unit
on a mask is
\[
                k_j=\tfrac12 s_j\sum_{l\ {\rm active}}
                                  \omega_l y_l x_l .
\]
Take the symmetric case. With $e=X/\|X\|$ and
$\tau=\omega_X\|X\|/2$, the two half-gradients are
\[
            k_{1,\sigma}=w_1-\sigma\tau e/2,\qquad
            w_1\perp e,\qquad \sigma=\operatorname{sgn}(u_1\cdot X).
                                                               \tag{1}
\]
This is $\alpha=1/2$ with $s_1 y_X=-1$. Equal and opposite slopes
with $s_1 y_X=1$ point strictly away from the gate on both sides
on a late tail, precluding recurrence. Set $w_j=k_j$ for $j>1$.
Every $w_j$ is nonzero. Indeed its product with $(0,-1,1)$ has
sign $s_j$ by the strict separation of the training data, since
the fixed survivor masks are nonempty and $w_1$ averages the two
masks. Balance and the tie imply
\[
          w_j\cdot u_{j,*}=0,\qquad e\cdot u_{1,*}=0 .
\]

Define the oriented Gram matrix and a symmetric $2m$ by $2m$ matrix
\[
 C_{jl}=\tfrac14 s_js_l\sum_p\omega_p
       [u_{j,*}\cdot x_p]_+[u_{l,*}\cdot x_p]_+,\qquad
 B=\operatorname{diag}(\|w_j\|),\qquad
 \mathcal L=\begin{pmatrix}-C&-B\\-B&0\end{pmatrix}.
\]
In particular $C$ is positive semidefinite. Assume the eigenvalues
of $\mathcal L$ are simple with pairwise distances at least a
fixed $g>0$.

**Theorem.** For every sufficiently small fixed positive step, the
indicated basin has measure zero under any absolutely continuous
initialization. The step bound is common for the fixed data, endpoint
bound, $\kappa$ and $g$. More generally the estimates are uniform on
compact data families with these gaps and positive lower bounds for
$\tau$ and $\min_j\|w_j\|$. Nullity is for each fixed choice of the
training data and step. In the volume argument the endpoint moves,
while the masks, input, weights and orientations are fixed.

In fact only the switching readout needs the stated sign and
comparability condition. For a companion with fixed mask one can
choose $s_j$ arbitrarily and use $A_j=s_j a_j$ as a signed
coordinate throughout. All lower bounds below use $A_1$ alone.

The proof uses [symmetric dyadic words](SYMMETRIC-SWITCH-RETURN.md).
With companions, the switching readout need not belong to the
fastest decaying mode. The size of a translation in its actual
mode must be controlled separately from the full coupling norm.
For volume we use opposite pairs of steps, which also removes the
single-step angle restriction of the
[hidden-slice estimate](HIDDEN-SLICE-VOLUME.md).

## 1. Coordinates and a spectral estimate

Discard the null sets of finite-time gate ties and readout zeros by
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md).
Suppress time indices on single steps. Put
\[
 D_j=-w_j\cdot (u_j-u_{j,*})/\|w_j\|,\quad
 Y=(A,D),\quad Z=e\cdot(u_1-u_{1,*}),\qquad q^\top Y=A_1
\]
where $q$ is the first coordinate vector. We have
$\kappa r\le A_1\le\|Y\|\le r$ and $|Z|\le r$. The two analytically
extended updates fix the endpoint. Their first-order parts give
\[
 \binom{Y'}{Z'}=C_1(\sigma)\binom{Y}{Z}+O(\eta r^2),\qquad
 C_1(\sigma)=
 \begin{pmatrix}I+\eta\mathcal L&\sigma a_1\\
               \sigma b_1^\top&1\end{pmatrix},\qquad
 a_1=b_1=-\eta\tau q/2 .                                    \tag{2}
\]
Here $a_N,b_N$ with a word-length subscript denote matrix columns,
distinct from the network readouts. In fact the readout increment
divided by $\eta$ has linear part
$-CA-BD-\sigma(\tau/2)q_A Z$, with $q_A$ the first readout
basis vector. The hidden increments divided by $\eta$ have linear
parts $A_j k_j$. The coefficient of $C$ follows from the sigmoid
derivative at zero. All omitted hidden coordinates enter only
the remainder. Bounds on the analytic extensions are uniform near
the bounded endpoints.

We record a spectral estimate for a nonzero sequence
$y'=P y+f$, $\|f\|\le\delta\|y\|$, with fixed symmetric $P$ of
spectrum in $[1/2,2]$ and simple gaps at least $c\theta$.
When $\delta/\theta$ is sufficiently small and positive, on a
tail $y/\|y\|$ stays within $O(\delta/\theta)$ of one eigenline.
To see this, order the eigenvalues increasingly and split between
any consecutive $\lambda_j,\lambda_{j+1}$. Let $t$ be the ratio
of the norm in the upper group to the norm in the lower group,
allowing infinity. For $t\ge h=K\delta/\theta$, with $K$ a
sufficiently large fixed constant,
\[
 t'\ge\frac{\lambda_{j+1}t-\delta(1+t)}
                {\lambda_j+\delta(1+t)} .
\]
The numerator is positive there. The right side increases in $t$,
including by continuity at infinity, and exceeds
$(1+c'\theta)t$ on $[h,1/h]$ for a fixed $c'>0$. Indeed the
numerator minus $t$ times the denominator is at least
$c\theta t-\delta(1+t)^2$, and $(1+t)^2/t\le4/h$ there.
Thus eventually $t<h$ forever or $t\ge1/h$ forever.
The finitely many nested splits leave one coordinate with both
remaining groups of relative size $O(h)$. This proves the estimate.
When $q^\top y\ge\kappa\|y\|$, the unit eigenvector is uniquely
oriented toward $q$ and has $q$-coordinate at least $\kappa/2$
for sufficiently small errors.

All constants below are uniform for the data of the theorem.
An estimate on a late tail allows the starting time to depend
on the trajectory and the actual positive step. The matrix
$\mathcal L$ is invertible since $B$ is invertible. Its eigenvalues
have absolute value between fixed $g_0>0$ and $G_0<\infty$ by
compactness.

## 2. The initial scale and decay

Let $F_1=\eta\tau/2$. By (2), $A_1'/A_1=1+O(\eta)$, and for
$x=Z/(F_1 A_1)$
\[
                  x'=\frac{x-\sigma+o_i(1)}{A_1'/A_1}.
\]
Throughout, $o_i(1)$ tends to zero at fixed step. At a late sign
change the overshoot has $|x'|\le 1+O(\eta)$ after resetting the
tail. The interval $|x|\le2$ then persists because
$|x-\sigma|\le1$ there. Recurrence gives entry. Thus
$|Z|\le2F_1\|Y\|$ eventually. The $Y$ equation now has error
$O(\eta^2)\|Y\|$ relative to $P=I+\eta\mathcal L$, using also
$r_i\to0$. The spectral estimate gives a unit eigenvector $v_1$
of $\mathcal L$ with
\[
       \frac{Y}{\|Y\|}=v_1+O(\eta),\qquad q^\top v_1\ge\kappa/2 .
\]
If its eigenvalue is $\lambda$, the readout ratio equals
$1+\eta\lambda+O(\eta^2)$ by applying $q^\top$ to (2) and
using $(\mathcal L-\lambda I)v_1=0$. A positive $\lambda$ would
contradict $A_1\to0$. Write $\lambda=-\gamma$, so that
$g_0\le\gamma\le G_0$. We have proved
\[
 \frac{A_{1,i+1}}{A_{1,i}}=1-\eta\gamma+O(\eta^2),\qquad
 \|Y_{i+k}\|+|Z_{i+k}|\le C_0 e^{-c_0\eta k}\|Y_i\|
                         \quad(k\ge0) .                      \tag{3}
\]
The second estimate uses comparability with $A_1$ at both times.
In particular this decay did not require an a priori choice of a
mode at the endpoint.

## 3. Dyadic translations in the selected mode

For dyadic $N$ write $W_1(\sigma)=\sigma$ and concatenate
$W_{2N}(\sigma)=W_N(\sigma)W_N(-\sigma)$. Put $\theta_N=N\eta$
and work through the largest dyadic $N$ with $\theta_N\le\theta_0$.
The fixed cutoff $\theta_0>0$ will be chosen sufficiently small
from the data. The products in time order have the form
\[
 C_N(\sigma)=\begin{pmatrix}B_N&\sigma a_N\\
                      \sigma b_N^\top&d_N\end{pmatrix},
 \qquad C_{2N}(\sigma)=C_N(-\sigma)C_N(\sigma).
\]
Direct multiplication yields
\[
 \begin{split}
 B_{2N}&=B_N^2-a_N b_N^\top,\qquad d_{2N}=d_N^2-b_N^\top a_N,\\
 a_{2N}&=(B_N-d_N I)a_N,\qquad b_{2N}=(d_N I-B_N)b_N .
 \end{split}                                                 \tag{4}
\]
Indeed $B_N$ is symmetric and $a_N=\pm b_N$ by simultaneous
induction, with the sign reversing at each doubling.

Let $F_N=\|b_N\|=\|a_N\|$. The product of $N$ matrices $I+O(\eta)$
differs from the identity by $O(\theta_N)$ for $\theta_N\le1$.
Consequently for a fixed $K_1$,
\[
 F_{2N}\le K_1\theta_N F_N,\qquad
 F_N\le F_1\prod_{\substack{M<N\\ M\ {\rm dyadic}}}K_1\theta_M .
                                                               \tag{5}
\]
Take $K_1\theta_0<1/2$. Then
\[
         \|B_N-B_1^N\|+|d_N-1|\le K_2\eta\theta_N .          \tag{6}
\]
For the maximum $E_N$ of the two errors, (4) gives
$E_{2N}\le 2e^{K\theta_N}E_N+F_N^2$ with $E_1=0$.
Divide by $2N$ and iterate using $\sum_{M<N}\theta_M\le\theta_N$
over dyadic levels and $F_M\le F_1=O(\eta)$. This gives (6).

The eigenvalues of $B_1^N$ are separated by at least $c\theta_N$
by the mean value theorem, since its eigenvalues are powers of
$1+\eta\lambda$ for the eigenvalues $\lambda$ of $\mathcal L$.
The same gap, with a smaller constant, holds for $B_N$ by (6).
All eigenvalues lie in $[1/2,2]$ for a sufficiently small cutoff.
Use the order of the eigenvalues to label the one corresponding to
$v_1$ by $\lambda_N$ and its unit eigenvector by $v_N$. Then
\[
 \lambda_N=(1-\eta\gamma)^N+O(\eta\theta_N),\qquad
 c_1\theta_N\le d_N-\lambda_N\le K_3\theta_N,\qquad
 v_N=v_1+O(\eta),\qquad
 \|v_{2N}-v_N\|\le K_4 F_N^2/\theta_N .                       \tag{7}
\]
Here $q^\top v_N>0$. The eigenvalue bounds use the symmetric
min-max characterization. For the eigenvector bounds, in the old
orthonormal eigenbasis the component perpendicular to the old
eigenline is bounded by the perturbation norm divided by the old
gap minus that norm, by the eigenvector equation. Apply this first
to (6), then to $B_{2N}-B_N^2$; squaring preserves order and gaps
up to a fixed factor. These estimates use constants valid for all
sufficiently small cutoffs.

The actual projected translation is $t_N=-b_N^\top v_N$.
We claim that for $N=2^n$,
\[
                    t_N>0,\qquad F_N/t_N\le K_5 H^n          \tag{8}
\]
for fixed $K_5,H$. At level one take $K_5=2/\kappa$. By (4),(7)
\[
           t_{2N}=(d_N-\lambda_N)t_N+O(F_{2N}F_N^2/\theta_N).
\]
Choose $H\ge\max(2,2K_1/c_1)$, then shrink $\theta_0$ so that
$H(K_1\theta_0)^2<1/2$. Under the induction hypothesis, the
relative error is at most
\[
           C K_5 H^n F_N^2/\theta_N=O(\eta)
\]
by (5) and $\theta_N\ge\eta$. Thus
$t_{2N}\ge c_1\theta_N t_N/2$ for small enough steps, proving
(8). In addition, using the first factor $K_1\eta$ separately
in (5) gives, uniformly for $N=2^n\ge2$,
\[
       \frac{F_N}{t_N}\frac{F_N^2}{\theta_N^2}
       \le C H^n \frac{\eta^4(K_1\theta_0)^{2(n-1)}}{\theta_N^2}
       =O(\eta^2).                                          \tag{9}
\]
This handles the possibility that other eigendirections have
much larger translations than the selected direction.

## 4. The scalar return at every paired level

Suppose the actual gate signs on a tail concatenate $W_N(\sigma)$
blocks. At $N=1$ this is automatic. Use $+$ for the next block
start. For each fixed step there are only finitely many relevant
lengths, and (2) gives
\[
 \begin{split}
 Y_+ &= B_NY+\sigma a_N Z+o_i(\|Y\|),\\
 Z_+ &= d_N Z+\sigma b_N^\top Y+o_i(\|Y\|).
 \end{split}                                                 \tag{10}
\]
For example the accumulated errors are bounded by a constant
times $N\eta e^{C\theta_N}r_i^2$ by (2),(3). At fixed step
the ratios of these errors to $\|Y\|$ can be taken arbitrarily
small even compared with the least translation in (8), by a
late reset. The reset can retain the current block alignment.

For $N\ge2$ we first bound $Z$ at block starts using the whole
future in (10). By (6), $d_N^{-1}\le e^{C\eta\theta_N}$ and
$d_N>0$. By (3) the inverse powers of $d_N$ times the terminal
$Z$ tend to zero. Taking the errors in (10) at most $F_N\|Y\|$
and summing backwards gives
\[
          |Z|\le C F_N\|Y\|\sum_{j\ge0}
                          e^{-c_0 j\theta_N/2}
               \le C' F_N\|Y\|/\theta_N .
\]
In the first row of (10) now use a reset with remainder at most
$(F_N^2/\theta_N)\|Y\|$. The spectral estimate of §1, applied on
these starts to $B_N$, gives
\[
                 Y/\|Y\|=v_N+O(F_N^2/\theta_N^2).           \tag{11}
\]
Indeed (9) makes the error small, and the base direction estimate
in §2 together with (7) precludes any other eigenline or orientation.

Use the switching readout itself for normalization. At level $N$
put
\[
 l_N=t_N/(q^\top v_N),\qquad
 x=Z/(l_N A_1),\qquad \beta_N=(1-\eta\gamma)^{-N}.
\]
Thus $\sigma=\operatorname{sgn}x$ at every block start.
For $N=1$, $b_1^\top Y/(l_1A_1)=-1$ exactly. This identity
avoids an error of order $\eta$ in the first jump. For $N\ge2$,
(11), $q^\top Y\ge\kappa\|Y\|$ and (9) give
\[
            \frac{b_N^\top Y}{l_N A_1}
               =-1+O\left(\frac{F_N}{t_N}
                               \frac{F_N^2}{\theta_N^2}\right)
               =-1+O(\eta^2).
\]
By multiplying the ratios in (3),
$A_{1,+}/A_1=\beta_N^{-1}+O(\eta\theta_N)$. The second row
of (10), with its normalized remainder at most $\eta^2$, yields
\[
 x_+=\frac{d_N x-\sigma+O(\eta^2)}
                  {\beta_N^{-1}+O(\eta\theta_N)},\qquad
 x_+=\beta_N(x-\sigma)+O(\eta\theta_N)\quad (|x|\le3).       \tag{12}
\]
The first formula has no size restriction on $x$. The constants
are uniform over the levels. The original step is fixed before
these tail choices are made.

## 5. Producing opposite pairs of blocks

Write $\beta=\beta_N$, $a=\beta-1$. For a sufficiently small fixed
cutoff $c\theta_N\le a\le C\theta_N$ and $a\le0.02$.
The bounded-interval error in (12) is at most $a/100$ for all
sufficiently small steps. If block signs eventually stop changing,
the mask word is eventually periodic. This cannot happen at level
one by hypothesis. At higher levels these periodic tails will be
excluded in §6.

Otherwise take a late change of block sign. The first formula in
(12) and $d_N>0$ give $|x_+|\le\beta+a/100$, even without a prior
bound on $x$, by making the step small. Thereafter $|x|\le1+2a$,
since $|x-\sigma|\le1$ in that interval. If block signs alternate
forever the tail already consists of $W_{2N}$ blocks. Otherwise,
at a late repeat the next absolute value is at most
$2a\beta+a/100<1/4$.

From a block start with $0<|x|\le1/4$ the next sign is opposite
by (12) and two blocks give
\[
             x_{++}=\beta^2x-\sigma\beta a+E,\qquad
             |E|\le(1+\beta)a/100 .
\]
On each side the absolute value of the affine part is bounded
by the maximum of $\beta a$ and
$\beta^2/4-\beta a=1/4-(3\beta-1)a/4$. Including the error still
gives $|x_{++}|<1/4$. Thus each successive pair has opposite signs
within the pair. Its first sign can vary. Starting at this new
alignment, the gate word concatenates $W_{2N}$ blocks. This is
the [symmetric pairing argument](SYMMETRIC-SWITCH-RETURN.md#3-pairing-on-the-actual-trajectory)
with the coupled error estimates (12).

Induct up to the largest dyadic $N$ with $N\eta\le\theta_0$.
We can assume this last $N$ is at least two. At that level either
the periodic alternative applies or $|x|\le2$ on a tail of block
starts. Every word in either alternative, after an appropriate
finite reset, is made up of opposite pairs of original steps.

## 6. Hidden volume on opposite pairs and the final word count

We give the pair estimate explicitly so no bound on
$\tau/(2\|w_1\|)$ is required. In the full readout and hidden
coordinates of the survivors, a pair of opposite signs has
derivative at the endpoint
\[
        I+h P+O(h^2),\qquad h=2\eta,\qquad
        P=\begin{pmatrix}-C&K^\top\\K&0\end{pmatrix},
\]
where column $j$ of $K$ places $w_j$ in hidden block $j$ and is
zero elsewhere. Indeed each of the two mask extensions fixes
the endpoint. In the product of derivatives the first-order
terms in $\pm\tau e/2$ cancel by (1). Both orders use the same
$P$. On a sufficiently small convex ball about that endpoint the
mean difference operator for either analytic pair extension is
therefore $I+hP+E$, $\|E\|\le K_6 h^2$ for a fixed uniform
$K_6$. Only the ball needs to shrink with the step. For comparing
two trajectories on the same pair one integrates the specified
analytic composition along the segment between their starting
points, irrespective of the true masks of intermediate points
of the segment.

For completeness use the quadratic form of the
[hidden-slice estimate](HIDDEN-SLICE-VOLUME.md) on a difference
$(p,v)$ of oriented readouts and full hidden parameters. Put
$W=K(K^\top K)^{-1}$ and
\[
             I_*=\|v\|^2-\|p\|^2+J h\,p^\top W^\top v .
\]
Here $W^\top K=I$ and $(K^\top v)\cdot(W^\top v)\ge0$ by the
disjoint column supports. For the update $I+hP$ the increment is
\[
 \begin{split}
 2h p^\top C p
 &+h^2(\|Kp\|^2-\|K^\top v-Cp\|^2)\\
 &+Jh^2(\|p\|^2+(K^\top v-Cp)\cdot W^\top v)
             +O_J(h^3)(\|p\|^2+\|v\|^2).
 \end{split}
\]
The additional $E$ costs at most
$(K_7 h^2+O_J(h^3))(\|p\|^2+\|v\|^2)$ with $K_7$ independent of
$J$, since the cross term already carries $Jh$. Absorb
$2h^2\|Cp\|^2$ and $Jh^2|(Cp)\cdot W^\top v|$ in $2h p^\top C p$
and $O_J(h^3)\|v\|^2$ using $C^2\preceq\|C\|C$ and Young's
inequality. Choose $J$ large, then a fixed $D_*>0$ satisfying
\[
                2\|K\|^2+K_7<D_*<J-K_7
\]
uniformly. It follows that $I_*'\ge(1-D_*h^2)I_*$ for small
enough $h$. Completing the square gives $I_*\le2\|v\|^2$.
For a common word and equal initial readouts this proves
injectivity of the hidden map on that slice and an inverse
Lipschitz bound $2(1-D_*h^2)^{-n/4}$ over $n$ original steps
in opposite pairs. The hidden volume cost is at most
$2^{3m}(1-D_*h^2)^{-3mn/4}$.

Localize to a late tail in such a ball with a rational upper
bound $d$ on every single-step ratio of $A_1$, chosen using (3)
so $d=1-\eta\gamma+O(\eta^2)<1$. After $n$ steps $r$ is at
most a fixed multiple of $d^n$ by comparability. Every endpoint
lies in the fixed hidden subspace
\[
                w_j\cdot u_j=0\ (1\le j\le m),\qquad
                e\cdot u_1=0 .
\]
Its codimension is $m+1$, since $w_1$ is nonzero and orthogonal
to $e$. Thus terminal hidden volume in the bounded ball is
$O(d^{(m+1)n})$. On a fixed initial-readout slice, the cost for
one word, including inverse volume, is bounded by a constant
times
\[
          \Lambda^n,\qquad
          \Lambda=d^{m+1}(1-D_*h^2)^{-3m/4}<1 .
\]
The strict inequality holds uniformly for small steps since
$\gamma\ge g_0$. This proves nullity for the countably many
eventually periodic alternatives of §5.

For the final dyadic level $\theta_0/2<N\eta\le\theta_0$,
\[
     e^{g_0\theta_0/2}\le\beta_N\le e^{2G_0\theta_0},\qquad
     \Lambda^N=\beta_N^{-(m+1)}\exp(O(\eta\theta_N)).
\]
For each $\beta$ in this compact interval the
[weak scalar word bound](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test)
gives $V_j=O_\beta((j+1)\beta^j)$ words of length $j$ for
$x'=\beta(x-\operatorname{sgn}x)$ starting in $[-2,2]$, allowing
either sign independently at each zero. Choose $j$ with
$V_j\beta^{-(m+1)j}<1$ with strict slack. These same words cover
all length-$j$ segments in (12) for nearby multipliers and small
enough errors. Otherwise a fixed forbidden word along a convergent
subsequence of the bounded states would satisfy the weak rule at
$\beta$. Shrink the neighborhood to preserve the strict slack.
A finite cover and (12) therefore give, for sufficiently small
steps, an applicable list with
\[
                           V_j\Lambda^{Nj}<1 .
\]
Each block sign fixes its full $N$-step gate word. Over $k j N$
steps there are at most $V_j^k$ words on this localization,
so the total initial hidden volume on each slice tends to zero.

The localizations can use rational balls inside the pair
neighborhoods, rational $d$, integer tube bounds, finite word
lists, tail starts and the finitely many fixed gate and sign
choices. On each list require its strict volume inequality.
One can use Borel supersets defined by staying in the ball, the
word restrictions and the hidden tube tests at the specified times.
The estimate for a ball uses one common reference derivative
on the entire ball. The endpoints of trajectories in the ball
need not coincide. These countable choices suffice for Fubini and
finite-time absolute continuity, also after projecting away
frozen coordinates. This proves the theorem without imposing
a mask condition before the tail or a uniform time of entry.
