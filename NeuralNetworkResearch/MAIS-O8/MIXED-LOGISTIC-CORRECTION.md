# O8 — the true logistic update breaks the mixed weak return

Consider the [48-step obstruction](MIXED-WEAK-RETURN.md).
The exact endpoint derivatives admit both complementary
first-row scripts at every return on one common eigenvector.
Here we examine the nonlinear terms at those endpoints.

**Result.** Keep the data, endpoint family and step restriction
of that note, decreasing the upper step if necessary. A
convergent actual trajectory with those endpoints, eventually
negative surviving readouts, and a tail tiled by the two
prescribed 48-step blocks must eventually choose **only the
block with positive initial first gate**. In particular this
entire tiled case has zero basin under absolutely continuous
initialization. No prior convergence of the normalized state
to the exhibited eigenvector is assumed.

This assertion uses a fixed endpoint at each step. It gives
an exclusion for these actual words, not a general bound on
all weak mixed words or on all trajectories near the family.
We give the transverse argument separately since it is the
part which prevents the first-order remainder in the gate
from obscuring the sign at second order.

## 1. The block derivative in physical coordinates

Fix $\varepsilon$ in the range of the construction and write
$t=\eta\varepsilon/50$, $N=48$. Suppress all frozen units,
which contribute zero on training. Use the physical coordinates
\[
 x=(A_1,A_2,\xi_1,\xi_2),\qquad
        A_j=-a_j,\quad \xi_j=u_j-u_{j,*}\in\mathbb R^3 .
\]
At the stated endpoint both limiting readouts are zero by
[the convergence argument](CONVERGENT-PAIR-CURVATURE.md#1-identities-at-a-convergent-endpoint).
Set $y(x)=X_1\cdot\xi_1$, $X_1=(1,0,3)$. Work with signed
preactivations and the actual strict gate convention.

Let $M_\sigma$ be the derivative of the length-$N$ analytic
mask extension using script $\sigma=\pm1$ for the first row
and the prescribed odd word for the second. The first row
word is $\sigma(W_{16},-W_{16},-W_{16})$ in the notation
of the construction. Each row uses the endpoint's active
inputs plus its single tied input as specified by each bit.
All other signs stabilize by convergence. Let $w_j$ denote
the **unscaled** transverse vectors of the construction, so
$\|w_1\|^2=517/2$, $\|w_2\|^2=2090/3$.
In the Euclidean norm,
\[
  M_\sigma=I+Nt\,L(t)+O(t^2),\qquad
  L(t)=\begin{pmatrix}
         -Q/t & K^\top\\ K & 0
       \end{pmatrix},\qquad
       K A=(w_1 A_1,w_2 A_2).                                 \tag{1}
\]
Indeed the per-step readout and hidden cross coefficients
are the oriented half-gradients times $\eta$, equal to $t$
times their unscaled vectors. Their normal parts sum to zero
in each block. The readout Gram is the same for every mask
at the endpoint. Its norm is $O(t)$, so product terms
involving at least two increments are $O(t^2)$.
In particular $yL(t)=0$. All norms and error constants are
uniform as $t\downarrow0$ at this fixed diversity.

Write $v(t)$ for the common **unit** right eigenvector from
[§§2–4 of the construction](MIXED-WEAK-RETURN.md#2-the-prescribed-word-and-the-five-regular-equations),
converted to the above coordinates and oriented with positive
first readout magnitude. Then
\[
 M_\sigma v=r v,\qquad r=1-N D t+O(t^2),\quad
                          D=40,\qquad y(v)=0 .                  \tag{2}
\]
Its first readout component tends to a positive number.
The normalized vector tends to the line supported on
row 1, proportional to $(A_1,\xi_1)=(1,-w_1/D)$.
The block $L(0)$ is symmetric with smallest eigenvalue
$-D$ on that line: the first row uses
$H=D-\|w_1\|^2/D$ and the second has eigenvalues
$\pm\|w_2\|$ and zeros. In particular
$D>\sqrt{2090/3}$ gives a fixed gap.

Put $\Pi=I-vv^\top$ and $B_\sigma=\Pi M_\sigma|_{v^\perp}$.
For small $t$ there is $k>0$ independent of the script with
\[
      \|B_\sigma z\|\ge(r+k t)\|z\|\quad(z\perp v),
                \qquad \|v^\top(M_\sigma-rI)\|=O(t^2).          \tag{3}
\]
For the first assertion take the scalar product with $z$
in (1) and use the fixed gap at $t=0$ by continuity of
$v,L$. For the second, transpose (2) and use
$\|M_\sigma-M_\sigma^\top\|=O(t^2)$ from (1).
Thus each transverse inverse is bounded by $(r+k t)^{-1}$
with no restriction on changes of script.

## 2. A quadratic bound for the transverse part

At actual block starts index the state by $n$. The maps
fix the endpoint and have uniformly bounded second derivative
of order $O(t)$ in a fixed small ball: each prescribed step
is identity plus $t$ times a smooth field with bounded first
two derivatives on bounded sets. The number of factors is
fixed and the endpoint family stays bounded. Consequently
\[
           x_{n+1}=M_{\sigma_n}x_n+e_n,\qquad
                         \|e_n\|\le C t\|x_n\|^2.               \tag{4}
\]
We first show that the projection $s_n=v^\top x_n$ is
positive and at least $c\sqrt t\|x_n\|$ on a late tail.

In fact at every late physical step the coordinate
$D_j=-w_j\cdot\xi_j/\|w_j\|$ decreases by
$t(\|w_j\|+o_i(1))A_j$ since $w_j$ is orthogonal to the
jump. Summing to its limit zero shows $D_j>0$ and
$\|\xi_j\|\le C D_j$, by the bound $C t A_j$ on hidden
steps. This controls even the components tangent to the
two rays. In $v$ the projections on $A_1,D_1$ are each
bounded below by a positive constant, with no other
first-row components. Those on $A_2,D_2$ are positive
of order $\sqrt t$ by $V_*>0$, $F=\|w_2\|^2 V_*/D$ at
$t=0$ in the scaled variables. The only remaining second-row
component is $O(t^{3/2})$ along the tied normal. Therefore
\[
          s_n\ge c(A_1+D_1+\sqrt t(A_2+D_2))
                               \ge c'\sqrt t\,\|x_n\| .        \tag{5}
\]
The time at which the estimates hold can depend on the path
and the step.

By (3)–(5), after resetting to $\|x_n\|\le t$,
$s_{n+1}/s_n=r+O(t^{3/2})$. Fix an upper ratio
$R=r+C t^{3/2}$ with $R<1$, $R<r+kt$ and
$(r+kt)-R^2\ge c t$ for sufficiently small $t$.
Writing $z_n=\Pi x_n$, the transverse recurrence is
$z_{n+1}=B_{\sigma_n}z_n+\Pi e_n$.
Sum it backwards using (3). The terminal term vanishes
since $\|x_{n+j}\|\le C t^{-1/2} R^j s_n$ and
$R/(r+kt)<1$. The remaining series gives
\[
       \|z_n\|\le C t\sum_{j\ge0}
                    (r+kt)^{-j-1}\|x_{n+j}\|^2 .               \tag{6}
\]
Initially this gives $\|z_n\|\le C t^{-1}s_n^2$ by (5).
At the fixed step $s_n\to0$, so on a later tail
$\|x_n\|\le2s_n$. Substituting this improved bound back
in (6) gives
\[
                            \|z_n\|\le C s_n^2                 \tag{7}
\]
with a uniform constant. The second substitution matters
because a coefficient of order $1/t$ could compete with
the logistic term below.

## 3. A strictly signed gain at the ambiguous gate

Let $m$ be one prescribed mask at the endpoint, and let
$S_{1,m}$ be its active set on row 1. On the extension
the logit is $f_i=-\sum_j A_j z_{ji,*}+O(\|x\|^2)$, where
$z_{ji,*}=[u_{j,*}\cdot x_i]_+$. The active set at a tie
does not change that first-order logit. At zero, the logistic
factor has the expansion
\[
       \frac{y_i\omega_i}{1+\exp(y_i f_i)}
             =\frac{y_i\omega_i}{2}-\frac{\omega_i f_i}{4}
                                                    +O(f_i^2).
\]
Thus the quadratic part of the one-step increment of $y(x)$,
after its linear term, is
\[
 -\frac{\eta}{4} A_1\sum_{i\in S_{1,m}}
       \omega_i (X_1\cdot x_i)\big(A_1 z_{1i,*}+A_2 z_{2i,*}\big).
                                                                  \tag{8}
\]
This sign uses the **negative** readouts of both rows and
the positive input products. At a block start (7) yields
$A_1\ge c s_n$. Throughout the following fixed number $N$
of steps, $x=x_n+O(t s_n)$ by the uniformly bounded
one-step generators. There $A_1\ge c' s_n$ and $A_2>0$.
The input $(1,0,1)$ is strictly active in the first row
with limiting activation bounded below independently of $t$.
Hence (8) is at most $-c'' t s_n^2$ at **every** step in
the block. The Taylor error is $O(t s_n^3)$ uniformly.

The projection $y(e_n)$ in (4) is the sum of these local
nonlinear remainders transported by later derivatives.
Each transport differs from the identity by $O(t)$ over
at most $N$ steps, and each local remainder in full norm
is $O(t s_n^2)$. Thus the total transport correction is
$O(t^2 s_n^2)$. Moreover the **linear** change in $y$ is
\[
  y((M_{\sigma_n}-I)x_n)
    =y((M_{\sigma_n}-I)z_n)=O(t^2 s_n^2)
\]
by (1), (2), (7) and $yL(t)=0$. Combining these inequalities
gives, on a late tail,
\[
                  y(x_{n+1})-y(x_n)\le-c t s_n^2<0 .           \tag{9}
\]
Since $y(x_n)\to0$, every sufficiently late block begins
with $y(x_n)>0$. This is exactly the sign choosing the
uncomplemented script. The argument works for any putative
infinite order of the two scripts, without a typicality
assumption on that order.

## 4. Volume and scope

The late word is now periodic. By (4)–(7) the state norm
at block starts is bounded by $C R^n$. At each physical
step the decay can thus be bounded by a rational ratio
$r_*>R^{1/N}$ with $1-r_*\ge c t$ for small steps, allowing
a fixed prefix and tube constant. Each of the two hidden
limits satisfies two independent equations, balance against
$w_j$ and the single-tie equation. Use the
[hidden-slice estimate](HIDDEN-SLICE-VOLUME.md) in a bounded
neighborhood of the endpoint, which has uniform bounded
unscaled activations and the strict gradient inequalities
of the length-five table. The inverse volume cost per
physical step in logarithmic units is $O(\eta^2)$, whereas
the four terminal constraints give $4\log r_*\le-c t$.
At fixed positive diversity this is strict for small enough
$\eta$. Countable initial words, grid starts, tube constants
and local balls, Fubini on the initial readouts and finite-time
absolute continuity prove nullity.

The proof does not prohibit a nonlinear trajectory with the
eventual periodic script. It excludes its positive-measure
basin and the independent repeated choices. Arbitrary
nonperiodic odd words or other limiting Gram matrices in
the mixed case are not reduced to these two scripts here.

## 5. Checks

Independent AI reviews checked the weak construction and
the nonlinear correction. Run `python -B verify_o8_mixed_logistic.py`
with SymPy. It solves the implicit Taylor coefficients by
rational arithmetic through degree three, checks the degree
four normal return at three squared parameter values and the
leading signs at the prescribed root in both orientations.
The leading quadratic term in the first normal over 48 steps
has coefficient $-13344$ after dividing out $t$, the first
ray factor and the squared starting amplitude in the
unnormalized eigenvector convention. The remaining estimates
use the proof above.
