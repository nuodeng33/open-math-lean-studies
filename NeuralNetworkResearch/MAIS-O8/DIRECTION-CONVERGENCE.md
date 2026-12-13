# O8 — convergence of the entire direction after positive-margin escape

Use the original simultaneous iteration at arbitrary finite
width $m$, length $L\ge4$, positive diversity and arbitrary
fixed positive step. Use the notation of
[normalized escape](POSITIVE-MARGIN-ESCAPE.md) and
[the list of levels](POSITIVE-MARGIN-LEVELS.md).
Write $\Theta=N\theta$, $x=N^2$, $\|\theta\|=1$ and
$F_i(\theta)$ for the signed training output.
Suppose $N_k\to\infty$ and
$\liminf_k\psi(\theta_k)>0$, where
$\psi(\theta)=\min_i F_i(\theta)$. It suffices to have the single-state or
subsequence condition in the escape proof.

**Theorem.** The **whole** normalized vector $\theta_k$
converges to one stationary positive-margin direction
$\theta_\infty$. In particular, for every fixed input $z$,
\[
       \frac{f_{\Theta_k}(z)}{\log k}\longrightarrow
                   \frac{f_{\theta_\infty}(z)}{\psi_\infty}.
\]
There is no hypothesis of eventual fixed masks, absence
of simultaneous ties, isolation of the stationary point,
or convergence of the proportions of the row norms.
The proof bounds total variation **at selected block
endpoints**. We do not assert absolute summability of
all individual directional steps.

There are two estimates. First, an approximate stationary
point controls the margin deficit with exponent **greater
than one**. Second, a rank-three average controls
the discrete gain in a smooth minimum, including through
activation changes. All constants may depend on the fixed
data, width, step and a positive lower margin bound.
In each estimate $C$ may increase from line to line.

## 1. An algebraic estimate near a limiting level

Write $\theta=(a,u)$ with readout $a_j$ and hidden
vector $u_j$ in each row. We use this estimate along a
tail where $\psi\to\psi_\infty>0$. Take $0<\epsilon<1$,
a probability vector $\lambda$ supported on
\[
          I=\{i:F_i(\theta)\le\psi+\epsilon\},
\]
and weights $\lambda_{ji}\in[0,\lambda_i]$, equal to
$\lambda_i$ above gate height $\epsilon$ and zero
below $-\epsilon$. Put
\[
 H_j=\sum_i y_i\lambda_{ji} x_i,\qquad
 D^2=\sum_j\big(\|a_j H_j-2\psi u_j\|^2+
                       (u_j\cdot H_j-2\psi a_j)^2\big),
                       \qquad r=D+\sqrt\epsilon .
\]
For a fixed $\delta>0$ depending only on $m$, we claim
\[
               (\psi_\infty-\psi)_+\le C r^{1+\delta}.       \tag{1}
\]
It suffices to consider sufficiently small $r$ on this tail.

At each row let $T_j$ be the inputs with absolute gate
height at most $\epsilon$, $M_j$ those with height
greater than $\epsilon$. Project $u_j$ to the orthogonal
complement of the span of $T_j$, calling the projection
$U_j$. We have $\|U_j-u_j\|\le C\epsilon$ by choosing
a basis from the finite set. On the simplex of $I$ set
\[
 L_j(\mu)=\operatorname{proj}_{T_j^\perp}
                         \sum_{i\in M_j} y_i\mu_i x_i ,
 \qquad h_j=L_j(\lambda).
\]
Here $T_j^\perp$ is shorthand for the orthogonal
complement of the span of the corresponding normals.
The projected equations and the original logits give
\[
\begin{split}
 \|a_j h_j-2\psi U_j\|+|U_j\cdot h_j-2\psi a_j|&\le C r,\\
 \left|\sum_j a_j U_j\cdot L_j(\mu)-\psi\right|&\le C\epsilon
                       \quad(\mu\text{ on }I).                 \tag{2}
\end{split}
\]
The second line holds also for every vertex of the
simplex, because all omitted positive near-tie heights
are $O(\epsilon)$. No claim is made that projection
preserves the other gate signs.

Put $p_j=(a_j^2+\|U_j\|^2)/2$, $d_j=\|h_j\|$.
We have $\sum p_j=1/2+O(\epsilon^2)$.
Taking a dot product with $h_j$ in (2) and using the
second residual gives $|a_j||d_j-2\psi|\le Cr$, since
$d_j+2\psi$ is bounded below. Hence $\|U_j\|\le C(|a_j|+r)$,
and $\|U_j-a_j h_j/d_j\|\le Cr$ if $d_j>0$.
Consequently
\[
  0\le p_j d_j-a_j U_j\cdot h_j\le C r^2,\qquad
                   \sum_j p_j(d_j-2\psi)=O(r^2).              \tag{3}
\]
The first difference is $d_j/2$ times the squared
distance just bounded, or zero at $d_j=0$.
Sum and use (2) at $\lambda$.

### Separating small rows

Take $\delta=1/(3m+5)$. Among the $m+1$ disjoint
intervals $(r^{t+\delta},r^t]$ for
$t=\delta,2\delta,\ldots,(m+1)\delta$, at least one
contains no $|a_j|$. Let $J$ be the rows with $|a_j|>r^t$
for that $t$. The others have $\|U_j\|+|a_j|\le C r^{t+\delta}$.
For small $r$, $J$ is nonempty. We have
\[
 \max_{j\in J}|d_j-2\psi|\le C r^{1-t},\qquad
 \sum_{j\notin J}p_j|d_j-2\psi|\le C r^{1+t+\delta}.           \tag{4}
\]
The latter uses $p_j\le C(a_j^2+r^2)$ together with the
bound involving $|a_j|$, not division by a small readout.

For each fixed list of $I,J,M_j,T_j$ choose a minimizer
$\mu^*$ in
\[
             d_*=\min_{\mu\ {\rm on}\ I}\max_{j\in J}\|L_j(\mu)\|.
\]
There are finitely many such lists. At $\lambda$, (4)
gives $d_*\le2\psi+C r^{1-t}$. At $\mu^*$, (2) gives
$\psi\le d_*/2+C r^{2(t+\delta)}$ by dropping the
small rows. Thus with $r$ small enough and sufficiently
late on the tail, finiteness forces $d_*=2\psi_\infty$.
This conclusion uses only proximity of the two levels.
In particular $d_*>0$.

Put $v_j=L_j(\mu^*)/d_*$ for $j\in J$, so $\|v_j\|\le1$.
By (2) again,
\[
 0\le\sum_{j\in J}(p_j-a_j U_j\cdot v_j)
       \le C(r^{1-t}+r^{2(t+\delta)})\le C r^{2(t+\delta)} .
\]
All summands are nonnegative. Therefore
$\|a_j U_j-p_j v_j\|\le C r^{t+\delta}$, by expanding
the squared difference and using $\|a_j U_j\|\le p_j$.

### Correcting the row proportions

Consider the fixed linear system on $J$
\[
 \sum_j w_j=\tfrac12,\quad w_j\ge0,\qquad
     \sum_j w_j v_j\cdot L_j(e_i)=\psi_\infty\quad(i\in I),   \tag{5}
\]
where $e_i$ are simplex vertices. Its residual at the
retained $p_j$ is $O(r^{t+\delta})$, by the preceding
estimate, (2), the dropped rows and the two bounds on
$d_*-2\psi$. All systems arising for sufficiently small
$r$ are feasible, since otherwise compactness of the
bounded population vectors and finiteness of the list
give a fixed positive lower bound on this residual.

There is a solution of (5) at distance $O(r^{t+\delta})$
from the retained vector. Here is a short linear bound
for each feasible system $Aw=b,\ w\ge0$. Otherwise take
nonnegative $p$ and their nearest solutions $w$ with
$\|Ap-b\|/\|p-w\|\to0$. Pass to a subsequence with
the same zero coordinates of $w$ and with unit directions
$(p-w)/\|p-w\|\to z$. Then $Az=0$ and $z$ is nonnegative
on those zero coordinates. Hence for every member of
the subsequence $w+\lambda z$ is feasible for sufficiently
small $\lambda>0$. Nearest-point optimality gives
$(p-w)\cdot z\le0$, impossible after normalization.

Use (5) at $\lambda$, then (3)–(4):
\[
\begin{split}
 \psi_\infty-\psi
 &\le\sum_{j\in J}w_j(d_j-2\psi)\\
 &\le C(r^2+r^{1+t+\delta}+r^{t+\delta} r^{1-t}).
\end{split}
\]
This proves (1). No uniqueness of $w$, positive lower
bound on the nonzero limiting amplitudes, or restriction
on the multiplicity of a tied activation was used.

## 2. A discrete estimate on short clock blocks

Use §2 of [logarithmic entry](LOGARITHMIC-MARGIN-ENTRY.md#2-a-block-with-a-frozen-distribution-of-residuals).
At the start of any sufficiently late block let
$\tau=\eta\sum_i\omega_i/(1+\exp(x F_i(\theta)))$.
Take $n=\lceil N^{24}\rceil$ consecutive actual updates,
$T=n\tau$, and denote the normalized endpoint by
$(x_n,\theta_n)$. Thus $T$ goes to zero exponentially
in $x$ since $\psi$ is bounded below by a positive constant.
Use consecutive such blocks. Put $v=(\theta_n-\theta)/T$
and
\[
 \phi=-x^{-1}\log\sum_i\omega_i e^{-x F_i(\theta)} .
\]
We claim
\[
\begin{split}
 \phi_n-\phi &\ge T(\|v\|^2-C x^{-1}),\qquad
                     1+cT\le x_n/x\le1+CT,\\
 (\psi_\infty-\phi)_+
                &\le C(\|v\|+x^{-1/4})^{1+\delta}.            \tag{6}
\end{split}
\]
Use (4)–(7) of that proof. Those estimates require only
$\mu=x\psi\ge31\log N$ and the universal upper bound on
unit logits. The small normalized-margin upper restriction
there was only needed for the subsequent lower bound on
the transverse part. With its notation $\bar\psi,G$,
\[
 \begin{split}
  \psi\le\bar\psi,\phi\le\psi+C/x,\qquad
        \theta\cdot G=2\bar\psi+O(T),\\
  x_n/x=1+4T\bar\psi+O(xT^2),\qquad
        v=G-2\bar\psi\theta+O(xT).
 \end{split}
\]
In particular the two bounds on the norm ratio follow.

The rank-three estimate through actual gate switches
gives
\[
       \frac{x_n}{x}\frac{\phi_n-\phi}{T}
       \ge \|G\|^2-4\bar\psi\phi-Cx^{-2}
       \ge \|v\|^2-C/x .
\]
Since $v$ is bounded this gives the first assertion in
(6). For the second take $\epsilon=x^{-1/2}$. Restrict
the initial normalized residuals to $I$ and renormalize.
The change is $O(e^{-\sqrt x})$ by comparison with a
minimum-margin input. For the masked weights multiply
these probabilities by the actual empirical active
fractions on the block. Gates of initial absolute height
greater than $\epsilon$ cannot change status since the
total normalized displacement is $O(T)$. The readout
components of $G$ agree with $u_j\cdot H_j$ up to
$O(T+e^{-\sqrt x})$ by (6) of the cited proof, and its
hidden components with $a_j H_j$ up to $O(e^{-\sqrt x})$.
Thus $D\le\|v\|+C\epsilon$. Use $\phi\ge\psi$ and (1)
to finish (6).

## 3. Summable endpoint movement

Let $E=\psi_\infty-\phi+x^{-1/4}$ at block starts.
By (6), on a late enough tail,
\[
              E-E_n\ge c T(\|v\|^2+x^{-1/4}).
\]
Indeed $x^{-1/4}-x_n^{-1/4}\ge c'T x^{-1/4}$ by the
norm ratio, absorbing $C T/x$. Since $E\to0$, it is
strictly positive on this tail. Set $\gamma=1/(1+\delta)$
so $1/2<\gamma<1$. The other half of (6) shows
\[
 E^\gamma \le C(\|v\|+x^{-1/4}+x^{-\gamma/4})
                       \le C'(\|v\|+x^{-1/8}).
\]
Concavity now gives
\[
 E^{1-\gamma}-E_n^{1-\gamma}
  \ge (1-\gamma)E^{-\gamma}(E-E_n)
  \ge c T\,\|v\|=c\|\theta_n-\theta\|.
\]
This proves summability at block endpoints. Intermediate
normalized displacements are $O(T)\to0$, proving convergence
of the entire sequence. The logit assertion follows from
positive homogeneity and $N^2/\log k\to1/\psi_\infty$.

In fact $E-E_n\ge cT E^{2\gamma}$, so
$E_n^{1-2\gamma}-E^{1-2\gamma}\ge c'T$ by convexity.
Since $\log(x_n/x)\le CT$, summing gives
$E=O((\log x)^{-1/(2\gamma-1)})$. The remaining distance
at a block start is at most $C E^{1-\gamma}$ by the
preceding telescoping bound. This also proves the rate
\[
       \|\theta_k-\theta_\infty\|=
       O\left((\log\log k)^{-\delta/(1-\delta)}\right)
\]
using the intermediate displacement bound. No effective
starting index or common constant over all initializations
is claimed.

Run `python -B verify_o8_direction_convergence.py` for
720 rational row identities and 512 scale separations,
including the exponents in the rate. The block estimate
is checked separately in `verify_o8_logarithmic_margin_entry.py`.
Two independent AI audits examined the algebraic estimate
and clock argument. The separation exponent used here is
the sharpened choice with $1-t\ge2(t+\delta)$, hence
$\delta/(1-\delta)=1/(3m+4)$. The checks do not establish
convergence by simulation.
