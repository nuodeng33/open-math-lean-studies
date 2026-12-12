# O8 — averaged loss drift without a parameter bound

Use the original simultaneous update at any finite width $m$,
$L\ge4$ and $0<\varepsilon\le1$. Set $B=2L+1$. The features
$x_i$, labels $y_i$, weights $\omega_i>0$ of total one, and
$v=(0,-1,1)$ satisfy $y_i v\cdot x_i\ge1$, $\|x_i\|\le B$.
After the last death discard frozen units, which have no training
output. Use time subscripts only where needed. Write
\[
 z_{ji}=[u_j\cdot x_i]_+,\quad
 f_i=\sum_j a_j z_{ji},\quad
 \beta_i=\omega_i/(1+\exp(y_i f_i)),\quad
 G=\log 2-\sum_i\omega_i\log(1+\exp(-y_i f_i)).
\]
For one step put
\[
 R_j=\sum_{z_{ji}>0}\beta_i,\quad
 h_j=\sum_{z_{ji}>0} y_i\beta_i x_i,\quad
 g_j=\sum_i y_i\beta_i z_{ji},\quad
 \Delta a=\eta g,\quad \Delta u_j=\eta a_j h_j .
\]
Use $A=\|a\|$ and $W=\sum_j a_j^2R_j$.

**Theorem.** For each $\rho>0$ there is a positive step
bound depending only on $\rho$ and the data. At every fixed
step below that bound one of the following holds.

* $\sum_n A_n^2<\infty$. The surviving parameters converge to a
  finite point with zero readouts, balanced hidden rows and
  training loss $\log 2$.
* $\sum_n A_n^2=\infty$ and
  \[
      \limsup_{T\to\infty}
       \frac{\sum_{n<T}W_n}{\sum_{n<T} A_n^2}\le\rho .            \tag{1}
  \]
  With $\|g_n\|^2$ in the numerator the upper bound is $B^2\rho$.

No upper bound on activations, hidden vectors, readouts, loss
or initial state is imposed. The step bound depends on $\rho$.
We do not conclude zero in (1) at an arbitrary fixed step.

## 1. A two-time comparison

At two arbitrary states $s,t$, concavity of improvement as
a function of the logits gives
\[
 G_t-G_s\ \ge\
 g_t\cdot(a_t-a_s)
  +\sum_{i,j}y_i\beta_{i,t}a_{j,s}(z_{ji,t}-z_{ji,s}).        \tag{2}
\]
Separate the product difference using the terminal activation
on the readout difference and the starting readout on the
activation difference. Swap $s,t$ and negate for an upper
bound. The only unbounded absolute activations on the right of
(2) are inside the **actual** readout gradient $g_t$.

Let $N=4\lceil\eta^{-1/2}\rceil$ and $\delta=N\eta$.
In any $N$ consecutive pre-step states use local indices
$0,\ldots,N-1$. Denote the averages of $G$ over the first and
last halves by $G^-,G^+$ respectively. Let $J$ be the middle
half $N/4\le n<3N/4$. For every $r>0$ and $\epsilon>0$, for
all sufficiently small steps, we claim uniformly
\[
 G^+-G^-\ \ge\
 \eta\left[r\sum_{n\in J} W_n
            -r^2\sum_{n<N} A_n^2
            -\epsilon\sum_{n<N}(A_n^2+\|g_n\|^2)\right].         \tag{3}
\]
This does not require loss descent on an individual step.

## 2. Compactness of short windows

If (3) fails take violating windows for $\eta\to0$.
Write $M^2=N^{-1}\sum_{n<N}(A_n^2+\|g_n\|^2)$. A zero value
means no movement, so take $M>0$. On $[0,1]$ interpolate
\[
     \alpha_n=(a_n-a_0)/(\delta M),\qquad
     U_{j,n}=(u_{j,n}-u_{j,0})/(\delta M)
\]
linearly at $n/N$, including the state $N$.
The velocities are $g_n/M$ and $a_{j,n}h_{j,n}/M$.
The first has $L^2$ norm at most one, the joint second at most
$B$. In particular the paths are bounded and equicontinuous,
and $a_n/M=a_0/M+O(\delta)$ uniformly. A subsequence converges
uniformly to absolutely continuous paths $\alpha,U$ with weak
$L^2$ convergence of the velocities to their derivatives.
Let $\bar a$ be the common limit of $a_n/M$, of norm at most
one. Step functions of the pre-step displacements have the
same uniform limits as their interpolants.

Use constant values on each of the $N$ cells for residuals,
masks, logits and gradients. Along a further subsequence write
$\bar\beta_i$ and $\beta_{ji}^+$ for the weak limits of
$\beta_i$ and $\beta_i\mathbf1_{\{z_{ji}>0\}}$, respectively.
Boundedness gives $0\le\beta_{ji}^+\le\bar\beta_i$ a.e.
Set $\bar R_j=\sum_i\beta_{ji}^+$. Thus
\[
      \dot U_j=\bar a_j\sum_i y_i\beta_{ji}^+ x_i,\qquad
      \|\dot U_j\|\ge |\bar a_j|\bar R_j/\sqrt2                \tag{4}
\]
by projection. Pass to extended-real limits $\gamma_{ji}$ of
$u_{j,0}\cdot x_i/(\delta M)$ and use
\[
 Z_{ji}=\lim (z_{ji,n}-z_{ji,0})/(\delta M)
      =[\gamma_{ji}+U_j\cdot x_i]_+-[\gamma_{ji}]_+
\]
as a function of time. These limits are uniform, with the
right side $U_j\cdot x_i$ for $+\infty$ and zero for $-\infty$.
At strictly positive limiting preactivations $\beta_{ji}^+$
equals $\bar\beta_i$, and at strictly negative ones it vanishes,
by restriction to compact subintervals of the strict regions.
At a finite tie $x_i\cdot\dot U_j=0$ almost everywhere on its
level set. Hence
\[
       \sum_{i,j}y_i\bar\beta_i \bar a_j\dot Z_{ji}
                            =\sum_j\|\dot U_j\|^2
                       \qquad\text{almost everywhere}.         \tag{5}
\]

## 3. The limiting loss derivative

Take a reference cell $n_*$ with $\|g_{n_*}\|/M\le1$.
The cell functions $D=(G-G_{n_*})/(\delta M^2)$ are bounded
in $L^2$. In fact (2) in both directions, the displacement
bounds and $\|a_n\|/M\le 1+O(\delta)$ give the pointwise bound
$C(1+\|g_n\|/M)$. Pass to a weak $L^2$ limit $D_*$.
No bound on the starting loss has been used.

In (2) divide by $\delta M^2$ and regard the two times as
independent variables in the unit square. On that square
the difference of displacement paths converges uniformly,
and the normalized gradient at the terminal time converges
weakly to $\dot\alpha(t)$. The residuals at the terminal time
also converge weakly. For example a test function on
the square against a function of $t$ alone reduces to its
integral in $s$. Multiplication by a uniformly convergent
bounded factor preserves weak convergence. Testing against
nonnegative functions therefore gives for almost every pair
\[
 D_*(t)-D_*(s)\ge
  \dot\alpha(t)\cdot(\alpha(t)-\alpha(s))+
  \sum_{i,j} y_i\bar\beta_i(t)\bar a_j(Z_{ji}(t)-Z_{ji}(s)).    \tag{6}
\]
There is a corresponding upper bound with the coefficients
at $s$. This passage on the square avoids any pointwise
convergence assumption on the possibly stiff gradients.

For almost every small $h>0$ both inequalities hold at
$(s,s+h)$ for almost every $s$ by Fubini and change of
variables. Divide by $h$ and integrate against a nonnegative
smooth test function compactly supported in $(0,1)$. As
$h\downarrow0$ along those values, the difference quotients
of $\alpha$ and $Z$ converge in $L^2$ to their derivatives,
and translations of the $L^2$ coefficients converge strongly
in $L^2$ on that support. These facts follow by averaging
translations of the derivatives and continuity of translation
by approximation with continuous functions. Both bounding
integrals tend to the same value by (5). The middle integral
converges to the distributional derivative of $D_*$. Hence
\[
                      D_*'=\|\dot\alpha\|^2+\sum_j\|\dot U_j\|^2 .
                                                               \tag{7}
\]
The right side is integrable. Subtracting its indefinite
integral leaves a distribution of derivative zero, so $D_*$
has an absolutely continuous representative with (7).

The normalized difference of the half averages converges
by weak convergence to
$\int_0^1 2\min(t,1-t)D_*'(t)\,dt$. By (4) and (7) this is
at least
\[
 \frac14\int_{1/4}^{3/4}\sum_j \bar a_j^2\bar R_j^2
 \ \ge\
 r\int_{1/4}^{3/4}\sum_j\bar a_j^2\bar R_j
                      -r^2\|\bar a\|^2 .
\]
Use $x^2/4\ge r x-r^2$ in the last step. The right side
of (3) divided by $\delta M^2$ tends to the latter expression
minus $\epsilon$, since $a/M$ converges uniformly and the
active residuals converge weakly. This contradicts violation
of (3).

## 4. Summing with an unrestricted starting state

For each unit $I_j=\|u_j\|^2-a_j^2$ satisfies
\[
 I'_j-I_j=\eta^2(a_j^2\|h_j\|^2-g_j^2),\qquad
 I'_j\ge(1-\eta^2\|h_j\|^2)I_j .
\]
Thus $I_j\ge\min(0,I_{j,0})$ for $\eta B<1$. Write
$S_T=\sum_{n<T}A_n^2$, $D_T=\sum_{n<T}W_n$,
$Q_T=\sum_{n<T}\|g_n\|^2$. With constants allowed to depend
on the initial state and fixed step when marked by a subscript
zero,
\[
        Q_T\le C_0+B^2D_T,\qquad
        A_T^2\le C'_0+C\eta S_T .                             \tag{8}
\]
The first uses $R_j^2\le R_j$. For the second, sum
$\Delta A^2\le\eta A^2+(\eta+\eta^2)\|g\|^2$ and use
$D_T\le S_T$. The coefficient $C$ is uniform in small steps.

Sum (3) over all windows in $[0,T)$, $T\ge2N$.
On the left write each half difference as a difference
of two moving averages $N/2$ starts apart. The sum is
bounded above independently of $T$ by $G\le\log 2$ and
the finite initial averages. Each inner index in $[N,T-N)$
appears $N/2$ times in the middle halves, and no index
appears more than $N$ times overall. Divide by $\eta N$.
It follows that
\[
       (r/2)D_{T-N}\le C''_0+(r^2+\epsilon)S_T+\epsilon Q_T .
\]
The last $N$ terms of $D_T$ sum to at most
$N C'_0+C\delta S_T$ by (8). Therefore if $S_T\to\infty$,
\[
     \limsup_T D_T/S_T\le
            2r+2(1+B^2)\epsilon/r+C\delta .
\]
Choose $r$ and then $\epsilon$ small for $\rho$, then the
step bound for (3), (8) and the final term. This proves (1)
and the corresponding gradient claim. In particular these
choices are independent of every initialization parameter.

## 5. From square sums to actual convergence

Suppose $S_\infty<\infty$. Then $Q_\infty<\infty$ by (8),
the readouts and gradients tend to zero and the hidden rows
are bounded by the imbalance identity. In particular $f_i\to0$
and $G\to0$. We show that each hidden row converges, even if
the step is large relative to the final hidden curvature.

Fix the row and choose a cluster point $u_*$ with the smallest
number of training ties among all its cluster points. Write
$J$ for its positive set, $T$ for its ties, and
\[
            h_*=\tfrac12\sum_{i\in J}y_i\omega_i x_i,\qquad
            V=\{h_*,x_i\ (i\in T)\}^{\perp}.
\]
Here $V$ denotes the space perpendicular to all listed vectors.
Balance at every cluster point follows from $g_j\to0$ and
$\beta_i\to\omega_i/2$. In particular $u_*\in V$. In a small
closed ball about $u_*$ the strict signs are preserved. All
cluster points there must keep **all** the ties of $u_*$ by
minimality, hence belong to $V$ as well. The distance to $V$
therefore tends to zero along late visits to this ball.

For steps starting there the half-gradient from the actual
mask is in $V^\perp$. The difference from the actual $h_j$ is
$O_0(A)$ since the hidden vectors are bounded. Thus the
projection onto $V$ of these increments is absolutely summable,
being bounded in norm by $C_0\eta |a_j| A$. All increments
also tend to zero. After a sufficiently late visit arbitrarily
near $u_*$, the row cannot leave the ball. Indeed throughout
a run inside it the projected motion is smaller than one
quarter of the radius and the distance to $V$ is likewise
small. Starting within one eighth of the radius, these bounds
and a step size in norm below one eighth of the radius prevent
a first exit. Hence the projection converges and the orthogonal
component vanishes. This proves convergence of the row and
completes the theorem.

## 6. Consequences and limits

If each surviving row always has an active example of signed
margin at most $H$ on a tail, then $R_j\ge\omega_{\min}/(1+e^H)$
there. For sufficiently small fixed step depending on $H$ and
the data, convergence follows. Only **one** such example is
needed in each row, with arbitrary other margins. In particular
the same holds for rows each having a nonpositive active
margin. No common active mask or sign is needed.

For any fixed $H$ and $\xi>0$, take the step small enough that
$\rho(1+e^H)/\omega_{\min}<\xi$. On a nonconverging or unbounded
trajectory the fraction, in cumulative squared readout weight,
of row-times having any active margin at most $H$ then has
upper limit at most $\xi$. This follows term by term from (1).
A nonconverging bounded path is included. The statement does
not rule out long times dominated by small residuals. Nor does
convergence of the parameters alone decide the sign of a logit
converging to zero.

## 7. A step choice independent of finite width

One can choose the same step bound for **all finite widths**
at fixed $L,\varepsilon,\rho$. Each trajectory still has fixed
finite width. Only the violating windows may have varying widths.

It suffices to prove (3) uniformly. The $L^2$ bound on $D$ in
§3 stays uniform in width, by Cauchy–Schwarz across the rows
and the fixed input norms. In each violating window write
\[
     c_j^2=(a_{j,0}/M)^2+\frac1N\sum_{n<N}(g_{j,n}/M)^2 .
\]
Omit zero terms, whose readout, gradient and displacements
are identically zero during the window. The sum of the $c_j^2$
is at most $(1+\delta)^2+1$. Give each remaining row mass
$c_j^2$ and store the following normalized row data:

* $b=a_{j,0}/(M c_j)$ in $[-1,1]$ and the two interpolated
  displacement paths $\alpha_j/c_j,U_j/c_j$, written $p,U$,
* their velocities, with the weak topology of a bounded
  $L^2$ ball,
* the initial scaled signed preactivations
  $u_{j,0}\cdot x_i/(\delta M c_j)$ in the extended real line,
  and the active residuals on this row in weak $L^2$ balls.

The normalized readout during a cell differs from $b$ by
at most $\delta$, since $\|\dot p\|_2\le1$. Thus
$\|\dot U\|\le B(1+\delta)$ almost everywhere. All paths
start at zero and lie in common compact sets in the uniform
topology by these speed estimates. The listed data therefore
lie in a common compact metric space, using weak compactness
and metrizability on bounded balls of separable Hilbert spaces.
Extract a weakly convergent subsequence of the finite measures
with limit $\mu$. Extract also the weak limits of the common
residual functions $\beta_i$ and of $D$, as before.

Every point of the support of $\mu$ is approached along a
subsequence by individual data rows. This follows by testing
nested neighborhoods of that point with positive limiting
mass. Hence on the support the limiting paths, gradients
and masked residuals obey (4)–(5) **row by row**, with $b$
in place of the limiting readout and the same $\bar\beta_i$
for every row. Integrating the velocities identifies their
limits with actual path derivatives. Use $Z_i$ for the
limiting shifted rectifier of such a normalized row.

More explicitly, test (2) on the time square as in §3.
After division by $\delta M^2$ its right side is an integral
over the row measure, up to a vanishing testing error, of
\[
  \dot p(t)(p(t)-p(s))+
        \sum_i y_i\beta_i(t)b (Z_i(t)-Z_i(s)).
\]
At a finite stage $Z_i$ denotes the corresponding shifted
rectifier on the interpolated $U$. Replacing the pre-step paths
by interpolants costs $O(N^{-1/2})$ in the uniform norm,
uniformly over the normalized rows, and replacing the starting
readout on the comparison cell by $b$ costs at most $\delta$.
After pairing with an $L^2$ test on the square each displayed
expression is a bounded continuous function of the row data
and the common weak residual coordinates. This uses uniform
convergence of the displacement factors including the extended
offset conventions, and weak convergence of the velocities
and residuals against the resulting strongly convergent tests.
The joint space is compact, so varying the common coordinates
along their convergent sequence causes uniformly vanishing
errors in these pairings. Weak convergence of the measures
now gives the integrated version of (6).

The distributional derivative argument applies with the
right side integrated over $\mu$. Indeed the difference
quotients converge in $L^2$ for each row, and the integrated
pairings are dominated by a common constant from the velocity
bounds, by Cauchy–Schwarz. The row functions can also be used
as measurable $L^2$-valued coordinates, since the norm and
weak Borel sets agree here by separability. Thus the limit
derivative is
\[
          D_*'=\int (|\dot p|^2+\|\dot U\|^2)\,d\mu .
\]
The integral form of (4) gives the same lower bound for the
difference of half averages. The two normalized sums on the
right of (3) converge, before their scalar multipliers, to
$\int b^2\int_{1/4}^{3/4}\bar R\,dt\,d\mu$ and
$\int b^2\,d\mu$, respectively. These use only the stored
weak active residuals and the uniform readout approximation.
The $\epsilon$ term still normalizes to exactly $-\epsilon$,
even if gradient energy disappears in weak convergence.
The contradiction proves (3) for varying widths. The constants
in (8) outside the initial terms are already width independent.
Section 5 applies separately to each finite trajectory.
