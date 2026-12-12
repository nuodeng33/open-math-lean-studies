# O8 — a symmetric switching gate at low curvature

**Theorem.** In the setting of [the rational single-gate theorem](RATIONAL-SWITCH-RETURN.md#1-statement),
the same null-basin conclusion holds for $\alpha=1/2$ at every
sufficiently small fixed positive step. This case has equal and
opposite gate slopes. The proof uses the symmetry of the linear
parts in the two chambers and the second-order control of the
transverse ratio.

## 1. Coordinates and products

Retain $A,D,Z,h,k,Q,y,y_0,y_*,d_0,d$ from §§1–2 of that proof.
Those sections through (3) require only $0<\alpha<1$, since they
precede the use of the rotation denominator. We need only the
range of sufficiently small $\delta=d_0>0$. Thus
\[
 Q\le\delta,\quad h,k=O(\delta),\quad
 y=D/A=y_*+O(\delta^2),\quad y_*=y_0+O(\delta),\qquad
 A'/A=1-\delta+O(\delta^2).
\]
All uniform bounds are after a late tail reset, with the fixed
parameters chosen before taking time to infinity.

At a step with $\sigma=\operatorname{sgn} Z$ the update in the
column vector $(A,D,Z)$ is a matrix times that vector plus
$o_i(A)$ as time $i\to\infty$. Write
\[
 L=\begin{pmatrix}1-Q&-h\\-h&1\end{pmatrix},\quad
 C_1(\sigma)=\begin{pmatrix}L&\sigma a_1\\\sigma b_1^\top&1\end{pmatrix},
 \qquad a_1=b_1=(-k/2,0)^\top .
\]
These are precisely the linear parts in (1) there. The remaining
hidden coordinate is along the limiting line and enters only the
error, since its curvature tends to the indicated $Q$. In particular
$L v=(1-\delta)v$ for $v=(1,y_0)^\top$. Its other eigenvalue is
$1+h y_0\le1+\delta$.

Define a word $W_1(\sigma)=\sigma$ and concatenate
$W_{2N}(\sigma)=W_N(\sigma)W_N(-\sigma)$ for dyadic $N$.
In time order the product acting on vectors is
\[
 C_{2N}(\sigma)=C_N(-\sigma)C_N(\sigma),\qquad
 C_N(\sigma)=\begin{pmatrix}B_N&\sigma a_N\\
                            \sigma b_N^\top&d_N\end{pmatrix}.
\]
Here $d_N$ is a matrix entry, distinct from the decay parameter $d$.
Multiplication gives
\[
 \begin{split}
 B_{2N}&=B_N^2-a_N b_N^\top,& d_{2N}&=d_N^2-b_N^\top a_N,\\
 a_{2N}&=(B_N-d_N I)a_N,&
 b_{2N}^\top&=b_N^\top(d_N I-B_N).
 \end{split}                                                   \tag{1}
\]
At every fixed $\delta$ the words used below have a finite
maximum length. The endpoint errors accumulated through any of
these words are $o_i(A)$, since the finitely many matrices have
bounded norms and the ratios on this tail are bounded. We will
take the tail sufficiently late even relative to the smallest
nonzero scale of these finitely many products.

## 2. A nonvanishing translation after repeated pairing

Fix $\tau=1/100$. All estimates in this section are uniform over
dyadic $N$ with $N\delta\le\tau$ as $\delta\downarrow0$. Define
\[
 D_N^0=1-(1-\delta)^N,\qquad t_1=k/2,\quad t_{2N}=D_N^0 t_N .
\]
We prove
\[
 \|B_N-L^N\|+|d_N-1|=O(N\delta^2),\quad
 \|b_N\|=O(t_N),\quad
 b_N^\top v=-t_N(1+O(\delta\log(2N))).                     \tag{2}
\]

First $C_N(\sigma)$ is a product of matrices $I+O(\delta)$,
so the full norm is at most $\exp(C N\delta)$ for a fixed data
constant $C$. To bound the off-diagonal vectors without a large
constant in their recurrence, note that the order-one diagonal
errors vanish. More precisely, put
$E_N=\max(\|B_N-L^N\|,|d_N-1|)$ and
$F_N=\max(\|a_N\|,\|b_N\|)$. As long as $F_N\le k/2$ at
preceding levels, (1) gives
\[
 E_{2N}\le 2\exp(C N\delta)E_N + k^2/4 .
\]
Divide by $2N$ and iterate, using $E_1=0$ and the geometric sums
of $1/N$ and $N\delta$ over dyadic levels. This gives
$E_N\le C' N k^2$ with a constant independent of the level.
Hence
\[
 \|B_N-d_N I\|\le e^{N\delta}-1+2C' N k^2<1/2
\]
for all sufficiently small $\delta$ in the specified range.
By induction $F_N\le k/2$ throughout. This proves the first
bound, including when $k/\delta$ is large but bounded by the data.

Put $J_N=(d_N I-B_N)/D_N^0$ and
$J_N^0=(I-L^N)/D_N^0$. Since $D_N^0\ge N\delta/2$,
$\|J_N-J_N^0\|=O(\delta)$. The symmetric matrix $J_N^0$
fixes $v$ and has norm at most
$(e^{N\delta}-1)/(1-e^{-N\delta})=e^{N\delta}$.
Thus products of either set of matrices in increasing dyadic
order have bounded norm, including every subproduct, since
$\sum N\delta\le2\tau$ and there are $O(1+\log N)$ factors.
A telescoping product comparison costs $O(\delta\log(2N))$.
By (1), $b_N^\top/t_N$ equals $(-1,0)$ times the ordered product
through level $N/2$. Evaluating its unperturbed counterpart on
$v$ gives $-1$, proving the other two bounds in (2).

In particular
\[
                 l_N=-b_N^\top(1,y_*)^\top>0,\qquad
                 l_N/t_N\to1
\]
uniformly. This use of the **actual** translation at $y_*$
avoids a relative error larger than the expansion in short blocks.

## 3. Pairing on the actual trajectory

Suppose the sign itinerary on a tail is a concatenation of
$W_N(\sigma)$ blocks. This holds initially for $N=1$.
At block starts use $x=Z/(l_N A)$, and write $x'$ for the
next block start in these same units. The last row of the
product, $y-y_*=O(\delta^2)$, and (2) give, for $|x|\le3$,
\[
 x'=\beta_N(x-\sigma)+O(N\delta^2),\qquad
 \beta_N=(1-\delta)^{-N},\quad \sigma=\operatorname{sgn}x . \tag{3}
\]
Indeed the exact denominator $A_{i+N}/A_i$ differs from
$(1-\delta)^N$ by $O(N\delta^2)$ by multiplying the single-step
ratio bounds. The numerator after division by $l_N A$ is
$d_N x-\sigma+O(\delta^2)+o_i(1)/l_N$. We can make the last
error smaller than $\delta^2$ simultaneously at all these levels.
This numerator expression also applies outside the bounded interval.

A tail of constant block signs or of alternating block signs
is a periodic mask word and has null basin in this setting.
Indeed for each prescribed infinite periodic word the readout
contracts at rate at most $1-\delta+O(\delta^2)$ and the
absolute determinant of each extension is at least
$1-Q-O(\delta^2)\ge1-\delta-O(\delta^2)$ at the limit.
The distance to the fixed hidden line contracts by summation of
future steps. The three shrinking dimensions and the one inverse
determinant cost give a factor at most
$1-2\delta+O(\delta^2)<1$ per step in the localized volume
estimate of [the rational argument, §5](RATIONAL-SWITCH-RETURN.md#5-pullback-volume-at-the-actual-fixed-step).
Only countably many periodic words, starts and neighborhoods
are needed.

Outside these null events there are infinitely many sign changes
and infinitely many repeats at the present block level.
For brevity put $\beta=\beta_N$, $a=\beta-1$. Here
$N\delta\le a\le 2N\delta$ for small $\delta$, so errors in
(3) are at most $a/100$ after uniformly decreasing the range
and choosing a late tail. At a change the numerator formula
and $d_N>0$ bound $|x'|\le\beta+a/100$ by taking the time errors
small enough. Equation (3) then preserves $|x|\le 1+2a$,
since $|x-\sigma|\le1$ on that interval.

At a repeat $\sigma'=\sigma$, the same bound gives
$|x'|\le2a\beta+a/100<1/4$. Starting with this new block,
whenever $0<|x|\le1/4$, the sign flips on the next block
and the two-block update satisfies
\[
                  x''=\beta^2 x-\sigma\beta a+E,
            \qquad |E|\le(1+\beta)a/100 .
\]
At $|x|=0$ the absolute value of the affine part on either
side is $\beta a$. At $|x|=1/4$ it is
$\beta^2/4-\beta a=1/4-(3\beta-1)a/4$.
Both are less than $1/4$ with room for the error since
$0<a\le0.02$. By affinity the two-block map preserves the
small interval. Thus each successive pair starts there and
has opposite signs **within** the pair. This proves the
concatenation property at level $2N$, allowing a new tail start.
There was no assumption of a fixed sign at consecutive pair starts.

## 4. A last block on a compact expansion interval

Take the largest dyadic $N$ with $N\delta\le\tau$, so
$\tau/2<N\delta\le\tau$. Applying §3 at the preceding levels
yields the $N$-block description on a late tail. For each fixed
step and endpoint the induction is finite. At this last level the
normalized block starts satisfy $|x|\le2$ eventually by the same
change and persistence bound, or periodicity already applies.

Now $\exp(\tau/2)\le\beta_N\le\exp(2\tau)$ and the error in (3)
is $O(\delta)$. By [the weak scalar bound](WEAK-RETURNS-AND-CURVATURE.md)
the number $V_j$ of length-$j$ weak words for
$x'=\beta(x-\operatorname{sgn} x)$ from $[-2,2]$ has exponential
rate at most $\beta$. For each $\beta$ in the compact interval
fix $j$ with $V_j\beta^{-2j}<1$. The same list suffices in
a neighborhood at small enough errors by taking convergent
subsequences of the bounded starts and finitely many words.
A finite cover suffices.

The actual step uses the same two analytic extensions as in §3.
Choose strict rational upper ratio and lower absolute determinant
bounds $a_*,b_*$ with $a_*=1-\delta+O(\delta^2)$ and
$b_*=1-\delta+O(\delta^2)$. Localize to a bounded open ball on
which both extensions are injective and obey the determinant
bound. Since
\[
             (a_*^3/b_*)^N=\beta_N^{-2}\exp(O(N\delta^2)),
\]
the neighborhoods can be chosen so $V_j(a_*^3/b_*)^{Nj}<1$
for all sufficiently small $\delta$. Indeed choose them with
strict slack first and use the finite cover. Each sign at
the final block level fixes its entire $N$-letter word. After
$mjN$ actual steps, terminal volume is $O(a_*^{3mjN})$ on the
localization by the readout and two transverse coordinates.
At most $V_j^m$ words occur, with inverse volume cost at most
$b_*^{-mjN}$ each. The total tends to zero.

The countable union includes $N$, the actual tail start time,
the finite list choices and rational localizations. The endpoint
itself need not be fixed within a localization since the line
is fixed. Finite-time absolute continuity proves the claim for
small $\delta$. As in the rational argument combine with the
previous bounded switching theorem away from $Q=0$ to finish.
