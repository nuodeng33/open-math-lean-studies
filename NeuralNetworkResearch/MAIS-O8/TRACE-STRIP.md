# O8 — a quadratic trace strip and an obstruction to weak word counting

Fix the original simultaneous logistic update, finite width, an
absolutely continuous initialization and one of
\[
 L=4,\quad 0<\varepsilon<28/55,\qquad
 L=5,\quad 0<\varepsilon<110/239,\qquad
 L=6,\quad 0<\varepsilon<16/37 .
\]
On a trajectory with exactly two survivors whose parameters
converge to finite limits, put
\[
 Q=\frac{\eta}{4}\sum_i\omega_i z_{\cdot i,*}z_{\cdot i,*}^{\top},
 \qquad z_{ji,*}=[u_{j,*}\cdot x_i]_+,\qquad
 P=I-Q,\qquad q_-\le q_+\ \text{the eigenvalues of }Q .
\]

**Theorem.** For every fixed $0<\delta<1/4$ there are finite
$K>0$ and $\eta_0>0$ such that at every fixed $0<\eta<\eta_0$
the above convergent two-survivor event subject to
\[
 \begin{gathered}
 Q_{12}>0,\qquad q_-\ge\delta,\qquad
                   |q_--2|,\ |q_+-2|\ge\delta,\\
              |2-\operatorname{tr}Q|\ge K\eta^2
 \end{gathered}                                                   \tag{1}
\]
is null. Constants may depend on the data, width and $\delta$.
There is no lower cutoff on the positive overlap.

This narrows the trace exclusion in
[the curvature proof](CONVERGENT-PAIR-CURVATURE.md). Sections
4–5 give an obstruction to extending its word argument to the
remaining strip. In a balanced length-five example even the
**exact linearized mask products at a fixed step**, with weak
choices on tied gates, admit all binary sequences of pairs.
The example concerns an upper counting method. It gives no
non-null basin or nonlinear trajectory.

## 1. Reduction to nearby opposite multipliers

Choose a fixed $\zeta\in(0,\delta/4)$ so small that
$4(L+1)^2(2\zeta)^2<1/2$. For $|2-\operatorname{tr}Q|\ge\zeta/2$
use the curvature theorem with cutoff $\zeta/2$. Otherwise
\[
       q_+\le 2-\delta+\zeta/2<2-\delta/2 .
\]
Both eigenvalues of $P$ have absolute value at most
$1-\delta/2$. Reset after the last death and discard finite-time
ties and readout zeros. Write $a$ for the signed readout vector,
$A=\|a\|$, $h=\eta H(u)$ for the scaled hidden half-gradient
potential in [§1 there](CONVERGENT-PAIR-CURVATURE.md#1-identities-at-a-convergent-endpoint).
The drift proof of (10) in that note uses only the spectral
bounds away from zero and two on $Q$, independently of its
trace. Thus on a late tail
\[
 \begin{split}
   A_{i+n}&\le C(1-\delta/4)^n A_i,\qquad
   a'=Pa+h+e,\quad \|e\|=o_i(A),\quad \|h\|\le C\eta^2 A,\\
       |h_{j,i}|&\le C\eta^2\sum_{n\ge0}|a_{j,i+n}| .
 \end{split}                                                       \tag{2}
\]
The last bound follows by summing individual hidden increments
using balance. Time errors can be made arbitrarily small on
each trajectory at its fixed step. Constants $C$ may change
and are uniform in $Q$, $K$ and small steps in this regime.

If both multipliers have magnitude at most $\zeta$, then
$A'\le2\zeta A$ on a tail. The full $4(L+1)^2$ mask count per
step and at least two hidden balance constraints give nullity
by [the retained slice, §4](CONVERGENT-PAIR-CURVATURE.md#4-volume-and-the-required-mask-count).
Otherwise the two multipliers have opposite signs, since their
sum has magnitude below $\zeta/2$. Their magnitudes $M>m$
satisfy
\[
       \zeta/2\le m<M\le1-\delta/2,\qquad
       \Delta=M-m=|2-\operatorname{tr}Q|\ge K\eta^2.
\]
The signed eigenvalues are separated by at least $\zeta$.

## 2. Uniform selection down to the quadratic scale

The ratio $t$ of the larger-multiplier component magnitude to
the smaller one in the eigenbasis of $P$ has lower comparison
\[
             t'\ge\frac{Mt-C\eta^2(1+t)}{m+C\eta^2(1+t)}
\]
when the numerator is positive, by (2). The comparison is
increasing and extends to $t=\infty$. Put $b=C_1\eta^2/\Delta$
with $C_1$ large and $K$ larger so $b\le1/4$. For
$b\le t\le1/b$, $(1+t)^2/t\le4/b$. Subtracting $t$ in the
comparison leaves numerator
$\Delta t-C\eta^2(1+t)^2\ge\Delta t/2$ and denominator at most
two. Hence this interval has growth by at least $1+\Delta/4$,
and the upper exit persists. At the fixed positive step, this
puts $a$ eventually within relative error $O(\eta^2/\Delta)$ of
one selected eigenline.

Write $a=xv+yv^\perp$ for that line, with signed multipliers
$\lambda,\mu$ respectively. Put
\[
         c=|v_1 v_2|=\frac{Q_{12}}{|\lambda-\mu|}>0,\qquad
                        U_i=\sup_{n\ge i}|y_n/x_n| .
\]
Take the tail late enough that $\|e\|\le c\eta^2 A$. Since
$A\asymp |x|$ and $\sum_j |v_j v^\perp_j|=2c$, (2) gives
\[
 |y_{i+1}-\mu y_i|\le C\eta^2(c+U_i)|x_i|,\qquad
                 |x_{i+1}/x_i-\lambda|\le C\eta^2 .
\]
If $|\lambda|>|\mu|$ divide the first estimate by $|x_{i+1}|$
and take upper limits. In the other case bound $|\mu||y_i/x_i|$
by $(|\lambda|+C\eta^2)|y_{i+1}/x_{i+1}|+C\eta^2(c+U_i)$.
Both give $\Delta U_\infty\le C\eta^2(c+U_\infty)$. Absorb
for large $K$ and reset using $c>0$ at this endpoint. Then
\[
  |y/x|\le Cc\eta^2/\Delta,\qquad |a_j|\asymp |v_j|A,\qquad
                  |a'_j/a_j-\lambda|\le C\eta^2/\Delta .          \tag{3}
\]
Indeed $|v_j|\ge c$. The unselected component in $a'-\lambda a$
has coefficient $\mu-\lambda$ of bounded magnitude, and each
individual future sum bounds $h_j$ by $C\eta^2|v_j|A$.
The last estimate therefore holds even on the small row. Only
the tail time has used the actual positive overlap.

## 3. A fixed tolerance in the mask counts and volume

We justify the use of (3) with error $C/K$ in place of an error
tending to zero with the step. For
$r=|\lambda|\in[\zeta/2,1-\delta/2]$ prescribe a common small
tolerance $\epsilon<\min(\zeta/4,\delta/4,1/100)$ on both
signed ratios about $\lambda$. The signs then either stabilize
or alternate on both rows. Each magnitude ratio is in
$[r-\epsilon,r+\epsilon]$, so each tied gate divided by
$\eta |a_j|$ stays uniformly bounded by summing its future
increments. The hidden step on row $j$ is
$\eta a_j(k_m+o_i(1))$ for its unsigned masked half-gradient
$k_m$. This uses only the vanishing joint logits.

For each row with ties the logarithmic mask word rate on
countable localizations is at most
\[
                              \tfrac32\log(1/r) .                  \tag{4}
\]
Here are the tolerance details in applying
[the curvature counts, §§4–5](CONVERGENT-PAIR-CURVATURE.md#5-fixed-and-alternating-signs).

* With fixed signs the classification before volume uses
  balance and the vanishing logits. The zero-slope exclusion
  uses the positive lower ratio and the individual geometric
  upper bound. Every remaining changing tie gives a scalar
  two-branch map of slope $r^{-1}$ up to
  $O(\epsilon)+o_i(1)$ on bounded states.
* With alternating signs the normalized start and middle
  displacements in (16) there use the actual two ratios
  $r_1,r_2\in[r-\epsilon,r+\epsilon]$. Each is at most
  $1-\delta/4$ and at least $\zeta/4$. This suffices for the
  single-tie and length-four persistent comparisons and for
  the strictly signed projections in the multiple-tie proof.
  In its finite-potential comparisons the possible gradient
  differences form a fixed finite set. For a nonzero difference
  their squared norm absorbs the $O(\epsilon)+o_i(1)$ error
  in expanding the two squared norms, at sufficiently small
  tolerance. In the mixed double case the remaining scalar
  map has slope $r^{-2}$ and the same order of error. For
  vertical ties the split $r>0.44$ gives $r_1>0.43$ and
  $r\le0.44$ gives $r_1<0.45$. Thus the same strict
  projection margins hold. The possible five words per
  pair in the latter range satisfy (4) by $5(0.44)^3<1$.
* For every scalar reduction the left offset strictly exceeds
  the right offset. For slope $\beta=r^{-1}$ or $r^{-2}$
  the [weak word bound](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test)
  on a fixed bounded starting interval is
  $O_\beta((j+1)\beta^j)$. Choose $j$ with the count strictly
  below $\beta^{3j/2}$. The list covers nearby parameters and
  sufficiently small uniform errors by compactness of the
  states and the weak inequalities at zero. Keep the strict
  slack, then take a finite cover of the compact parameter
  interval for each of the finitely many reductions.
  This gives a positive common tolerance. For pairs divide
  the rate by two. Eventually periodic words have zero rate.

With $b$ tied rows, $0\le b\le2$, the terminal hidden tube
has codimension at least $2+b$ by §4 of the curvature proof.
Use a rational upper ratio $d\in(r+\epsilon,r+2\epsilon)$.
At $\epsilon=0$ the upper exponent
\[
          (2+b)\log(r+2\epsilon)+\tfrac32 b\log(1/r)
\]
is at most $\log(1-\delta/2)<0$. Decrease $\epsilon$ to
preserve a uniform strict gap. Choose $K$ large enough for
(3) within this tolerance, then take the step small enough
for the preceding estimates and the $O(\eta)$ inverse volume
cost of (14) there. Both initial readout coordinates are fixed
on the slice. The common ball, ratio, tube constants and
word lists can be chosen from countably many possibilities as
in §6 there, with a fixed parity adjustment for the pair
counts. The numerical volume inequality concerns the full
localized list, using any one trajectory supplying the
localization. Fubini, finite-time absolute continuity and
the earlier cutoff $\zeta/2$ give (1). No varying spectral
cutoff was substituted into the step bound of that theorem.

## 4. Binary weak words at trace two

Take $L=5$, $\varepsilon=1/5$ and the hidden rays
\[
        u=(48,-5,-16),\qquad v=(15,20,-14).
\]
In units of $1/125$ the data weights are $21$ at coin five
and $1$ otherwise. Both rays are balanced. The first has a
single tie $X=(1,0,3)$ and the second has none. The three
unscaled activation Gram sums with these integer weights are
$2368,3774,62280$ in order $11,12,22$. Hence the squared
correlation is $\rho^2=10693/110720$. Choose
\[
  s=1/16,\qquad c^2=s(2-s)\rho^2,\qquad c>0,\qquad
  Q_0=\begin{pmatrix}s&c\\c&2-s\end{pmatrix},\qquad
  R=(1-s)^2+c^2=\frac{25243483}{28344320}.
\]
This is the actual scaled Gram for positive ray factors
$\sqrt{500s/(\eta\,2368)}$ and
$\sqrt{500(2-s)/(\eta\,62280)}$. Its eigenvalues
$1\pm\sqrt R$ are strictly between $1/20$ and $2-1/20$.
The two hidden half-gradients on the first row and the
fixed one on the second are respectively
\[
   k+m e,\quad m=\pm1,\qquad h,\qquad
   k=(-3,-32,1)/500,\quad e=X/500,\quad h=(36,113,200)/250 .
\]
The bit $m=+1$ denotes on. In particular $k\perp e$.

For rational coordinates multiply both the second readout
and its hidden displacement by $c$. This similarity leaves
the gradient blocks unchanged, and gives the readout matrix
\[
 P_0=\begin{pmatrix}1-s&-1\\-c^2&s-1\end{pmatrix},
 \qquad P_0^2=R I .
\]
Write $A=(-1,s)^\top$, $B=P_0 A$ for the initial and middle
readout vectors in these coordinates. Here $A_1=B_1=-1$.
Measure hidden displacements in units of $\eta$. The leading
system advances readouts by $P_0$ and adds the current
readout times its masked half-gradient to each hidden block.
This omits the order-$\eta^2$ feedback in the readout equation
of §5. Thus the readout at the next start is $R A$. Use
\[
 W_1=2k/(1-R),\qquad W_2=-h(A_2+B_2)/(1-R).
\]
At the start $X\cdot W_1=0$. A weak choice of either bit $m$
gives middle displacements
\[
              W_1^o=W_1-k-m e,\qquad W_2^o=W_2+h A_2 .
\]
Thus the middle first-row gate has strict sign $-m$.
The two increments sum to $-2k$ on the first row and to
$h(A_2+B_2)$ on the second, giving next start $R W$.
Scaling by $R$ and repeating allows both choices at every
pair independently. These are weak linearized words, where a
zero gate permits either bit. Actual training uses the
specified deterministic convention at zero.

## 5. Persistence for exact derivative products in the strip

The ambiguity persists for the full endpoint linearization
after a small trace adjustment. We give the construction to
avoid attributing it solely to errors in the leading system.
Scale both hidden limits of §4 by $\sqrt{\alpha}$ so the Gram
is $\alpha Q_0$. In the same similarity coordinates put
$P_\alpha=I+\alpha(P_0-I)$ and let $K_m$ have columns
$k+m e,h$ in their respective disjoint hidden blocks. At zero
readouts the exact derivative of the analytic mask extension is
\[
         L_m=\begin{pmatrix}P_\alpha&\eta K_m^\top\\
                               \eta K_m&I\end{pmatrix}.
\]
Use unknowns $a,b,r,\alpha$ near $s,B_2,R,1$. In this section
write $A=(-1,a)^\top$, $B=(-1,b)^\top$ and
\[
         W_1=\frac{2k}{1-r},\qquad W_2=-\frac{a+b}{1-r}h .
\]
The start $(A,\eta W)$ has first gate displacement zero.
For either first bit $m$, the middle hidden vector is
$\eta W^o$ with $W^o=W+K_m A$ and the same strict opposite
middle bit as before. Thus $H_e=K_m^\top W$ and
$H_o=K_{-m}^\top W^o$ are independent of $m$ and equal
\[
 H_e=\binom{2\|k\|^2/(1-r)}{-(a+b)\|h\|^2/(1-r)},\qquad
 H_o=\binom{(1+r)\|k\|^2/(1-r)+\|e\|^2}{-(ra+b)\|h\|^2/(1-r)} .
\]
For $t=\eta^2$ impose the four scalar equations
\[
           B-P_\alpha A-t H_e=0,\qquad
           r A-P_\alpha B-t H_o=0.                              \tag{5}
\]
The first gives the prescribed middle readouts, the second
the next readouts. The next hidden displacement is then
$r\eta W$ by construction. Thus both $L_{-m}L_m$ take the
same starting vector to $r$ times itself, with the intermediate
bit required by the weak sign test.

At $t=0$ the stated base point solves (5). With $p=1-s$,
the Jacobian there in variable order $a,b,r,\alpha$ is
\[
 \begin{pmatrix}
  1&0&0&A_1-B_1\\
  p&1&0&A_2-B_2\\
  0&1&A_1&B_1-R A_1\\
  R&p&A_2&B_2-R A_2
 \end{pmatrix}.
\]
Its determinant is $2(1-R)>0$. The analytic implicit function
theorem gives a solution for all sufficiently small $t$.
It has $\alpha>0$, $0<r<1$ and maintains the strict spectral
bounds of §4 by continuity. Differentiating (5), the Jacobian
times the derivative vector at zero equals $(H_e,H_o)$ there.
This gives
\[
       2-\operatorname{tr}(\alpha Q_0)
       =\frac{5498886656}{9690115625}\,\eta^2+O(\eta^4).
\]
Thus this family lies at a genuine quadratic distance from
trace two. It is inside the unexcluded strip on increasing
$K$ in (1) to at least one.

There are $2^n$ distinct weak words of $n$ pairs on this
single starting vector. The limiting hidden constraints used
in §3 have total codimension three. With pair shrinkage $r$,
even the product $2r^3$ is strictly greater than one for small
steps, since $2R^4>1$. Charging a fourth constraint at that
same rate would still give $2r^4>1$. A count of all these
weak words times the common tube estimate therefore gives
no decay. The words share a starting vector, so their count
gives no lower bound on volume. Restricting to actual strict
trajectories could materially reduce the count. Nullity for
the full trace strip remains open here.

## Replay

Run `python -B verify_o8_trace_strip.py` with SymPy. It checks
the data, leading weak pairs, exact derivative-product
identities, Jacobian, trace coefficient and strict inequalities
by rational arithmetic. The tail estimates, implicit existence
and volume comparisons use the proof above.
