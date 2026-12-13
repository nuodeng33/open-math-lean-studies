# O8 — coverage by a large locked row with growing offsets

Use the simultaneous positive-diversity update, length \(L\ge4\),
finite width and fixed step \(\eta>0\). A group of locked rows
has the same readout sign. Its complement may have growing
parameters and changing masks and signs. We give a coverage
estimate at a prescribed horizon, then use the opposite corner
of the grid to rule out the estimates holding at every late
horizon under strict training accuracy.

The geometry is from
[the intercept and coverage argument](QUIET-STRETCH-EXCLUSION.md#3-every-correct-gate-is-eventually-large).
We use only that argument from the quiet-stretch proof. Here
the wrong-gate bound comes directly from strict correctness.
We keep the entry terms on a finite suffix because the largest
locked row can depend on the horizon.

## 1. Assumptions and conclusions

Orient the common sign to be positive. If it was negative,
negate every label and readout and exchange the last two
coordinates of every input and hidden vector. This preserves
the signed logits, gate evaluations and update equations.
Write \(x_i=(1,p_i,c_i)\), \(y_i=\operatorname{sgn}(c_i-p_i)\).
The original grid has \(0\le p\le L,\ 1\le c\le L\), the
exchanged grid \(1\le p\le L,\ 0\le c\le L\). Both omit
\(p=c\). The weights \(\omega_i>0\) stay with their inputs.
Set
\[
 B=2L+1,\qquad \xi=\frac{1}{16L(2L+3)},\qquad
 F_i=y_i\sum_j a_j[u_j\cdot x_i]_+,\qquad
 w_i=\frac{\eta\omega_i}{1+\exp F_i},\qquad \tau=\sum_i w_i.
\]
For a row with \(z_i=u\cdot x_i\) we have
\[
 \Delta a=\sum_i w_i y_i[z_i]_+,\qquad
 \Delta u=a\sum_{z_i>0}w_i y_i x_i .
\]
Use \(\mathcal R=\{i:y_i=1\}\) and
\(\mathcal W=\{i:y_i=-1\}\), the matching and opposite
classes for the locked rows.

Suppose on a fixed tail that \(F_i>0\) for all inputs,
\(\tau\le\xi/(4B^3)\), and each row of a fixed nonempty
group \(U\) satisfies
\[
   t=u_2-u_1>0,\qquad t/2\le a\le3Bt,\qquad \|u\|\le2Bt.
                                                               \tag{1}
\]
These are consequences of
[the locked cone](SQUARED-RESIDUAL-ESCAPE.md#1-rows-that-never-lock).
Assume for the other rows
\[
          x_{{\rm rest},k}=\sum_{j\notin U}
           (a_{j,k}^2+\|u_{j,k}\|^2)=O(\sqrt{\log(k+2)}).
                                                               \tag{2}
\]

**Finite-horizon conclusion.** Fix \(c_0>0\). At every
sufficiently large horizon \(n\), each row in \(U\) with
\(T=t_n\ge c_0\sqrt{\log(n+2)}\) satisfies
\[
                u_n\cdot x_i\ge T/(8L)\quad(i\in\mathcal R).
                                                               \tag{3}
\]
In particular at any such horizon with at least one such row,
\[
 \min_{i\in\mathcal R} F_{i,n}\ge T^2/(16L)-O(\sqrt{\log(n+2)}),
 \qquad
 \max_{i\in\mathcal W} F_{i,n}\le O(\sqrt{\log(n+2)}).
                                                               \tag{4}
\]

**Consequence.** Under these assumptions it is impossible
that \(\max_{j\in U} t_{j,n}\ge c_0\sqrt{\log(n+2)}\) at
every sufficiently large \(n\). This conclusion allows any
finite number of other rows. It uses the lower bound at
all late horizons, whereas (3) applies even on a subsequence.

## 2. Choosing the suffix

Fix the tested row and horizon. All estimates below are
uniform in this choice. As \(n\) ranges over the tested
horizons, \(T\to\infty\). On the common tail,
\[
   \Delta t=a\sum_{z_i>0}|c_i-p_i|w_i\ge0,\qquad
   |\Delta u_0|\le\Delta t .
\]
In particular \(|u_0|\le t+C\), with \(C\) fixed by the
finitely many rows at the tail start. Put
\[
             D=u_0-u_2,\qquad Y=u_0+t/2 .
\]
For every step the absolute changes of each \(z_i,t,D,Y\)
are bounded by \(aB^2\tau\le\xi t\), by (1) and the input
bounds. This also gives \(t'\le2t\).

Take the suffix starting at the first tail vertex \(l\)
with \(t_l\ge T^{3/4}\). For large \(n\) the preceding
vertex exists, so \(t_l\le2T^{3/4}\). Throughout this
suffix \(|u_0|\le5t/4\). The absolute contribution from
the other rows outside \(U\) to any logit is at most
\(B x_{\rm rest}/2=O(\sqrt{\log(n+2)})=O(T)\).
All rows of \(U\) give nonnegative outputs. At a negative
example strict correctness therefore forces
\[
     a[z_i]_+\le O(T),\qquad
     \max_{i\in\mathcal W}[z_i]_+/t
              \le O(T/t^2)=O(T^{-1/2})\le\xi.                \tag{5}
\]
This is uniform through the terminal vertex, regardless
of any earlier behavior of the selected row.

## 3. Two intercept bounds with the entry terms retained

Write \(b=u_0/t,\ r=u_1/t\), so
\[
                 z_{pc}/t=b+c+(p+c)r .
\]
The change in \(D\) is \(a\sum_{z_i>0}w_i y_i(1-c_i)\).
Thus it can increase only at an active wrong input with
\(c\ge2\). Wrong inputs at \(c=0\) give a negative term,
and those at \(c=1\) give zero. At a triggering input
\(b+c>0\) and \(p+c\ge2c+1\), whence
\[
       r>-\frac{b+c}{p+c}
           \ge-\frac12-\frac{b-1/2}{2c+1}.
\]
Use \(z_{21}/t\le\xi\) from (5). Substitution gives
\((1-3/(2c+1))(b-1/2)<\xi\), and then
\[
       D/t=b-1-r<(1+1/(2c+1))(b-1/2)\le3\xi .
\]
Immediately afterwards \(D'\le4\xi t\).
Using (1) at entry and monotonicity of \(t\), on the suffix
\[
                D\le\max(C_1 T^{3/4},4\xi t).                \tag{6}
\]

For the lower bound use \(X=x_{L,L-1}\) and \(z_X=u\cdot X\).
On any run with \(Y<-2L\xi t\), an active wrong input obeys
\[
  r+1/2>\frac{1-Y/t}{p+c},\qquad
  z_X/t>(1-Y/t)\big[(2L-1)/(p+c)-1\big] .
\]
Indeed \(p-c\ge1\) and \(p+c\ge1\) in both grids.
Unless the input is \(X\), we have \(p+c\le2L-2\),
contradicting (5). Throughout this low run
\[
                   J=Y-z_X/\|X\|^2
\]
is nondecreasing. A matching activation contributes
\(1+(c-p)/2-X\cdot x_{pc}/\|X\|^2\ge1/2\) in units \(aw_i\),
since \(X\cdot x_{pc}\le\|X\|^2\) on the grid. The only
possible opposite activation \(X\) contributes
\(-1/2+1=1/2\).

At an entrance after \(l\), we have \(Y\ge-(2L+1)\xi t\)
from the preceding vertex, and \(J\ge-(2L+2)\xi t\)
by (5). On a run already low at \(l\), both \(Y_l,J_l\)
are at least \(-C_2 T^{3/4}\) by (1). At every pre-step
in a low run with \(X\) active, \(Y\ge J\) and \(Y\)
can drop by at most \(\xi t\). At any other pre-step
in the run \(Y\) cannot decrease. Thus both types of
entrance give, including outside the low runs,
\[
             Y\ge -C_2 T^{3/4}-(2L+3)\xi t .                 \tag{7}
\]
In particular the initial low run need not end before
the horizon.

For \(t\ge T^{7/8}\) the entry terms divided by \(t\)
are \(O(T^{-1/8})\), at most \(\xi\) for large \(T\).
Using \(4(b-1/2)=(z_{21}+3D)/t\), (5)–(7) give
\[
         -1/2-(2L+4)\xi\le b\le1/2+4\xi.                     \tag{8}
\]

## 4. Coverage at the terminal vertex

Let \(h\) be the first vertex with \(t_h\ge T^{7/8}\)
on the suffix, so \(t_h\le2T^{7/8}\). At any vertex
from \(h\) through \(n\) with an active wrong input,
\[
                  r+1/2>(1/2-b)/(p+c)
\]
for that input. For a matching input \((p',c')\),
\[
     z_{p'c'}/t=b+(c'-p')/2+(p'+c')(r+1/2).
\]
If \(b\le1/2\), this is at least
\(b+1/2+(1/2-b)/(2L)\ge 1/(2L)-(2L+4)\xi\).
If \(b>1/2\), it is at least \(1-8L\xi\).
Both exceed \(1/(4L)\). Immediately after such a step
the matching gates exceed \(t'/(8L)\) since
\((1/(4L)-\xi)>(1+\xi)/(8L)\).

On any step with no wrong activation, each gate increases
by at least \(\Delta t/L\), using \(x_i\cdot x_j\ge1\).
Therefore a last wrong activation at or after \(h\)
gives (3), also if it occurs at \(n\) itself. If there
is none, each terminal gate is at least
\[
            -2B^2 t_h+(T-t_h)/L\ge T/(8L)
\]
for large \(T\), by (1) and \(t_h\le2T^{7/8}\).
This proves (3). Multiply by \(a_n\ge T/2\) and use the
common sign of \(U\) and (2) to obtain (4).

## 5. Growth at the opposite corner

Suppose now there is a qualifying row at every sufficiently
late horizon. The bounds (4) imply for some \(d>0\)
\[
 P_k=\sum_{i\in\mathcal R} w_{i,k}=O(k^{-d}),\qquad
 q_k=\min_{i\in\mathcal W} w_{i,k}
          \ge \frac{\eta\min_i\omega_i}{2}
                \exp(-C_3\sqrt{\log(k+2)}) .
\]
In particular \(P_k=o(q_k)\) and \(q_k\ge k^{-1/2}\)
eventually. The step \(\eta\) is fixed and positive here.

Choose a late vertex and the negative corner \(x_{L,c_*}\)
where \(c_*=1\) on the original grid and \(c_*=0\) on
the exchanged grid. Strict correctness requires a row
outside \(U\) with \(a<0\) and \(z_{L,c_*}>0\).
For this row put \(m=\max_{i\in\mathcal W}[z_i]_+>0\).
Both \((L-1,c_*)\) and \((L,c_*+1)\) are negative inputs.
Comparing their evaluations with the corner gives
\(-u_1\le m,\ u_2\le m\). For every input,
\[
        z_{pc}=z_{L,c_*}+(L-p)(-u_1)+(c-c_*)u_2\le Bm.
\]
Hence at every such vertex
\[
 \begin{aligned}
    -\Delta a &\ge m(q_k-BP_k)>0,\\
     \Delta z_i&\ge |a|(q_k-B^2P_k)\ge |a|q_k/2
                                  \quad\text{for all }i .
 \end{aligned}
\]
For the second inequality use the active negative corner,
the positive inner products and their upper bound \(B^2\).
Both the sign and the strict corner activation persist by
induction, with \(|a|\) bounded below by its starting value.
The corner gate grows at least as a positive constant times
\(\sqrt{k}\) by summation, contradicting (2). This proves
the stated consequence without requiring any restrictions
on sign changes in the other rows.
