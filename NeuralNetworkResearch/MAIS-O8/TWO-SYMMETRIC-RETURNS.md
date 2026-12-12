# O8 — two symmetric returns with different dyadic alignments

Take the original simultaneous logistic iteration, $L=5$,
$0<\varepsilon<110/239$, any fixed finite width and an absolutely
continuous initialization. Use the step-scaled activation Gram
matrix
\[
 Q=\frac{\eta}{4}\sum_i\omega_i z_{\cdot i,*}z_{\cdot i,*}^\top,
       \qquad z_{ji,*}=[u_{j,*}\cdot x_i]_+
\]
on a convergent pair of surviving units after the last death.

**Theorem.** There is a fixed $\theta_0>0$ such that, at every
sufficiently small fixed positive step, the following event is
null.

* Exactly two units survive, converge to finite parameters and
  have eventually negative readouts.
* Each has the symmetric recurring gate in
  [the length-five classification](TWO-BOUNDED-OVERLAP.md#1-classification-before-volume-estimates).
  In particular both limiting hidden vectors are positive
  multiples of $(48,-5,-16)$ and the only tied input in each
  row is $X=(1,0,3)$.
* $\theta=\|Q\|\le\theta_0$.

There is no lower bound on $\theta/\eta$, on its reciprocal,
or on the relative size of the two hidden rays. The argument
allows different alignments of the two sign words at every
dyadic length. A row which becomes periodic can be retained
as an extra linear coordinate while the other row keeps pairing.

## 1. Coordinates and individual scales

Discard finite-time zeros of gates and readouts by
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md).
Use the [convergent endpoint expansion](CONVERGENT-PAIR-CURVATURE.md#1-identities-at-a-convergent-endpoint).
The readouts tend to zero and the endpoints are balanced.
The two activation vectors are positive multiples of the
same nonzero vector, so $Q=\theta f f^\top$ with $\|f\|=1$
and $f_1,f_2>0$. Orient the readouts by the negative sign,
writing $A_j=-a_j>0$ and $A=(A_1,A_2)^\top$.
With $e=X/\|X\|$, the two oriented half-gradients are
$w-s_j g e$ where $s_j=\operatorname{sgn}(X\cdot u_j)$,
\[
 w=\frac{\varepsilon}{50}\big((2,16,1)-X/2\big),\qquad
 b=\|w\|,\quad g=\frac{\varepsilon\|X\|}{100},\quad
           e\perp w,\quad 0<g<b .
\]
Use $D_j=-w\cdot(u_j-u_{j,*})/b$, $Z_j=e\cdot(u_j-u_{j,*})$
and $\rho=\eta g$. The equations on a tail are
\[
 \begin{split}
 A'_j&=A_j-\theta f_j f^\top A-\eta b D_j-\rho |Z_j|+E_j,\\
 D'_j&=D_j-\eta(b+o_i(1)) A_j,\qquad
 Z'_j=Z_j-\rho s_j A_j+o_i(\eta A_j).
 \end{split}                                                     \tag{1}
\]
Here $i$ in $o_i$ is time. At a fixed step and endpoint
$E_j=o_i(\theta f_j f^\top A)$, since the integrated readout
Gram tends entrywise to $Q$ and all its entries are positive.
Constants $C,k>0$ in bounds may change, uniformly over the
small steps, small cutoffs and positive ray factors. Tail times
may depend on the step and actual endpoint.

Set
\[
 d=\frac{\theta+\sqrt{\theta^2+4\eta^2 b^2}}2,\qquad
 q=\theta/d,\quad h=\eta b/d,\quad q+h^2=1,\qquad
                 c=q f_1 f_2>0,\quad l=1-d .
\]
We take $d$ sufficiently small, by the two upper bounds on
$\theta,\eta$. We will use, with $j\ne k'$ denoting rows,
\[
 \begin{gathered}
  0<D_j\le C A_j,\qquad c A_{k'}\le C A_j,\qquad
  A'_j/A_j=1+O(d),\\
  A_{j,i+n}\le C e^{-kdn}A_{j,i},\qquad |Z_j|\le 2\rho A_j .
 \end{gathered}                                                   \tag{2}
\]

Indeed summing the last two recurrences toward the endpoint
gives $D_j\asymp\eta\sum_{n\ge i}A_{j,n}>0$ and
$|Z_j|\le C D_j$. Taking $|E_j|\le\theta f_j f^\top A/2$,
each $A_j$ decreases and its drop is at least both
$\eta b D_j$ and $\theta f_j f^\top A/2$. Over the next
$\lceil1/\eta\rceil$ steps $D_j$ can decrease by at most
$C A_j$ in total. If it starts above twice this bound then
summing the drops of $A_j$ also gives $D_j\le C' A_j$.
Thus the sum $A_1+A_2$ decreases by at most a fraction
$C d$ per step by (1). If $A_j<A_{k'}/4$, the other row
stays above half its initial magnitude over the next
$\lfloor k_1/d\rfloor$ steps, for a sufficiently small fixed
$k_1$, by this sum estimate and monotonicity of $A_j$.
Summing the cross term in the drops gives $A_j\ge k c A_{k'}$.
For larger $A_j$ the bound is immediate. Substitution in (1)
proves the ratio estimate and now $E_j=o_i(A_j)$ separately.
The recurring normal, divided by $\rho A_j$, enters $[-2,2]$
at a late crossing and stays there, since each noncrossing
step in this interval decreases its magnitude by at least
$1/2$ at small $d$.

Here is the elementary comparison used below. Suppose two
positive coordinates $t_j$ satisfy
\[
         t'_j=(R t)_j+e_j,\qquad |e_j|\le E t_j ,
\]
where $R$ is a constant two by two matrix with both off-diagonal
entries strictly negative. Suppose both unperturbed component
ratios $h_j=(R t)_j/t_j$ are in $[1/2,2]$, $E<1/8$, and
$z=t_2/t_1$ stays bounded above and away from zero on the given
path. Then eventually
\[
                     |t'_j/t_j-\lambda_{\min}(R)|\le 5E .       \tag{3}
\]
Use $E>0$, or take positive upper tolerances for a limsup.
Indeed $h_2-h_1$ is strictly increasing in $z$. Above $4E$
the ratio $z$ increases by a factor at least $1+k E$, so
that region persists, an impossibility. Below $-4E$ it
decreases by a factor at most $1-k E$, likewise impossible.
Since $h_1,h_2$ move in opposite directions, each is within
$4E$ of their common value at the unique positive crossing,
which is the smaller eigenvalue. This proof allows a
nonsymmetric $R$.

To finish (2), summing future readouts over order $1/d$
steps gives $D_j\ge k(\eta/d)A_j$ by the ratio estimate.
For $h$ bounded below this and the drop $\eta b D_j$ give
the exponential decay. For small $h$, use (3) on $A$ with
$R=I-Q$ and $E=C h d$ by (1) and $D_j\le C A_j$.
The unperturbed ratios are $1+O(d)$ by the cross estimate.
The resulting ratios are $1-\theta+O(h d)$, at most
$1-d/2$ for sufficiently small $h$. These two cases give
uniform decay in (2). All of (2) is retained after late
resets.

## 2. A matrix estimate for staggered blocks

We give the needed version of
[the componentwise mode comparison](UNIFORM-TWO-BOUNDED-ROWS.md#4-a-componentwise-mode-estimate-without-a-gap-between-decay-rates),
allowing nonsymmetric matrices, a neutral variable and the full
range $0<h<1$. In a matrix acting on two row blocks, write
$O_c(s)$ for diagonal blocks of norm at most $C s$ and
off-diagonal blocks of norm at most $C c s$. Use the same
convention for rectangular matrices with row labels.
These bounds multiply with fixed constants, and $O_c(s)$
maps componentwise bounds $O(A_j)$ into $O(s A_j)$ by (2).
One can equivalently use the maximum over output rows of
the sum of the block norms in that row with the off-diagonal
norm divided by $c$. This norm is submultiplicative.

Let $Y$ consist of $(A_j,D_j)$ in each row, possibly with
one additional coordinate in one row of size $O(A_j)$.
Define the symmetric generator in the coordinate order $A,D$
by
\[
       L=\begin{pmatrix}-q f f^\top&-h I\\-h I&0\end{pmatrix}
\]
and extend it by zero on an extra coordinate. Its eigenvalues
before extension are $-1,-h,h,h^2$, by $q+h^2=1$. At block
times spaced by $N$ physical steps let $p=Nd$ be sufficiently
small. Suppose
\[
   Y_+=P Y+e,\qquad P=I+p L+O_c(p^2),\qquad
                   \|e_j\|\le C p\epsilon A_j                   \tag{4}
\]
with constant $P$, $0<\epsilon$ sufficiently small, and the
bounds (2) on the underlying path. The $+$ sign denotes the
next block time. In particular $A_{j,+}/A_j=1+O(p)$ and
$A_{j,k+n}\le C e^{-k_2 pn}A_{j,k}$ in block indices.

**Lemma.** There is a constant $l_P=1-p+O(p^2)$ such that
eventually
\[
                    \|(Y_+-l_P Y)_j\|\le C p\epsilon A_j .      \tag{5}
\]
It can be chosen as the smallest real eigenvalue of $P$.
In particular for $P=I+d L$ take $l_P=l$.

### Small h

Write $Y=(A,V)$, with $V$ the remaining coordinates, and
$P=\left(\begin{smallmatrix}R&H\\ K&J\end{smallmatrix}\right)$.
Here $J=I+O_c(p^2)$ and $H,K=O_c(p(h+p))$.
For $h$ sufficiently small the eigenvalue $-1$ of $L$
has a fixed gap. Thus $P$ has a simple real eigenvalue
$l_P=1-p+O(p^2)$ below the others in real part. Throughout
this proof eigenvalues of $L+E$ lie within $\|E\|$ of the spectrum of
symmetric $L$ by the inverse norm away from that spectrum,
and separated clusters keep their multiplicities by continuity
along $L+tE$, $0\le t\le1$.

Put $T=(l_P I-J)^{-1}K=O_c(h+p)$ by the geometric inverse
series. The reduced matrix $R_*=R+H T$ has eigenvalue $l_P$
and satisfies
\[
            R_*=I-p(q f f^\top+h^2 I)+O_c(p^2).
\]
Its two off-diagonal entries are negative, and $l_P$ is
the smaller eigenvalue by the trace and small $h$. Put
$E_*=\max_j\limsup |A_{j,+}/A_j-l_P|$. The difference
$W=V-T A$ obeys
\[
         W_+=J W+T(l_P A-A_+)+e_V .
\]
Since inverse powers $J^{-n}$ have weighted norm at most
$\exp(Cp^2 n)$, backward summation and (2) give, for
arbitrary $E'>E_*$, on a tail
\[
            \|W_j\|\le C\big((h+p)E'/p+\epsilon\big) A_j .
\]
In the readout equation $A_+=R_* A+H W+e_A$ this costs at
most $C((h+p)^2 E'+p\epsilon) A_j$. Apply (3) with $E'$
sufficiently close to $E_*$ and then decrease $E'$ to $E_*$.
Its hypotheses hold since $E_*=O(p)$,
$c A_{k'}\le C A_j$ and $R_*=I+O_c(p)$.
Absorb the term with $(h+p)^2$ by fixing the small-$h$
threshold and $p$ sufficiently small. Then
$E_*\le C p\epsilon$ and $W_j=O(\epsilon A_j)$ eventually.
The identity $V_+-l_P V=(J-l_P I)W+e_V$ gives (5).

### h bounded below and c small

In each row diagonalize the unperturbed diagonal block of
$L$. Its unique negative eigenvalue $-d_j^0$ is bounded away
from zero. Its unit eigenvector can be taken positive in the
$A_j,D_j$ entries, both bounded away from zero, and zero
in an extra coordinate. Write $t_j$ for projection on this
vector and $u_j$ for the remaining block in this paragraph.
Thus $t_j\asymp A_j$ and $\|u_j\|\le C A_j$.
In this basis write
\[
           (P-I)/p=\begin{pmatrix}S&H\\ K&V\end{pmatrix},
 \qquad S_0=-\operatorname{diag}(d_1^0,d_2^0),\quad V_0\succeq0
\]
where $S_0,V_0$ denote the diagonalized uncoupled blocks.
The differences $S-S_0,V-V_0,H,K$ have ordinary norms
$O(c+p)$ and cross-row entries $O(c)$. More precisely
$S_{12},S_{21}$ are each $-c$ times the product of the two
positive readout components plus $O(cp)$.

There is an invariant graph $u=Tt$ with ordinary norm
$O(c+p)$ and cross-row entries $O(c)$. Solve
\[
    V_0 T-T S_0=-K-(V-V_0)T+T(S-S_0)+THT .
\]
The left operator has bounded inverse by division by positive
diagonal differences. After inversion the right side is a
contraction on a sufficiently large fixed multiple of the
$c+p$ ball for $c,p$ small. Taking the cross-row part of the
equation bounds it by $C c+C(c+p)\|T_{\rm cross}\|$ after
inversion, proving the stronger bound. Consequently the
off-diagonal entries of $S+HT$ are both negative of order
$c$, since $(HT)_{\rm cross}=O(c(c+p))$.

For $W=u-Tt$ we have
\[
      W_+=(I+p(V-TH))W+e_u-T e_t .
\]
The inverse powers of this coefficient have ordinary norm
at most $e^{C p(c+p)n}$ at exponent $n$, since $V_0\succeq0$.
Their cross-row norms are at most $C c p n e^{C p(c+p)n}$
by subtracting the block diagonal inverse powers and
telescoping. The one-step inverse difference is $O(pc)$
by the inverse identity. Choose $c,p$ small relative to the
decay constant in (2). Backward summation then gives
$W_j=O(\epsilon A_j)$, including the extra neutral coordinate.
Now apply (3) to
\[
              t_+=(I+p(S+HT))t+p H W+e_t .
\]
The hypotheses follow from $t_j\asymp A_j$ and the weighted
bounds. This gives (5) for $t$, then for $u$ by $u=Tt+W$
and the displayed $W$ recurrence. The smaller eigenvalue of
$I+p(S+HT)$ is $l_P$ since the remaining generator block
$V-TH$ has real parts at least $-C(c+p)$, while the two
reduced generator eigenvalues are uniformly negative.
Its value is $1-p+O(p^2)$ by perturbing $L$ as above.
Indeed if $1-h$ is larger than twice the perturbation bound
the smallest cluster is simple, and otherwise the two negative
unperturbed eigenvalues are within $O(p)$ of one another.

### h and c bounded below

Here $-1$ is simple with a uniform gap since $q\ge2c$.
Its unit eigenvector $v$ is proportional to $(f,h f,0)$,
with the last entry omitted when absent. Both $f_j$ are
bounded below. The real selected eigenvalue $l_P$ has left
and right eigenvectors $\psi,\varphi$ within $O(p)$ of $v$,
normalized by $\psi^\top\varphi=1$. This follows by projecting
the eigenvector equations onto $v^\perp$ using the fixed gap
of the generator. Then $s=\psi^\top Y\asymp A_j$ for both rows
by (2) and positivity, and $s_+/s=l_P+O(p\epsilon)$.
On $\ker\psi^\top$ the least expansion of $P$ is at least
$l_P+k p$ by the Rayleigh bound for $L$ on vectors within
$O(p)$ of $v^\perp$. Hence the equation for $Y-s\varphi$
solved backwards gives $\|Y-s\varphi\|\le C\epsilon s$.
Indeed its normalized inverse factors are at most
$(l_P+C p\epsilon)/(l_P+k p)<1-k' p$ and the terminal
normalized vector is bounded. Multiplying by $P-l_P I$
and adding the errors proves (5). This completes the lemma.

For later use apply the lemma at one step with $Y=(A,D)$
and $P=I+d L$. By (1)–(2) the errors are $O(d^2 A_j)$,
so on a tail
\[
     A'_j/A_j=l+O(d^2),\qquad
               A_{j,i+N}/A_{j,i}=l^N+O(dp)\quad(p=Nd).           \tag{6}
\]
Here and below $p$ stays below a fixed small duration cutoff.

## 3. A block with two different starting times

For $N=2^j$ let $w^{(N)}=(w_0,\ldots,w_{N-1})$ be the
sign sequence given by $w^{(1)}=(1)$ and
$w^{(2N)}=(w^{(N)},-w^{(N)})$. This sequence uses scalar
entries, unrelated to the hidden vector $w$ in §1.
Always $w_0=1$ and for $N\ge2$,
$w_{2r+1}=-w_{2r}$.

Suppose each row still being paired has its own alignment of
sign blocks $\sigma w^{(N)}$, $\sigma\in\{-1,1\}$, on a tail.
Use a common grid $kN$, advancing its origin to the tail as
needed. For each such row $j$ fix its offset
$0\le h_j<N$ and denote its actual translation and magnitude by
\[
   T_j(k)=\rho\sum_{r=0}^{N-1}w_r A_{j,kN+h_j+r},\qquad
   m_j(k)=|Z_{j,kN+h_j}|.
\]
If $\sigma_j(k)$ is its initial sign, the normal equation is
\[
 Z_{j,(k+1)N+h_j}
      = Z_{j,kN+h_j}-\sigma_j(k)T_j(k)+o_i(A_{j,kN}).           \tag{7}
\]
Each fixed step uses finitely many levels. Errors of this
type are arbitrarily small after a reset at the actual step
and endpoint. At a doubled alignment on this row the translation
is exactly $T_j(k)-T_j(k+1)$ at the chosen starts. Other rows
need not double with the same parity.

If a row already has an eventually periodic word consisting
of repetitions of one signed block at a level $M\mid N$,
$M\ge2$, call it periodic. Its script on the common grid
repeats every $N$ steps and has sum zero, also for a cyclic
shift. Include its signed coordinate $Z_j$ in $Y$ as the
additional variable of §2. We need the following calculation
only when at least one row is still being paired.

### Linear representations at the common grid

For an active pairing row write $m_j=m_j(k)$ and introduce
$n_j=\sigma_j(k-1) Z_{j,kN+h_j}$, so $|n_j|=m_j$. On the
common block suppress $kN$ in the time indices. For $0\le t<N$
the magnitude $|Z_{j,t}|$ is given, up to $o_i(A_{j,0})$, by
\[
 \begin{cases}
 w_{N+t-h_j}\displaystyle\left(n_j+
      \rho\sum_{r=t}^{h_j-1} w_{N+r-h_j} A_{j,r}\right),
                                  &t<h_j,\\[2mm]
 w_{t-h_j}\displaystyle\left(m_j-
      \rho\sum_{r=h_j}^{t-1} w_{r-h_j} A_{j,r}\right),
                                  &t\ge h_j .
 \end{cases}                                                     \tag{8}
\]
The first line sums the signed normal updates backwards from
the next start in this block, using the previous sign script.
The second sums forwards using the new one. Thus all dependence
on the initial signs is confined to the supplied scalars
$m_j,n_j$. For a periodic row use the signed equation in (1)
and replace $|Z_j|$ by its prescribed sign times $Z_j$.

Here are the resulting uniform linear bounds. For a positive
number $H$ suppose that on all later aligned starts
\[
                        m_j(k)\le C_0 H A_{j,kN}                 \tag{9}
\]
for each pairing row, with a fixed $C_0$. Then on the common
grid, writing $Y_k$ for $Y$ at $kN$,
\[
  Y_{k+1}=P_N Y_k+e_k,\qquad P_N=I+p L+O_c(p^2),\qquad
              \|(e_k)_j\|\le C p H A_{j,kN}.                     \tag{10}
\]
At $N\ge2$, each pairing row also has a **constant** linear
functional $B_j$ such that
\[
 \begin{split}
     T_j(k)&=B_jY_k+O(dp H A_{j,kN}),\\
     \|B_j^{(j)}\|&\le C dp,\qquad
                   \|B_j^{(k')}\|\le C c dp\quad(k'\ne j).
 \end{split}                                                       \tag{11}
\]
Constants are independent of the relative shifts. The factor
$d$ in (11) matters at the last levels.

To prove the bounds, first drop the time errors and treat the
scalars $m_j,n_j$ as independent inputs in their respective
rows. The common block equations for the entire path
$Y_t$, $0\le t\le N$, are obtained by summing the increments
in (1) with (8) inserted. The linear increment without the
pairing magnitudes has norm $O_c(d)$ at each step since all
cross-row couplings are $-d c$. For a periodic row it also
includes the two terms with coefficient $-\rho s_j(t)$
coupling its signed normal and readout. In (8) the path
part has operator norm at most $\rho N$ on the maximum norm
over the block. It enters a readout increment with another
factor $\rho$. Thus, writing the summed system as the constant
path $Y_0$ plus a linear operator on paths plus the supplied
input terms, the operator has weighted norm at most
$C(p+p^2)$ and the input coefficient has weighted norm at
most $C p$. The path norm here takes the supremum over time
within each row before applying the block norm of §2.
Take $p$ sufficiently small. The geometric inverse series
gives a unique path linear in $Y_0$ and the supplied inputs,
differing from the constant path by coefficients $O_c(p)$.
In particular the one-step increments along that solution
have coefficients $O_c(d)$ in all these inputs.

At time $N$, the first-order sum in $Y_0$ is $p L$, since
the signed periodic terms have zero sum and the path part
of (8) enters the sum only at order $O_c(p^2)$. Everything
else beyond the constant path in the $Y_0$ coefficient is
$O_c(p^2)$ by the path difference bound. This proves (10)
using (9) and $c A_{k'}\le C A_j$.

For (11) use two successive common blocks to cover the shifted
one. All the individual readout increments have coefficients
$O_c(d)$ in $Y_k$ and in the supplied inputs of **both**
blocks, by composition with the first block output. Now
\[
 T_j(k)=-\rho\sum_{r=0}^{N/2-1}w_{2r}
               (A_{j,kN+h_j+2r+1}-A_{j,kN+h_j+2r}) .
\]
This gives coefficient bounds $O_c(N\rho d)=O_c(dp)$.
The supplied-input terms cost $O(dp H A_{j,kN})$ by (9)
and (2) on both blocks. The time errors discarded above are
$o_i(A_{j,kN})$ through each of the finitely many steps at
the fixed parameters by (1), (2) and the bounded inverse
series. They can be made smaller than the positive tolerances
in (10)–(11), even for very small $H$. This proves the claims.
In particular there was no assumption of simultaneous sign
changes on the two rows.

## 4. The actual translations and opposite pairs

Set
\[
           H_1=\rho,\qquad H_{2N}=(1-l^N)H_N .
\]
All are strictly positive and $H_N\le C d$. We use levels up
to the largest dyadic $N$ with $p=Nd\le p_0$, for a small
fixed $p_0$. The estimates in §§2–3 hold uniformly for
sufficiently small such cutoffs. At each attained level we
claim on a sufficiently late tail of the aligned starts
\[
               \frac12\le
       \frac{T_j(k)}{H_N A_{j,kN+h_j}}\le2                     \tag{12}
\]
for every row still being paired. The ratio is exactly one
at level one by definition, where each sign changes infinitely
often by hypothesis.

If the signs of any row's successive blocks eventually stop
changing, mark the row periodic from this level onwards. This
can first happen at $N\ge2$, so the zero-sum condition in §3
holds. If both are periodic no further pairing is needed.
Otherwise take the remaining rows, each with infinitely many
changes at its own aligned starts. Under (12), (7) gives (9)
with $H=H_N$ and a fixed $C_0$. Indeed a late sign change
makes $m_j(k+1)/(H_N A_{j,(k+1)N+h_j})$ at most three.
On a nonchanging step that same normalized magnitude is at
most the preceding one minus $1/2$ up to a vanishing additive
error, all divided by $1+O(p)$ by (6). Thus the bound by
three persists for small cutoff, and (6) compares the shifted
and common readout scales. These late resets can be made
simultaneously for both rows.

We now prove
\[
                  T_j(k+1)/T_j(k)=l^N+O(dp) .                   \tag{13}
\]
For $N=1$ this is (6). Otherwise apply (5) to (10) with
$\epsilon=H_N$. Thus
\[
     \|(Y_{k+1}-l_P Y_k)_j\|\le C p H_N A_{j,kN},
             \qquad l_P=l^N+O(dp)
\]
where the second estimate follows by the readout ratios in
(6) since $H_N\le C d$. Applying (11) at both starts and
using the weighted bounds gives
\[
           |T_j(k+1)-l_P T_j(k)|\le C dp H_N A_{j,kN}.
\]
This proves (13) by (12). The factor $H_N$ in the error
cancels the small translation scale.

For the actual signed normal put
$x=Z_{j,kN+h_j}/T_j(k)$, $\sigma=\operatorname{sgn}x$ and
$\beta=l^{-N}$. On sufficiently late aligned starts, (7) and
(13) give
\[
 x_+=\frac{x-\sigma+o_i(1)}{\beta^{-1}+O(dp)},\qquad
 x_+=\beta(x-\sigma)+O(dp)+o_i(1)\quad (|x|\le3).              \tag{14}
\]
The first equation has no size restriction. The normal time
error is arbitrarily small at the fixed step because of
(12). Choose $p_0$ so $0<\beta-1\le0.02$ throughout. Since
$\beta-1\asymp p$, take $d$ small and reset to make the errors
on the bounded interval at most $(\beta-1)/100$.

For clarity the [opposite-pair argument](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks)
now applies separately. A late change, by the unrestricted
formula, puts $|x_+|\le1+2(\beta-1)$, a bound which persists.
If signs alternate forever they already pair. Otherwise a
late repeat gives a start with $|x|\le1/4$. The next sign
is opposite and
\[
 x_{++}=\beta^2 x-\sigma\beta(\beta-1)+E,\qquad
             |E|\le(1+\beta)(\beta-1)/100
\]
remains inside $|x|<1/4$ by testing the endpoints on each
side. Thus the row attains a doubled alignment. This may
select either parity independently of the other row.

At every doubled start,
\[
 \frac{T_{j,2N}}{H_{2N} A_j}
 =\frac{T_{j,N}}{H_N A_j}
       \frac{1-T_j(k+1)/T_j(k)}{1-l^N}
 =\frac{T_{j,N}}{H_N A_j}(1+O(d)),                              \tag{15}
\]
where $A_j$ is at that same physical start and subscripts on
$T$ now specify the level. Here $1-l^N\asymp p$.
All constants in the deduction used only the provisional
bounds $[1/2,2]$ and the fixed data. There are at most
$1+\log_2(p_0/d)$ levels, so the products of the upper and
lower factors in (15) stay strictly within $[1/2,2]$ for
sufficiently small $d$, starting from one. This closes the
induction. One can always move the common grid origin later
and rewrite the two offsets modulo the new length.

## 5. Words, hidden volume and quantifiers

If a row becomes periodic, specify its finite prefix, period
and phase for a countable localization of zero word rate.
At the last dyadic level, $p_0/2<Nd\le p_0$, so $\beta=l^{-N}$
ranges in a compact subinterval of $(1,\infty)$ after fixing
$p_0$. Every remaining row has $|x|\le2$ on a tail of its
own aligned starts. The [weak scalar count](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test)
for $x_+=\beta(x-\operatorname{sgn}x)$, including either
choice at every zero, is $O_\beta((m+1)\beta^m)$ on such
starts. Fix $0<\xi<1/4$. At each multiplier choose $m$
with count strictly below $\beta^{(1+\xi/2)m}$. The list
covers nearby multipliers and all sufficiently small errors
by compactness of bounded states and closedness of the weak
sign conditions. Retain the strict slack and take a finite
cover. The errors in (14) are small enough after decreasing
$d$ and taking sufficiently late starts. Each block sign
specifies the entire length-$N$ word. Since
$\log(\beta)/N=d+O(d^2)$, the word rate per physical step
is at most $(1+\xi)d$ on either row. The finite offsets in
synchronizing the two counts affect only initial and final
partial blocks. The joint rate is at most $2(1+\xi)d$ by
multiplication of the lists, without independence.

There are four independent linear constraints on the limiting
hidden coordinates, the two equations given by $w,e$ in each
row. Choose a rational upper ratio $r_*=1-d+O(d^2)$ strictly
above the late ratios in (6). Summing the future increments
gives terminal hidden tube widths $O(r_*^n)$ over $n$ steps.
Use [the step-scaled hidden slice](NEARLY-SINGULAR-PAIR.md#5-the-slice-estimate-with-a-step-scaled-cap),
choosing $\theta_0$ sufficiently small for that estimate.
Its gradient hypothesis holds since $g<b$. The inverse
volume cost on each fixed-initial-readout slice has logarithmic
rate $O(\eta^2)$, uniformly in the ray factors. Thus the
initial volume rate on each localization is at most
\[
         2(1+\xi)d+4\log r_*+O(\eta^2)
                    \le -(2-2\xi)d+O(d^2)<0 .
\]
Here $d\ge b\eta$. Specify rational balls of derivative
control with a single reference form per ball, tail starts,
tube constants, both alignments, lengths and finite word lists
or periodic data, and the rational upper ratio. These countable
choices suffice as in [the hidden volume proof](HIDDEN-SLICE-VOLUME.md).
The strict inequality uses the numerical rate of the full
localized list and the rational ratio, checked against any
trajectory supplying the choices. Borel supersets can be
defined with the ball, tube and word tests. Fubini and
finite-time absolute continuity give nullity.

Choose the comparison constants and a small duration cutoff
first, then the finite word slack and an upper bound on $d$.
Both $\eta$ and $\theta_0$ can be decreased to meet that bound
and the slice condition. This proves the theorem at each
fixed step. It does not address the mixed or double odd
fraction, or large step-scaled curvature.

## Finite replay

Run `python -B verify_o8_two_symmetric.py` with SymPy. The
replay checks the ray and gradient identities and constructs
the two shifted block transfers with rational arithmetic.
It compares the transfers and translations to independent
direct products and checks the weighted bounds in (10)–(11)
on 68 two-row examples and 24 with a periodic companion.
These are checks of linear identities and finite inequalities
on prescribed extensions. The infinite-time estimates and
probability conclusion use the proof above.
