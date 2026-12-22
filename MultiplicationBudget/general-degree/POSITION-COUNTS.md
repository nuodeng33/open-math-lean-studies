# All eight correction counts coexist among genuine degree-44 programs

Use real monic $Y$ of degree 44 with $Y_{43}=0$ and the
[weak factorizations](TWO-WEAK-7.md) $Y=FG+W$. A position is a projective
point of the line through the classes of $F,G$ modulo the four-product
space $V$. It is **correctable** if adding a real multiple of $HX$ gives a
product of two real members of $V$ modulo $V$. It is **exact** if this
is possible with zero correction. Let $k$ and $e$ be the respective
numbers of distinct positions, so $e\le k$. Input swaps do not change
a position.

**Theorem.** In *each* of the two closed coefficient boxes
$$
       \|Y-(X^{44}+X^w)\|_\infty\le 2^{-205},\qquad w=3,\ 21,
$$
every target has regular genuine seven-product programs with all
$$
        k=2,\ldots,9,\qquad e=2,\qquad \operatorname{sgn} h=\pm1 .
$$
The sixteen programs at the same target have pairwise different
three-product spaces. Their respective octic coefficients $H_6$
are separated by more than $2^{-20}$. There is no third exact
position even over the complex numbers. There are $\binom{k}{2}$
unordered correctable pairs per pencil, ranging from one to 36,
with exactly one exact pair. These counts concern one pencil at a
time. Sixteen is a lower bound on the number of distinct programs.

For each of these programs the two corrections are independent
local coordinates on the weak surface over the **fixed** target.
Thus the same $k$, prefix sign and target also occur with $e=1$
and with $e=0$ in arbitrarily small neighborhoods of that program.
See [ONE-SPECTRUM](ONE-SPECTRUM.md) and [WEAK-WALL](WEAK-WALL.md)
for globally available cases with fewer than two exact positions.

## 1. Two products and the other positions

Use [SEVEN-CIRCLE §1](SEVEN-CIRCLE.md) with both corrections zero.
Put $S=X^2,\ Q=X^4,\ L=Q+dS+e_0X,\ T=HL$, take $H$ monic of
degree eight with $H_7=H_0=0$, and set $V=\langle T,H,Q,S,X,1\rangle$.
These four products are real by [SEVEN-FLAG §2](SEVEN-FLAG.md).
Write
$$
\begin{gathered}
 M\in T+\langle H,Q,S,X\rangle,\quad R\in H+\langle Q,S,X\rangle,
 \qquad N,K\in\langle H,Q,S,X\rangle,\quad t=\sqrt\kappa>0,\\
 A=M^2-N^2+\kappa(R^2-K^2),\quad B=MR-NK,\\
 F=A+\beta B+f,\quad G=B+g,\quad Y=FG+W,\qquad f,g,W\in V .
\end{gathered}
$$
The two products after $T$ are
$$
 P_\pm=(M+N\pm t(R+K))(M-N\pm t(R-K))=A\pm2tB .
$$
Their sum and difference supply $A$ and $B$, so one more multiplication
finishes the program.

Index the pencil by $A+\ell B$, shifting the parameter of $F+\lambda G$
by $\ell=\lambda+\beta$. For the square map $q$ in
[ONE-SPECTRUM](ONE-SPECTRUM.md), express each vector on $(H,L,S,X)$.
The change from $(H,Q,S,X)$ sends $(r,s,x,y)$ to $(r,s,x-ds,y-e_0s)$.
The required square of the input difference modulo $V$ has entries
$$
  (p,a,b,c,d_1,e_1)=q(2N+\ell K)+(\ell^2-4\kappa)(q(R)-q(K)).
$$
Indeed this is four times the difference between the square of
$M+\ell R/2$ and $A+\ell B$, in the six lower classes. At
$\ell=\pm2t$ the difference of the two actual inputs is $2N+\ell K$.

Let $\mathcal D,A_r,B_r,\mathcal W$ denote $\mathcal D,A,B,W$
in the position test of ONE-SPECTRUM. The ordinary conditions used
here are that $H_6-2d,H_5-2e_0,h,j$ are nonzero, $p$ is square-free,
$\mathcal D$ has degree nine and simple roots, and $paA_r$ never
vanishes on them. At infinity the class of $B$ would need to be a
product even after deleting the $HX$ coordinate. Its $T$ part fixes
the second factor to be $R$ modulo constants. Writing $\mu$ for
the lower product map with that coordinate deleted, this requires
$\mu(N,K)\in\mu(\langle H,L,S,X\rangle,R)$ since $M-T$ is old.
The five-column determinant excludes it. Under these conditions
the real correctable positions are exactly the real roots of
$\mathcal D$ with $p>0$, and exactness there is $\mathcal W=0$.
These tests also give the complex positions by omitting the real
inequalities.

## 2. Two checks on each program

The [first script](position_counts.py) uses [row 3](positions-3.json)
and [row 21](positions-21.json). Each record consists of $k$, the
sign of $h$, the total real root count, and 44 integer numerators
over $10^{15}$. The indexing of [SEVEN-CIRCLE §2](SEVEN-CIRCLE.md)
is used with $H_6$ inserted at 0, coordinate 14 fixed to zero,
and coordinate 44 omitted. This leaves 43 unknowns and 43 target
rows 0 through 42. At 650 bits, eight Newton iterations propose
a center $z$. With $\Phi$ the output on those rows, $y_*$ the
specified center target, and $\rho=2^{-180}$, a fixed matrix $C$
at each center satisfies throughout its closed box
$$
  \|C\|_\infty<2^{18},\quad
  \|C(\Phi(z)-y_*)\|_\infty<2^{-380},\quad
  \|I-CD\Phi\|_\infty<1/4 .
$$
Since $2^{-380}+2^{18-205}+\rho/4<\rho$, the contraction proof
applies to every target in the stated box. The derivative is invertible.
The script also tests $h$, $\kappa$, separation of $H_6$ and the
ordinary conditions in §1. The monic octic modulo
$\langle1,X,S,Q\rangle$ determines $H_6$, so the three-product
spaces are different.

For every parameter box the script uses nine disjoint disks of radius
$2^{-62}$ with the linear Taylor term strictly dominating the rest on
each boundary, as in ONE-SPECTRUM. A disk centered on the real axis
contains exactly one real root by conjugation. The other disks miss
the real axis. Signs of $p$ on the real disks give $k$.
Only two disks allow $\mathcal W=0$. The two exact positions
$\pm2t$ are known by identity, so this proves there are precisely two.

The [independent script](position_counts_check.py) uses 830 bits
and forms $P_\pm$ directly. Six steps propose new centers with
radius $2^{-280}$, residual after preconditioning below $2^{-350}$,
and the same derivative and matrix norm bounds. This alone checks
the centers and boxes of target radius $2^{-305}$. The direct formulas
after cancellation are polynomials of degree at most four separately
in each input, so the five-step forward difference derivative is exact
before interval enclosure. Projection in the seventeen-column basis
at $\ell=-1,0,1$ recovers the square entries by interpolation. The
script forms
$$
 \mathcal D=(upB_r^2+aA_r B_r+cA_r^2)/u^2,\qquad u=H_6-2d .
$$
It uses Sylvester determinants against $a,A_r$ and
$\mathcal W/(\ell^2-4\kappa)$. The division is exact by the two
product identities. The signed remainder sequences for weights
$1,p$ have all degrees from nine through zero. This proves simplicity
and coprimality with $p$. The two Sturm–Tarski sums are the total
real count and the number of positive minus negative values of $p$
on these roots. Their half-sum checks $k$ without complex disks.

Use Python with python-flint and assertions enabled. The
[replay](position-counts-replay.txt) gives both runs.

## 3. What survives at a single target

Add $a_0HX,b_0HX$ to $A,B$ respectively before forming $F,G$.
The derivative in the 43 old coordinates remains invertible at the
certified points. Thus $(Y,a_0,b_0)$ are local coordinates. Forgetting
the two chosen positions gives a local analytic change to the weak
coordinates of [RAY-ESCAPE-7 §1](RAY-ESCAPE-7.md). Indeed the two
specified simple roots continue uniquely in disjoint intervals, and
the formulas in ONE-SPECTRUM reconstruct their inputs and corrections
analytically with the original choices of signs. In $F+\lambda G$
the average and spacing of the positions recover $\beta,\kappa$.
The averages of the inputs at the two marks recover $M,R$, their
differences recover $N,K$, and subtraction recovers the old shifts.

On the fixed-$Y$ surface the two actual corrections are
$\mu_\pm=a_0\pm2\sqrt\kappa\, b_0$. At $a_0=b_0=0$ their derivative
in those two coordinates has determinant $-4\sqrt\kappa\ne0$.
All the other corrections stay nonzero locally, and the number of
correctable positions is locally constant. This proves the assertion
about $e=0,1,2$ on the same local surface.

On a general target any genuine program has the history of SEVEN-FLAG.
All the ordinary algebraic tests and exclusion of a third exact position
then hold at **every** genuine inverse. In fact the genuine polar parameter
space is open in an irreducible affine space of dimension 43, and the
failure of any of these open tests lies in a proper algebraic subset
by §2. Its image has dimension at most 42. In particular the question
for a general target is exactly the existence of a weak point with
two exact real positions. Nothing in these counts forces that point
over an arbitrary target.

Finally, with all other rows fixed, either $|Y_3|$ or $|Y_{21}|$
taken sufficiently large gives all sixteen programs. For $w=3$ or $21$
apply $s^{44}Y(X/s)$ with $s=|Y_w|^{-1/(44-w)}$, reflecting $X$ if
needed to put the selected row at $+1$. All other lower rows tend to
zero. Undo dilation and reflection as in ONE-SPECTRUM. The counts,
regularity and distinctness survive these operations.
