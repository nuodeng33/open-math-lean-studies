# One amplifier for every gap at a fixed budget

This note gives the additional argument in `LagUniform.lean`.
Use the registers $D_j,R_j$, the coarse reading $A$, and the readings
$B_s$ of [LaggedGap.md](LaggedGap.md), with the same indices
$b,r,p,S$. In particular $\lambda_s=2^{1/s}$ for $s=1,2,4,\dots,S$.

**Claim.** Put $K=4p^2+57p+54$, where $L+1\le 2^b$ and
$16(4b+18)^2\le 2^p$. A single odd polynomial $P$ with at most $L+K$
products satisfies, simultaneously for all $0\le x\le1$,
$$
  \frac{\min(1,2^Lx)}{1024}\le P(x)\le1.
$$
In particular $P$ can be fixed before the input gap is specified.

## A terminal term in the decaying readings

The program uses
$$
  \widehat B_s=\frac12 B_s+\frac1{16}\lambda_s^{-L}.
$$
This change is free. For each $|x|\le1$ we establish an auxiliary
index $t\in[0,L]$ such that, writing $d_s=\lambda_s^t$,
$$
  \frac{d_S}4\le A\le16S d_S,\qquad
  \frac1{32}\le d_s\widehat B_s\le4s,\qquad
  \frac{\min(1,2^L|x|)}4\le2^t|x|\le1.                    \tag{1}
$$
The index $t$ occurs only in the proof.

If $2^L|x|\ge1$, take the trigger from the lagged construction.
The bounds for $A$ and $2^t|x|$ hold there. The previous lower
bound on $d_s B_s$ is $1/16$, and the extra term contributes at
most $1/16$ since $t\le L$. This proves (1).

If $2^L|x|\le1$, take $t=L$. The growth bound $D_j\le4^j x^2$
gives $D_j\le4^{j-L}$ for $0\le j\le L$. Hence
$$
 0\le d_s B_s\le \sum_{j=0}^L(\lambda_s/4)^{L-j}\le2 .
$$
The terminal term now contributes exactly $1/16$ to
$d_s\widehat B_s$. For $A$, reversing the sum and using
$0\le R_j\le1$ gives $A\le1+2S d_S$. If $L>0$ the term
$\lambda_S^{L-1}R_{L-1}$ alone is at least $d_S/4$, since
$R_{L-1}\ge3/4$ and $\lambda_S\le2$. For $L=0$ use the constant
term of $A$. The final pair of inequalities in (1) follows directly.

## Why the same reciprocal budget suffices

A normalized reciprocal $U_s$ with
$1/2\le \widehat B_s U_s\le1$ satisfies
$$
        \frac{d_s}{8s}\le U_s\le32d_s .
$$
At the first scale, $1/128\le A\widehat B_S\le64S^2$. At a later
scale $s=2^k$ use $Z=U_{2s}^2$. The identity $d_{2s}^2=d_s$ gives
$$
       \frac1{8192s^2}\le Z\widehat B_s\le4096s .
$$
Both cases fit the existing reciprocal iteration with $h=2k+13$.
The product count is unchanged. At $s=1$ take $P=xU_1/32$.
Equation (1) gives the stated bound, and every intermediate reading
is even in $x$.

## Consequence when the budget comes first

Choose $b=\lceil\log_2(m+1)\rceil$ and
$p=\lceil\log_2(16(4b+18)^2)\rceil$, and put $K=4p^2+57p+54$.
Then
$$
       1-E_m(\delta)\ \ge\
       \frac1{1024}\min(1,2^{m-K}\delta),\qquad 0\le\delta\le1.
$$
If $K\le m$, use $L=m-K$ and the preceding claim. If $K>m$,
the input polynomial $x$ already gives $1-E_m(\delta)\ge\delta$.

The corresponding Lean theorems are `SignBudget.lag_uniform` and
`SignBudget.lag_score_clog`.
