# An unbounded two-dimensional family crossing the determinant at 56

Use [ONE-MINOR-56](ONE-MINOR-56.md) with the same notation.
The scalar $H=a d-b c$ uses the active entries
$A_6,A_5,C_{13},C_{12}$. Throughout the note targets are real,
monic and centered. The canonical polynomials $T=[N^{1/4}]_+$
and $S=[\sqrt T]_+$ belong to the target under discussion.

**Theorem.** Fix a general point of $H=0$ and a constant $K_0>0$.
There are a full neighborhood $\mathcal U$ of this point and
a finite $R_0$ with the following property. For any $N\in\mathcal U$
take real $V\in\Pi_4$ and $B_*\in\Pi_{18}$ and put
$$
      R=\max(|V_4|,\sqrt{|V_3|}),\qquad R\ge R_0 .
$$
If
$$
  |(B_*)_{18}|\le K_0 R,\qquad
  \max\left(\max_{0\le j\le2}|V_j|,
            \max_{0\le j\le17}|(B_*)_j|\right)\le K_0 R^2 ,
                                                                    \tag{1}
$$
then the whole target
$$
                         N+2TS V+B_*                               \tag{2}
$$
belongs to the real same-degree closure of history 48.
When $H(N)\ne0$ it has an **exact** real evaluation there.
The hypothesis $H(N)=0$ is not imposed on $\mathcal U$.
The size of the allowed normal displacement from the hypersurface
does not shrink with $R$.

In particular this gives the exterior of an entire affine plane in
the two directions $2TSX^4,2TSX^3$ through each nearby base target.
It also permits independent changes in 22 further coefficients
with the bounds (1). In the quotient coordinates of ONE-MINOR-56
these plane directions change the degree-four and degree-three
coefficients of $[C/S]_+$. They do not vary $C\bmod S$. No
assertion about arbitrary $H$ far from the indicated neighborhood
is made.

## 1. Two orientation tests

Let $z_0$ be ordinary data of $H=0$ in ONE-MINOR-56 §§3–5,
excluding the endpoint and critical values also for the
additional shapes below. This is still a dense relatively open
set. Use $z$ for the 54 data on the hypersurface near $z_0$.
Each chosen solution provides analytic choices there, including
$M,Z,m,r,k,\theta,\xi,s,a_i,U_0,D_4$ as in that note. At a given
shape the fixed prefix relation $L^2 e^5=s$ prescribes the
sign $\sigma=\operatorname{sgn}s$ of the physical variable $e$.

We use a finite selection for which **each** of the following
quantities takes both signs across the selection:
$$
                              \sigma/\rho,\qquad 1/\rho.            \tag{3}
$$
The first statement is exactly §5 there. For the second, one
may choose either sign of $\rho$ in the first row of that note's
first table, retaining $\chi=+1$ and $|\mu|>1$. This treats
$k_*>0$ by the solution on $0<x<1$. For $k_*<0$ and each
prescribed sign of $\rho$, take two rows with
$\operatorname{sgn}(\lambda_1\lambda_2)=+1$ and opposite signs
of $\mu\chi-1$. The interval starting at zero in that proof
gives all ordinary scalar matches. The two tests in (3) need
not use the same pair of solutions.

[one_angular_56.py](one_angular_56.py) uses the same equations,
pivot checks and contraction as ONE-MINOR-56, adding
[three proposals](one-angular-seeds.txt) with $\rho<0$ and
checking the required entries of (3) with real ball arithmetic.
The 23-equation [unreduced checker](one_minor_direct.py)
also verifies all nine signature choices.
See [the execution record](one-angular-56-replay.txt). The
proof of the theorem uses no further path computations.

## 2. Which shifts must be removed before taking the limit

Use
$$
          D=-V/\theta,\qquad
          Q_e=X^3+eX^4,\quad
          L_{4,e}=X^4-(e/\rho)(X^5+p_0eX^6+2oe^2X^7+oe^3X^8).
$$
Here $Q_e,L_{4,e}$ are old readouts of the common prefix of
TWIN-X. For $D\in\Pi_4$ take the old readout
$$
          D^\natural=[D]_{\le2}+D_3 Q_e+(D_4-eD_3)L_{4,e}.          \tag{4}
$$
In (4) and below $D_4$ with a **scalar coefficient** meaning
denotes $[X^4]D$. To distinguish it from the auxiliary degree-four
polynomial in ONE-MINOR-56 §3, denote that polynomial by
$D_{\rm old}=U_0/r+1/(4r^2)$ and its readout there by $D_{{\rm old},e}$.
The useful exact identity is
$$
                  D-D^\natural=(D_4-eD_3)(X^4-L_{4,e}).
$$

Use the small variables
$$
 e,\quad \eta_4=eV_4,\quad
 \eta_j=e^2 V_j\ (0\le j\le3),\quad
 \nu_{18}=e(B_*)_{18},\quad
 \nu_j=e^2(B_*)_j\ (0\le j\le17).                                  \tag{5}
$$
In the analytic verification these are independent. A bound
$O(e^k)$ in §§2–3 means $e^k$ times an analytic function of
all these variables and of the controls near their base values,
allowing negative $k$ for intermediate expressions.

Replace the input seven of the common construction by $M+D$.
Write
$$
 \begin{aligned}
 K_e &=\alpha_0 e X^8+\beta_0 e^2 X^9-\beta_0e^3X^{10},\\
 R^\flat &=Z^2+(M+K_e)/r-D_{{\rm old},e}+(D-D^\natural)/r,\\
 T^\star &=R^\flat+e k\alpha_0(X+m),\qquad
 S^\star=S+e\alpha_0 X/(2r).
 \end{aligned}                                                      \tag{6}
$$
The effective fourth column is $M+D+K_e$. The polynomials in
(6) are analytic, and
$$
 R^\flat\big|_{e=0}=T-\frac{\eta_4-\eta_3}{\rho r\theta}X^5 .
                                                                    \tag{7}
$$
Here $e=0$ in (7) retains the independent variables $\eta,\nu$.
In particular the limiting square root of $R^\flat$ still has
polynomial part $S$.

Prepare the following polynomial division:
$$
 \begin{aligned}
  F_* &=\theta(T^\star S^\star-ZR^\flat)D-B_*/2,\\
  G_* &=\big[[F_*/Z]_+\big]_{\le11},\qquad h_*=-2(F_*\bmod Z),\\
  R_e &=R^\flat+e^5(h_0+h_*)/s .
 \end{aligned}                                                      \tag{8}
$$
Here $h_0$ is the ordinary residual from ONE-MINOR-56 §3.
The entries of $F_*$ are $O(e^{-2})$. The degree is at most
19, with the nineteenth entry $O(1)$ and the eighteenth
$O(e^{-1})$. Indeed $S-Z=1/(2r)$ and the only possible term
of degree 15 in $T^\star S^\star-ZR^\flat$ has the factor $e$.
Consequently $G_*$ has the same order $O(e^{-2})$ with its
eleventh entry $O(e^{-1})$, and $R_e-R^\flat=O(e^3)$.
The choice of $R_e$ is centered monic throughout.

Use the prefix and the two squares of ONE-MINOR-56 (1) with
the following prescribed corrections:
$$
 \mu_i=L^2 m_i Z-f-\theta +m_i(g+G_*)
                +a_i^2(2MD+D^2+2[DK_e]_{\le11}).                    \tag{9}
$$
As before $m_i=-2a_i/\theta$. All polynomials here have degree
at most eleven. The equations for the scaled inputs are analytic
at (5) equal to zero. In detail, $e^{12}\mu_i(y/e)$ is analytic
because $D_4=O(e^{-1})$, $D_{\le3}=O(e^{-2})$ and $G_*$ has
the bounds just proved. The term $MD$ has at worst an
$O(e^{-1})$ coefficient at eleven, and the terms in $DK_e$
at eleven have that same bound. Also $e^7(M+D)(y/e)$ and
$e^{14}R_e(y/e)$ specialize to $y^7$ and $y^{14}$ at zero.
With all the small variables zero, the limiting equations and
their control derivatives are the very same as in ONE-MINOR-56.
This includes all appearances of the shape coefficients in (6)–(9).
Thus the common prefix and the two simultaneous real squares
are obtained by the analytic implicit function theorem. Their
signs and pivots persist on a common small neighborhood. For
physical nonzero $e$ of the selected sign, take $L^2=s/e^5$.

## 3. Analytic output after subtracting the shifts

Write $\Delta_{i,e}$ for the tail of the square in
ONE-MINOR-56 (3). It starts at twelve and the entry at $j$ is
$O(e^{j-12})$. Let $V_e=[DK_e]_{\ge12}$, an analytic polynomial
of degree at most fourteen. Its fourteenth entry is $O(e^2)$.
By the same two combinations of the actual 28s as in that note
the mean and half-difference of the final factors are
$$
 \begin{aligned}
 P_e={}&R_e^2+k((M+K_e)^2-R_e)+f+\theta-\overline{\Delta_{i,e}}
                                                  +2k V_e,\\
 J_e={}&LZ+L^{-1}I_e,\qquad
 I_e=I_e^0+\theta R_e D+G_*,\\
 I_e^0={}&\theta R_e(M+K_e)+\xi(M+K_e)^2+z_{\rm old}R_e+g
       -\frac{\theta}{2(a_2-a_1)}(\Delta_{2,e}-\Delta_{1,e})+2\xi V_e .
 \end{aligned}                                                      \tag{10}
$$
The scalar $z_{\rm old}$ is the scalar $z$ of ONE-MINOR-56 (5).
These identities follow by subtracting (9) from the squares
$(R_e+a_i(M+D+K_e))^2$. In particular all the polar terms from
$D^2$ cancel, even though $D$ itself can be of order $e^{-2}$.

The old readout after the final product is
$L^2(R_e-(M+D+K_e)/r+D_{{\rm old},e}+D^\natural/r)$,
exactly $L^2 Z^2+h_0+h_*$. Hence the actual output is
$$
      Y=P_e^2-2Z I_e+h_0+h_*-(e^5/s)I_e^2 .
$$
Put $\mathcal T=[Y^{1/4}]_+$ and $\mathcal S=[\sqrt{\mathcal T}]_+$.
The map we invert is
$$
                   \overline Y=Y+2\theta\mathcal T\mathcal S D-B_* . \tag{11}
$$
The shifts do not change either canonical root because their
degrees are at most 25. Thus solving $\overline Y=N$ gives
exactly (2), including all lower rows.

We detail two orders of the roots to check analyticity of (11).
First $I_e=O(e^{-2})$. At degrees 42 and above the only correction
to $P_e^2$ is from $e^5 I_e^2$, and it is $O(e^5)$ there.
Indeed the only possibly polar entries of $I_e$ have degrees
at most 18, the one at 18 is $O(e^{-1})$ and the degree-24
entry is $O(e^3)$. In particular the roots in (11) are analytic.
By (10) the coefficients of $P_e-R_e^2$ at degrees 14 and 15 are
$2e k\alpha_0 m+O(e^2)$ and $2e k\alpha_0+O(e^2)$ respectively.
At degrees $16,\ldots,20$ the orders are at least $j-14$.
The square-root expansion at infinity therefore gives
$$
                   \mathcal T=T^\star+O(e^2),\qquad
                   \mathcal S=S^\star+O(e^2).                      \tag{12}
$$
In the second equality the eighth entry of $R^\flat-T$ is
$e\alpha_0/r+O(e^2)$ and its seventh is $O(e^2)$ by (4).
The second-order coefficients of the two errors in (12) have
degree at most two. For the first root this follows from the
orders starting at row 16, and for the second from the fact that
in $R^\flat-T$ the ninth entry is $O(e^2)$ and every higher one
is $O(e^3)$.

After substituting (8) in (11) we obtain
$$
 \begin{aligned}
 \overline Y={}&P_e^2-2Z I_e^0+h_0-(e^5/s)I_e^2\\
    &+2\{F_*-ZG_*-(F_*\bmod Z)\}\\
    &+2\theta\{(\mathcal T\mathcal S-T^\star S^\star)
                                      -Z(R_e-R^\flat)\}D .
 \end{aligned}                                                      \tag{13}
$$
Every term is analytic in (5). The second line is the multiple
of $Z X^{12}$ from the retained nineteenth entry. The last
line is analytic by (12). Both lines have degree at most 19 at
$e=0$, since the part of $D$ of order $e^{-2}$ is in $\Pi_3$.

At $e=0$ set $R^\#=R^\flat|_{e=0}$ as in (7).
Then $P_e-(R^\#)^2$ has degree at most 13 at zero, and
$I_e^0-\theta R^\# M$ has degree at most 14 there. Thus the
canonical square root of (13) at zero has polynomial part
$P_e|_{e=0}-\theta$. Its two entries $\mathcal C_{13},\mathcal C_{12}$
in the $C$ coordinate are the corresponding entries of
$\theta(R^\#-ZM)$, namely $c,d$. In particular the **exact**
normal value at $e=0$ in the independent variables is
$$
                     H(\overline Y)=-a(\eta_4-\eta_3)/\rho .         \tag{14}
$$
The shape coefficient $\rho$ is evaluated at the actual implicit
solution. At all small variables zero, (13) is the original
base point $z$ on $H=0$. Formula (14) is what lets the two-scale
displacement retain its full size for unbounded shifts.

## 4. Uniform return to physical parameters

Choose local coordinates $(\pi,H)$ in the target near the base
point. The derivative in $z$ of $\pi\overline Y$ at zero in (5)
is invertible. For each of the finitely many chosen shapes first
solve $\pi\overline Y=\pi N$ on a common neighborhood. All the
preceding statements about $H(\overline Y)$ remain valid, with
the coefficients evaluated at this solution. In particular $a$
keeps its sign and is bounded away from zero, as is each $\rho$.

Divide $V_4$ by $R$, $V_3,V_2,V_1,V_0$ by $R^2$, $(B_*)_{18}$
by $R$, and the other entries of $B_*$ by $R^2$. These arrays
belong to a fixed compact set by (1). Denote the first two
entries of the normalized $V$ by $\xi_4,\xi_3$, so
$\max(|\xi_4|,|\xi_3|)=1$. For $\delta\ge0$ return to physical
variables by setting
$$
         e=\sigma\delta/R,\qquad
         \eta_4=\sigma\delta\,\xi_4,\qquad
         \eta_3=\delta^2\xi_3
$$
and analogously in (5) for all the other coordinates.
For sufficiently small $\delta$ the whole path stays in the
common analytic neighborhood, uniformly for $R\ge1$.

At $1/R=0$ the result of the tangential solve has normal
value
$$
                        -a(\sigma\delta\xi_4-\delta^2\xi_3)/\rho .
$$
If $\xi_4\ne0$, for sufficiently small fixed $\delta>0$ we
obtain strict opposite signs by the first test in (3).
If $\xi_4=0$, the second test gives the same conclusion.
Each pair of strict signs holds with a positive margin on a
neighborhood of the corresponding normalized array, also for
all sufficiently small $1/R$ and a neighborhood of the chosen
tangential data. A finite subcover gives common choices of
$R_0$, a tangential neighborhood and a positive normal margin.
The endpoint values may use different small $\delta$ on different
members of this finite cover. At $\delta=0$ the normal value
is zero. The intermediate value theorem therefore gives every
sufficiently small nonzero prescribed $H(N)$ on the appropriate
physical side, at $\delta>0$. This proves exact evaluation in
the theorem. When $H(N)=0$ the shifts preserve the determinant
and ONE-MINOR-56 applies directly.

This proves a uniform neighborhood in the base, including at
every fixed large angular ratio in (1). It does not extend
the tangential inverse to a prescribed bounded rectangle of
small $R$, or replace the small-normal hypothesis by one on
an arbitrary distance from $H=0$.

## 5. Additional arithmetic check

[angular_laurent.py](angular_laurent.py) forms both columns in
the ring of Laurent polynomials in $e$ with rational polynomial
coefficients in $X$. It tests (6)–(14) on three choices of
algebraic data. In particular it reconstructs the numerator
of each product before cancellation, computes the actual
square-root and fourth-root expansions and checks the constant
term of the normal. The test uses arbitrary tails with the
proved order bounds to check the algebra separately from the
existence of real shapes. It makes no sampling claim about
real coverage. See [the replay](one-angular-56-replay.txt).
