# Real terminal families in history 55

The [complementary fifth-product test](FIFTH-55.md) works along two of these families. This note treats the last factorization before the two degree-28
products have been imposed. All polynomial parts are at infinity.
Let $N$ be an arbitrary real centered monic polynomial of degree 56 and set
$$
 R=[N^{1/8}]_+,\qquad H=[N^{1/4}]_+,\qquad S=[\sqrt N]_+ .
$$
Write $N=R^8+4AR^6+4BR^5+\cdots$ in powers of $R$, with all
coefficient polynomials of degree at most six. Then $H=R^2+A$.
We seek real solutions of
$$
 N=M^2-KQ^2+aH+W,\qquad M=S+\tfrac12 K G,\qquad K>0,\qquad
 d=[X^7]W,\quad W\in\Pi_7,                                      \tag{1}
$$
where $Q,G$ are monic of degrees 21 and 14.

## 1. Four regular branches over any bounded terminal readouts

For **every** $N$ and every bounded set of pairs $(a,d)$, for all
sufficiently large $K$, (1) has at least four distinct real solutions
with invertible derivative in the 42 free coefficients of $G,Q,W-dX^7$.
The threshold can be taken uniform for $N$ in any compact set.

Use $h=K^{-1/2}>0$ and the shapes of [DOUBLE-CROSSING §§2–3](DOUBLE-CROSSING.md),
$$
\begin{split}
 m&=u^4+u^2/2+\ell u+k+\ell^2/2-1/8,\\
 j&=u^3+\ell u^2+ku+\ell(1/2-k),\qquad P_\pm=m\pm j,\\
 P_+P_-&=u^8-\omega u^2-\beta u-\delta,\\
 \beta&=-\ell(8k^2+4k+4\ell^2-1)/4,\qquad
 \omega=k^2-k-2k\ell^2-\ell^2/2+1/8 .
\end{split}
$$
The block $(p,q,w)\mapsto P_-p+P_+q+w$ on degrees $2,2,0$ is
invertible precisely when $(\ell,k)\mapsto(\beta,\omega)$ is regular.
Indeed putting $m'=(p+q)/2,j'=(p-q)/2$, cancellation of degrees
$6,5,4,3$ in $2mm'-2jj'$ forces
$$
 m'_2=0,\quad m'_1=j'_2,\quad m'_0=j'_1+\ell j'_2,\quad
 j'_0=(1/2-k)j'_2-\ell j'_1 .
$$
These are exactly the two shape derivatives, and $w$ cancels the constant.
The determinant for the two shape parameters is
$$
 -(16k^3+48k^2\ell^2+48k\ell^2-6k-24\ell^4-6\ell^2+1)/4 .
$$
At $(\beta,\omega)=(0,0)$ the four shapes
$$
 (\ell,k)=(0,(2\pm\sqrt2)/4),\qquad(\pm1/2,0)
$$
are all regular. Hence one may impose
$\beta=h^7d,\ \omega=h^6a$ near each.

For clarity, the construction works near **any** regular shape,
with $a=\omega h^{-6},d=\beta h^{-7}$ allowed to vary on those scales.
Take $u=hR$. As in DOUBLE-CROSSING (6)–(8), solve
$$
 h^8N=F_+F_-+\delta+\beta u+\omega h^2 H+W_*,
 \qquad F_\pm-P_\pm(u)\in\Pi_{20},\qquad W_*\in\Pi_6.              \tag{2}
$$
In $x=h^{1/7}X$ the derivative at zero splits into seven copies
of the displayed invertible block, by exponents modulo seven.
The analytic implicit function theorem supplies the corrections.
The same argument shows that each correction has an expansion
starting at $h^2$ in the basis $X^i u^j$, $0\le i\le6$.
Take
$$
 M=(F_++F_-)/(2h^4),\quad Q=(F_+-F_-)/(2h^3),\qquad
 W=h^{-8}(\delta+\beta u+W_*).
$$
Then $Q$ is monic of degree 21. Since $(M-S)(M+S)$ has degree
42 and leading coefficient $K$, $G=2(M-S)/K$ has the required form.
The four solutions are distinct because their factors after the
rescaling in $x$ have distinct ordered limits. At fixed $h,a,d$ the
42-variable derivative is injective by restriction of the derivative
in (2), and its range lies in $\Pi_{41}$. This proves invertibility.
In particular (1) has smooth three-dimensional real families over
$(K,a,d)$.

## 2. A positive fifth-gate parameter and three adjustable coefficients

Set $L=[Q/H]_+$. Suppose $A_6\ne0$ and define
$$
 C_0=(W-dL)/(W-dL)_6,\qquad T_0=L-L_6 C_0,\qquad
 \eta=2(T_0)_5-H_{12},\qquad D=[A^2/R]_+,\quad
 \widehat B=B-B_6 A/A_6,\quad r=\widehat B_5/A_6^2 .
$$
Here $D_5=A_6^2$. In this section allow the readouts $a,d$ on the
scales of (2). For **every** such $N$, at each sufficiently large
fixed $K$, one may arrange $\eta>0$ and independently vary the
pair $((C_0)_5,\eta)$ over an open set. These statements persist
at nonzero $\ell$. If also
$$
                 \kappa=(\widehat B-rD)_4\ne0,                         \tag{3}
$$
allowing $K$ to vary gives three independent coefficients
$((C_0)_5,\eta,(T_0)_4)$.

Here are the details, including the normalization of the constant.
Use $c,\gamma,b_i,a_i$ from DOUBLE-CROSSING (9)–(11), with $i=B,D$.
Equivalently, solve the block above with right sides
$4u^6-\omega,\ 4u^5,\ -u p_2q_2$, respectively labelled $2,B,D$.
Write $s_i=[u^2]\,(p_i-q_i)/2$, $c=s_2,\gamma=w_2-\beta c$,
$b_i=(w_i-\beta s_i)/\gamma,\ a_i=s_i-c b_i$.
The last right side accounts for the carry from $A^2$ to $RD$.
When $\gamma\ne0$ the normalized polynomials
$$
 A_h=\frac{h^8(W-dL)-\delta+\beta\ell}{\gamma h^2},\qquad
 R_h=L-\ell/h-hc A_h
$$
satisfy
$$
 A_h=A+h(b_B B+b_D D)+O(h^2),\qquad
 R_h=R+h^2(a_B B+a_D D)+O(h^3).
$$
Thus $C_0=A_h/(A_h)_6+(\delta-\beta\ell)/(\gamma h^2(A_h)_6)$
exactly. Modulo constants,
$T_0=R_h-(R_h)_6 A_h/(A_h)_6$. In particular
$$
\begin{split}
 C_0&\equiv A/A_6+h(b_B\widehat B+b_DD)/A_6+O(h^2),\\
 T_0&\equiv R+h^2(a_B\widehat B+a_DD)+O(h^3)
 \qquad\bmod\ \mathbb R .
\end{split}                                                       \tag{4}
$$
For $\phi=a_Br+a_D,\ \psi=b_Br+b_D$ the three relevant limits are
$$
 \frac{(C_0)_5-A_5/A_6}{h}\to A_6\psi,\qquad
 \frac{\eta}{h^2}\to2A_6^2\phi,\qquad
 \frac{(T_0)_4-R_4}{h^2}\to D_4\phi+\kappa a_B .                       \tag{5}
$$
The expansions are analytic with all parameters. We used
$H_{12}=2R_5$ by centering.

At $\ell=0$ put $v=8k^2+4k-1$. The block gives
$$
 \gamma=-kv/(4(2k-1)),\qquad
 a_B=-2(4k-1)/v,\qquad
 a_D=\frac{32k^3-56k^2+23k-3}{(2k-1)^2v},\qquad b_B=b_D=0 .
$$
The $a_i$ are even in $\ell$ and the $b_i$ odd. In particular
$$
 \phi(-1)=\tfrac{10}3(r-19/15),\qquad
 \phi(-1/4)=\tfrac83(17/12-r).
$$
The two positive regions cover the entire real $r$-axis.
At either shape $\omega>0$ and the block is regular.
For any fixed $r$ one may perturb $k$ within the positive region
to ensure both $\partial_k\phi\ne0$ and $\partial_\ell\psi\ne0$.
Indeed the two values of $\partial_\ell\psi$ at $-1,-1/4$ are
$-136r+1441/12$ and $-56r+68$, with distinct zeros.
The two values of $\partial_k\phi$ are $(288r-377)/27$ and
$8(18r-23)/27$, again with distinct zeros. The script [terminal_55.py](terminal_55.py) verifies these identities
by eliminating four rows before the two-by-two solve.
The [replay](fifth-55-replay.txt) also checks the fifth-product
calculation. The exceptional sets of $k$
are finite. The first two limits in (5) now have independent
derivatives in $(\ell,k)$, proving the fixed-$K$ assertion.

In particular we may fix either sign of a sufficiently small
nonzero $\ell$ after choosing $k$. This gives, simultaneously,
$$
 a_*=\phi>0,\qquad b_*=\psi\ne0,\qquad a_B\kappa\ne0
$$
under (3), since $a_B\ne0$ for the negative shapes in use.
The sign of $b_*$ may be chosen at will. All these conditions
persist on an open set of shapes. For a fixed such shape the same
construction works at both positive and negative $h$ by (2).
Changing the sign of $h$ at fixed $\ell$ exchanges the ordered
factors with those for positive $h$ and opposite $\ell$.
The leading increment of $(C_0)_5$ therefore reverses sign,
while that of $(T_0)_5$ stays positive.

Finally
$$
 a_B\partial_k a_D-a_D\partial_k a_B
   =-\frac{2(128k^3-48k^2+6k-1)}{(2k-1)^3v^2}
$$
is nonzero for every regular negative $k$. Assuming (3), take
$h=\lambda q$ with $\lambda>0$ small. Divide the three differences
in (5) by $\lambda,\lambda^2,\lambda^2$ respectively. Their limit is
$$
       (qA_6\psi,\quad 2q^2 A_6^2\phi,\quad
                                q^2(D_4\phi+\kappa a_B)).
$$
At $\ell=0$, $q=(2A_6^2\phi)^{-1/2}$, its derivative in
$(\ell,k,q)$ is invertible by the Wronskian and $\partial_\ell\psi\ne0$.
Consequently one may prescribe exactly
$$
       (C_0)_5=A_5/A_6+\lambda c',\qquad
       \eta=\lambda^2,\qquad
       (T_0)_4=R_4+\lambda^2 d'
$$
for every sufficiently small $\lambda>0$ and all $(c',d')$ in a
fixed neighborhood of $(0,(D_4+\kappa a_B/\phi)/(2A_6^2))$.
This is an open prescription of terminal data, without imposing the
two intervening product conditions.
