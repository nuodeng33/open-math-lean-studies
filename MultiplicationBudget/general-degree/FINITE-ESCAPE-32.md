# One possible escaping root on a fixed positive section

This is an independent fixed-section check for the six-product
tilted square. It uses the raw coefficient equations of
[square_zero32.py](square_zero32.py) and the angle estimate
of [TILTED-SQUARE-32](TILTED-SQUARE-32.md). No conclusion about
the other normalized label regimes is needed here.

## Statement

Take $D=1$, $A\downarrow0$, $B\ne0$,
$\delta=|B|/A^{3/2}\to0$. Let $b,c,w,x,y,z$ vary with the center.
Assume
$$
 |w|+|x|+|y|\le C_0|B|^5|z| .                                   \tag{1}
$$
This is the necessary estimate in the angular count $+2$ case.
Define
$$
 M=\max(1,|b|,|c|^{1/2},|w|^{1/3},|x|^{1/4},|y|^{1/5},|z|^{1/6}),
 \qquad (\ell_0,\ldots,\ell_6)=(1,b,c,w,x,y,z),\qquad
 \ell'_i=\ell_i/M^i .
$$
Use primes on the individual labels in this sense, and assume
along the subsequence in question
$$
                       |z'|+|y'|\ge c_0>0 .                     \tag{2}
$$
Put $T=t/M$, $\alpha=AT^2,\eta=BT^3$, and fix $p>0$ sufficiently
large, **independently** of $A,B$ and the labels. Use
$$
 j=p+j_c(T),\qquad 4j_c^3+(2\alpha+3)j_c+\eta=0 .
$$
There is just one real $j_c$ because the derivative is positive.
The rows use cubic labels $\ell_i T^i=\ell'_i t^i$.

Write $\Phi$ for the three-row determinant in rows $F,G,R$ and
columns $C=f^3,M_g=fd,1$, defined below. Use the continuation
of the negative branch from
[SQUARE-POSITIVE-32](SQUARE-POSITIVE-32.md). Along any real roots
of $\Phi$ with $|t|\to\infty$,
$$
 T\to0,\qquad z'\to0,\qquad \liminf |y'|>0,\qquad
 \frac{z't}{y'}\longrightarrow b_*/g_*<0 .                       \tag{3}
$$
The starred coefficients are evaluated at $j=p,\alpha=\eta=0$.
In particular if $y'\to y_*\ne0$ the limit of $z't$ is the
unique nonzero number $b_*y_*/g_*$. For sufficiently large
indices at most one root can escape. In fact on a subsequence
with $z'\to0$ under (1) and (2) such a root exists, is simple,
and satisfies $\operatorname{sgn}(t\,\partial_t\Phi\, L)=+1$
with the orientation above and $L$ the remaining second row.
The two-sided statement uses signed real $t$.

## 1. One normalization over the whole section

In the notation of SQUARE-POSITIVE-32, put $v=\nu$ and use
$$
 Hr=4j^3+(2\alpha+3)j+\eta,\qquad
 Hv=6j^2+\alpha+3/2-r^2,\qquad W=rf,\quad V_g=rd+vf^2 .
$$
The second linear coefficient of the program is
$g=H/2+\alpha+j^2+1/2$. After substitution write
$B_*=\beta f,\ A_*=\beta d+\theta f^2$. The shape equation
is $r\theta-v\beta=0$. Write $n,U_*$ as in the raw rows
and use
$$
             R=U_*-(\theta/v)n .
$$
Thus $rR=rU_*-\beta n$ on the branch. This expression avoids
division by $r$ even at its zero. Use raw rows of indices
$4,5,10,11,6$ in zero-based order for $F,G,U_*,n,L$.

Define
$$
 \lambda=(\alpha+2j^2)^{-1/2},\quad P=j\lambda,\quad
 e=\eta\lambda^3,\quad Y=-H\lambda^2,\quad r_0=r\lambda .
$$
We have
$$
 \begin{gathered}
 |j_c|\le\frac{|\eta|}{2\alpha+3}\le\tfrac12\delta\sqrt\alpha,
 \quad |P|\le1/\sqrt2,\quad
 |P-p\lambda|\le\delta/2,\quad
 \lambda\le(1/\sqrt2+\delta/2)/p,\\
                 |e|=\delta(1-2P^2)^{3/2}.                    \tag{4}
 \end{gathered}
$$
For all $P$ in this closed interval use the shape equations in
the following order,
$$
 \lambda^4(r\theta-v\beta)=0,\quad
 Yr_0+2P+3P\lambda^2+e=0,\quad
 Yv+1+4P^2+3\lambda^2/2-r_0^2=0 .
$$
At $e=\lambda=0$ the solution $(Y,r_0,v)=(1,-2P,-1)$ has
Jacobian determinant $-1$ in these variables. This gives a
uniform analytic neighborhood of the entire compact interval.
At $B=0$ the $0\le a\le1$ branch of SQUARE-POSITIVE-32 has
$Y=1+(2a+1)\lambda^2$ and agrees with this neighborhood by
uniqueness for large $p$. The estimates (4) keep its continuation
there for all $T$ and sufficiently small $\delta$. In particular
$H<0,v<0$ and $F_{M_g}=-2Hv\ne0$.

## 2. The determinant and its uniform pivot

For any affine row $Q$ write
$$
 \widetilde Q=Q-\frac{Q_{M_g}}{F_{M_g}}F .
$$
Set $\widetilde G=g_c C+g_0,\ \widetilde R=b_c C+b_0$.
Likewise use $l_c,n_c$ for the $C$ coefficients in
$\widetilde L,\widetilde n$. With the indicated column order
the exact determinant is
$$
            \Phi=2Hv\,g_c\,\Psi,\qquad
            \Psi=b_0-(b_c/g_c)g_0 .                               \tag{5}
$$
The [calculation](finite_escape32.py) differentiates the raw
shape equation twice, including both pivot equations. If
$\bar g_c=\lambda^2g_c,\ \bar b_c=\lambda^3 b_c$, it gives
$$
 \begin{aligned}
 \bar g_c&=-\lambda^2+\xi(P)e^2+O((|e|+\lambda)^3),\\
 \bar b_c&=e+2P\lambda^2+\zeta(P)e^2+O((|e|+\lambda)^3),\\
 \xi(P)&=2(8P^2-3)(1-20P^2+32P^4),\\
 \zeta(P)&=-4P(128P^6-200P^4+84P^2-9).
 \end{aligned}                                                     \tag{6}
$$
The remainders are uniform in $P$ on the interval above.

In particular, for $p$ sufficiently large and fixed, and then
$\delta$ sufficiently small depending on $p$,
$$
         -\bar g_c\asymp\lambda^2+\delta^2,\qquad
         |\bar b_c/\bar g_c|\lesssim(\lambda+\delta)^{-1}.          \tag{7}
$$
Indeed choose a large constant $K$ relative to $\sup|\xi|$.
When $\lambda\ge K\delta$, the leading negative term controls
the remainder and the $e^2$ term by (4). When $\lambda<K\delta$,
(4) gives $P\to0$, $|e|/\delta\to1$ and $\xi(P)\to-6$.
This also proves the proposed large-$\alpha$ expansion
$\bar g_c\sim-\lambda^2-6e^2$, with
$\bar b_c=O(\delta+\lambda^2)$. All these comparisons apply
to the **scaled** coefficients. The unscaled ratio contains a
further factor $1/\lambda$.

## 3. No escape with $T$ separated from zero

Write the normalized constant parts as
$$
 \lambda^5g_0=\sum_{i=0}^5 G_i\,\ell'_i(\lambda t)^i,\qquad
 \lambda^6b_0=\sum_{i=0}^6 R_i\,\ell'_i(\lambda t)^i .
$$
In these expressions $G_5=R_6=1,\ R_5=0$. Every coefficient
is uniformly bounded, and both sets of coefficients for $i=0,1,2$
are $O(\lambda^2)$. These are polynomial weight checks with
denominators involving only $Y,v$ away from zero. The pure
fourth-power term $DT^4$ does not enter $F,G,R$. The normalized
equation is
$$
         \lambda^6\Psi=\lambda^6b_0
                   -(\bar b_c/\bar g_c)\lambda^5g_0=0 .
$$

Let $N=|t|\lambda$. Along $|t|\to\infty$ we have $N\to\infty$,
since
$$
      N^{-2}\le A/M^2+2(p/|t|+\delta\sqrt A/(2M))^2 .
$$
If $|T|\ge c>0$ along a subsequence, then also
$N/M=|T|\lambda\ge c_p>0$ by (4) and the bound on $j_c$.
The term of index six has magnitude $|z'|N^6$ and is nonzero
by (1) and (2). For $i=3,4,5$ compare to this term in the
**original** labels. The sum of the ratios is at most
$$
       O_p\left(\frac{|B|^5}{\delta}
                    \sum_{i=3}^5 (|T|\lambda)^{i-6}\right)=o(1).
$$
In particular $|B|^5/\delta=|B|^4 A^{3/2}$.
For $i=0,1,2$ the extra factor $\lambda^2$ absorbs the pivot
ratio in (7). Their relative sum is
$O(1/(|z'|N^4))$. By (1) and (2),
$$
         c_0\le |z'|+|y'|\le (1+C_0M |B|^5)|z'| .
$$
Thus this last bound tends to zero as well, since $N\to\infty$
and $M=O_p(N)$. This contradiction proves $T\to0$ uniformly
without a separate compact-$\alpha$ argument.

## 4. The unique possible escape

Now $j\to p$, $\alpha,\eta,DT^4\to0$. Denote values of
$g_c,b_c,l_c,n_c$ at this endpoint by $g_*,b_*,l_*,n_*$.
Substituting $P=1/\sqrt2,e=0,\lambda=1/(\sqrt2 p)$ in the
exact jets gives, as $p\to+\infty$,
$$
      g_*\to-1,\qquad b_*/p\to2,\qquad
      l_*/p^2\to9,\qquad n_*\to2 .                              \tag{8}
$$
In particular $b_*,l_*,n_*$ are positive at every sufficiently
large fixed section.

The coefficients are bounded at this fixed endpoint, so dividing
$\Psi$ by $t^5$ gives
$$
                 0=z't-(b_c/g_c)y'+O(1/|t|).
$$
It follows that $z'\to0$ and $|y'|$ stays away from zero.
This proves (3). To prove uniqueness put
$$
             u=z't/y',\qquad \omega=z'/y',\qquad
             \sigma=y'/(Mz') .
$$
We have $\omega\to0$ and $|\sigma|\le C_0 |B|^5$ by (1).
Now $t=u/\omega,\ T=\sigma u$. Near $u=b_*/g_*\ne0$
write the unscaled equation as
$$
 \frac{\Psi}{y't^5}
    =u-b_c/g_c+
       \sum_{i=0}^4 a_i(\alpha,\eta)\frac{\ell'_i}{y'}
                         (\omega/u)^{5-i}.
$$
All coefficients here include the substitution
$j=j_c(T)+p$ and are analytic near $(\alpha,\eta)=(0,0)$.
The right side converges in $C^1$ to $u-b_*/g_*$, since
$\alpha=A\sigma^2u^2,\eta=B\sigma^3u^3$ and all label ratios
shown are bounded. This gives a unique simple real zero in
that neighborhood for each sufficiently large index. Every
escaping sequence enters the same neighborhood. The same
argument gives existence whenever $z'\to0$ under (1) and (2).

Finally at this root,
$$
 \partial_t\Psi=t^5 z'(1+o(1)),\qquad
 \frac{C}{y't^5}\to-1/g_*,\quad
 \frac{L}{y't^5}\to-l_*/g_*,\quad
 \frac{n}{y't^5}\to-n_*/g_* .
$$
The second formula uses $C=-g_0/g_c$ and the last two use
the absence of $y,z$ in the affine rows after eliminating $M_g$.
Hence $\operatorname{sgn}\partial_t\Phi=\operatorname{sgn}y'$
and $\operatorname{sgn}(t\,\partial_t\Phi\,L)=+1$.
This sign uses rows $F,G,R$ and columns $C,M_g,1$ as specified.
A different ordering or an extra row multiplier must be accounted
for separately.

Run `python -B finite_escape32.py` with SymPy, python-flint and
assertions enabled. See the [replay](finite-escape32-replay.txt).
No uniform assertion here allows $p$ to increase with the sequence,
or both $z'$ and $y'$ to go to zero.
