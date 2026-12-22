# A two-interval certificate for the four-product asymmetric circuit

The $(6,10)$ Hermite family, the two algebraic conditions, and the
mirror idea are due to Nima Sahraneshinsamani, [MF-01, Theorem 3.2
and the two-phase bound](https://github.com/snima/mf01-optimal-sign-budget/blob/aab84c537aafc713edabb1b67ca3ab1687d30202/mf01-sign-approximation.pdf).
This note describes the exact certificate in `AsymRoots.lean`,
`AsymCircuit.lean`, and `Asymmetric.lean`. It uses a rescaled
coordinate and two applications of the intermediate value theorem.
It proves existence of the circuit. No four-product optimality result
is required.

## Hermite family

Let $y=(1+x)/2$, and let $G$ be the polynomial determined by
$G(0)=0$ and $G'(y)=15y^5(y-1)^9$. Then $G(1)=-1/2002$. For
$t>0$ define
$$
  H_t(y)=y^6(y-1)^{10}+tG(y),\qquad
  P_t(x)=-1-\frac{4004}{t}H_t((1+x)/2).
$$
The first term in $H_t$ is monic of degree 16, and $G$ is monic
of degree 15. The endpoint divisibilities
$y^6\mid G(y)$ and $(y-1)^{10}\mid G(y)+1/2002$ give the two
contacts. All substitutions and the final scale are free.

## A monic octic and the first equation

Let $S(y)=\sum_{j=0}^8s_jy^j$ with $s_8=1$. Determine its remaining
coefficients in decreasing order by requiring
$[y^i](H_t-S^2)=0$ for $i=15,14,\dots,8$. Explicitly,
$$
   2s_j=[y^{8+j}]H_t-
       \sum_{\substack{a+b=8+j\\0\le a,b\le7}}s_a s_b,
         \qquad j=7,\dots,0 .
$$
In particular $s_7=(t-10)/2=2A$, where $A=(t-10)/4$.
The remaining top coefficient is
$$
 [y^7](H_t-S^2)=\frac{5t}{271623159808}F(t),
$$
where
$$
\begin{aligned}
 F(t)={}&1185367183t^8+3048087042t^7+1659313656t^6\\
 &-1824526704t^5-1939633488t^4+318004128t^3\\
 &+845477376t^2+22364160t-407027712 .
\end{aligned}
$$
The required first equation is $F(t)=0$. The proof of
`SignBudget.Asymmetric.identity` verifies the full polynomial identity
after substituting the explicit $s_j$.

## The second equation

For an additional real parameter $k$, put $M=S+k/2$ and
$e_i=[y^i](H_t-M^2)$. When $F(t)=0$, the coefficients in
degrees eight and seven are $-k$ and $-2Ak$. Write
$$
   u=-e_6-A^2 k,\qquad v=-e_5-Au,\qquad
   B(t,k)=4k\big(A(e_4+Av)-e_3\big)+Au^2-2uv .
$$
The second equation is $B(t,k)=0$ with $k>0$. Its degree in $k$
is at most two. The reason for this equation will be the degree-three
coefficient of the final product.

Here are elementary sign tests for the existence of both roots.
For $I=[3/4,753/1000]$ we have
$$
 F(3/4)=-415054114617/65536<0,\qquad
 F(753/1000)=3095111669080479947244671517663/10^{24}>0 .
$$
For any $t\in I$ expand $B(3/4+z,k)=\sum_{i=0}^{21} b_i(k)z^i$,
where $0\le z\le3/1000$. The following small integer bounds follow
by rational arithmetic from the recursion above. The columns for
$i\ge1$ bound $M_0|b_i(k)|(3/1000)^i$ from above.

| $k$ | $M_0$ | $M_0 b_0(k)$ | $i=1$ | $i=2$ | $i=3$ | each $4\le i\le21$ |
|---|---|---|---|---|---|---|
| 0 | $10^8$ | $>552$ | 140 | 117 | 5 | 1 |
| 1 | $10^5$ | $<-9516$ | 541 | 10 | 1 | 1 |

Thus $B(t,0)>0$ and $B(t,1)<0$ on all of $I$. The Lean proof
checks signs directly by expansion, using one lower and one upper
bound per power of $z$. Choose $t\in I$ with $F(t)=0$ and then
$k\in(0,1)$ with $B(t,k)=0$. This is
`SignBudget.Asymmetric.bounded_roots`.

## The four products

The first two products form $y^2$ and $Z=y^2(y^2+Ay)$. At this point
every linear combination of $Z,y^2,y,1$ is available.

For the third product, write
$$
   M=y^8+2Ay^7+b y^6+c y^5+d y^4+e y^3+f y^2+g y+j .
$$
Compute
$$
 \begin{aligned}
  p&=(b-A^2+1)/2,\quad q=p-1,\quad m=c-A(p+q),\\
  z&=d-Am-pq,\quad r=pm-e+Az,\quad s=m-r.
 \end{aligned}
$$
Then
$$
   M=(Z+p y^2+r y)(Z+q y^2+s y)+zZ+(f-rs)y^2+g y+j .
$$
Indeed $p+q=b-A^2$, $r+s=m$ and $ps+qr=e-Az$.

Finally let $w=\sqrt{k}$, $\alpha=u/(2w)$, $\beta=v/(2w)$ and set
$D=wZ+\alpha y^2+\beta y$. The fourth product yields
$$
\begin{aligned}
 H_t={}&(M-D)(M+D)\\
       &+(e_4+Av+\alpha^2)Z+(e_2+\beta^2)y^2+e_1 y+e_0 .
\end{aligned}
$$
Degrees eight through five agree by construction. The degree-three
identity is precisely
$A(e_4+Av+\alpha^2)-2\alpha\beta=e_3$, obtained by dividing
$B(t,k)=0$ by $4k$. All other terms are the displayed free readout.

The resulting program is the witness used in
[AsymExplicit.md](AsymExplicit.md). Its composition with
$x\mapsto-P_t(-x)$ has contact at least 60 at each endpoint.
