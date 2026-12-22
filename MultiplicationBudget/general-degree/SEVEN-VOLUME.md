# Volume bounds for exact real evaluation at degree 44

The [larger real region](ADJOINT-CONE-44.md) gives **more than
98.2722 percent** of the centered monic unit coefficient cube by
the integration below. The earlier [six boxes](SEVEN-CONE-44.md)
alone give more than 96.511 percent. Both calculations use the
radius excluding rows 39 and 41. The additional sufficient
conditions with [three special rows](SEVEN-THREE.md) can be used
independently.

## Normalized directions

There are 37 coefficients defining $R$. Denote their weights by
$w_i=44-i$ and use $y_i=Y_i/R^{w_i}$. Away from a null set let $i_0$
be the unique maximizing index. Its normalized coefficient is a fair
sign. The change of variables to $R$, that sign, and the other normalized
coefficients has absolute Jacobian $w_{i_0}R^{811}$, since the sum of
the 37 weights is 812. Thus

* $\Pr(i_0=i)=w_i/812$.
* Given $i_0$, the other normalized coefficients are independent uniform
  on $[-1,1]$ and independent of the sign.
* The radius is independent of these data and $\mathbb E R^8=812/820$.

Use $q=|y_{42}|$, which is uniform on $[0,1]$ except when $i_0=42$,
in which case it is one. Put
$$
 t=\sqrt{|\gamma|/R^3},\qquad k=|\Delta|/(R^5t).
$$
Only $0<t<\sqrt{3/4}$ and $0\le k<1/9$ require consideration. For each
of the four choices of signs of $\gamma,\Delta$ we have
$\gamma=\pm R^3t^2$ and $Y_{39}=10Y_{42}\gamma/11\pm R^5tk$.
The absolute Jacobian in $(t,k)$ is $2R^8t^2$. Summing the four
signs cancels the area normalization $1/4$. Extending an integral over
a cell past the original square in $(\gamma,Y_{39})$ only enlarges a
nonnegative upper bound for the uncovered fraction.

## Conditional tests

Dilate to $R=1$. Now $|\gamma|=t^2$ and $|\Omega|=k/t$.
Write $C=109/10$ and $b=q/22$. For each of the 36 remaining slots
$j$ in decreasing order let $i=\lfloor j/2\rfloor$,
$D_j=20$ for even $j$ and $D_j=18$ for odd $j$, and
$m=D_j+2-i$. The coefficient test for the first cone takes the form
$$
 |y_j+\delta_j|\le r_j,\qquad
 r_j=(Ck)^m/t^{m-2(j\bmod 2)}.
$$
The shift depends only on previously exposed coefficients, the two
signs and $t,k$. Indeed the coefficient of $y_j$ in the even row
is one, and in the odd row becomes one after multiplying by $\gamma$.
Expanding $(X^2+c)-c$ and eliminating the two high entries gives
$$
 |\delta_j|\le s_j=
 \sum_{n=i+1}^{D_j}\binom ni b^{n-i}+
 \begin{cases}
 (m-1)\binom{22}i b^m,&j\ \text{even},\\
 (m-1)\binom{20}i b^m t^2+\binom{19}i b^{m-1}tk,&j\ \text{odd}.
 \end{cases}
$$
The remaining two comparisons are
$(Ck)^3\ge t^7$ and $(Ck)^4\ge q t^8/22$.

For any lower bound $r$ for $r_j$ and upper bound $s$ for $s_j$, define
$$
 p_j=\max\!\left(0,\min(1,r,(1+r-s)/2)\right).
$$
This is the minimum fraction of $[-1,1]$ covered by an interval of
radius $r$ whose center has modulus at most $s$. It is a conditional
lower bound even after conditioning on successes at all preceding slots.
When $i_0=j$, replace this bound by $a_j=1$ for $r\ge1+s$,
$a_j=1/2$ for $r\ge1$ and $s\le1+r$ in the other case, and zero
otherwise. In the middle case the sign opposite to the shift works
because $||\delta_j|-1|\le r$. For safety the program may also use zero
when the continuous bound rounds to zero. Conditioning in descending
order and multiplying these lower bounds is legitimate without any
independence assumption on the success events.

## Integer integration

Take $N=M=24$, $L=288$, $T=433013/500000>\sqrt{3/4}$ and
$\Delta k=1/(9L)$. Partition $[0,T]$, $[0,1]$, $[0,1/9]$ into
$N,M,L$ equal intervals for $t,q,k$. Use the upper endpoints of
$t,q,k$ to bound every shift, the lower endpoint of $k$ and upper
endpoint of $t$ to bound every radius, and check the two extra
comparisons at $q=1$. A failing extra comparison sets the certified
success to zero on that cell.

Accumulate a lower bound $P$ for $\prod_jp_j$ and a lower bound $G$
for $\sum_j w_j a_j\prod_{\ell\ne j}p_\ell$ over processed slots.
Starting at $(1,0)$, the update is
$$
     (P,G)\longmapsto(Pp_j,Gp_j+w_j a_j P).
$$
The implementation uses the common denominator $2^{36}$ with shifts
rounded up, radii and success probabilities rounded down, and both
updates rounded down. The upper shift is rounded up separately for its
intercept and the coefficient of the integer $k$-endpoint index. This
can only weaken the certified bounds.

At fixed $t$-bin $n$ and $k$-bin $l$, the weighted success lower bound
after averaging over $i_0,q$ is
$$
    \frac{\sum_{m=1}^M G_{nml}+2M P_{nMl}}{812M}.
$$
The second term is exactly the mass of the $i_0=42$ case, since
$w_{42}=2$ and then $q=1$. All other possible anchors occur in $G$.
The Jacobian, the radial moment and the integral of $t^2$ now give
the upper bound
$$
 \frac{2T^3\Delta k}{3N^3\cdot820M}
 \sum_{n=1}^N\big(n^3-(n-1)^3\big)
 \sum_{l=1}^L
 \left(812M-\sum_{m=1}^M G_{nml}-2M P_{nMl}\right).
$$
Run the standalone Python standard-library script [seven_volume.py](seven_volume.py) with
assertions enabled. See the [replay](seven-volume-replay.txt). The resulting rational number is
$$
 \frac{7925243558000418359863520755724736841}
      {227151150630429523968000000000000000000}
 < \frac{3489}{100000}.
$$
The four free coefficients do not enter the argument. The same dilation
as in the original theorem transfers the fraction to weighted boxes.

## The larger region

Repeat the same proof with $C=1123/100$ and the two inequalities
of [ADJOINT-CONE-44](ADJOINT-CONE-44.md). It now suffices to consider
$0<t<1/\sqrt{2}$ and $0\le k<1/10$. Use $T=707107/10^6$,
$\Delta k=1/(10L)$ and the same numbers $N,M,L$ of subdivisions.
The second exact comparison in the [script](seven_volume.py) gives
$$
 \frac{465130831745199840262420942096072294439}
      {26921617852495350988800000000000000000000}
          <\frac{17278}{10^6}
$$
as an upper bound on the uncovered fraction. This is an integral
over the full 43 coefficients of the centered monic slice, leaving
the four free readouts arbitrary. It does not imply that the
remaining set has empty interior.
