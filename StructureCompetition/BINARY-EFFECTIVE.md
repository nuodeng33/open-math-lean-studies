# An explicit high-degree bound for local extrema of binary forms

This finite bound is kept for comparison with the proof by
compactness. [The direct argument](BINARY-CLASSIFICATION.md) treats
every degree from three on.

**Theorem.** For every $d\ge10^6$, let $P$ be a real binary form of
degree $d$ locally maximizing its Bombieri norm on the spectral unit
ball. Assume that $G(t)=(d/dt)P(\cos t,\sin t)$ has $d$ distinct real
projective roots. Then $P$ is a rotation of
$\operatorname{Re}(x+iy)^d$.

This is a fully quantitative version of [BINARY-ASYMPTOTIC](BINARY-ASYMPTOTIC.md).
The large threshold is chosen for convenience. There is no claim that
it is close to the first valid degree. The separate real-root argument
is needed to remove the stated root hypothesis. The global extremality
of the harmonic is already known from [Agrachev, Kozhasov and Uschmajew,
Theorem 1.1](https://arxiv.org/pdf/1904.00488).

Suppose that $P$ is nonharmonic. Use the hypotheses and notation of
BINARY-ASYMPTOTIC §1 and [BINARY-FORMS](BINARY-FORMS.md). For clarity, the elementary input is collected here.
Put $P(t)=P(\cos t,\sin t)$, $x_t=(\cos t,\sin t)$, and
$M=\|P\|_B^2$. The spectral norm is one. The contact lines $x_{t_i}$
have $\sigma_i=P(t_i)=\pm1$, and
$$
 P=\sum_i\lambda_i\sigma_i x_{t_i}^{\otimes d},
     \qquad \lambda_i\ge0,\qquad \sum_i\lambda_i=M.                 \tag{1}
$$
There are more than $d/2$ contacts and $\max |G|\ge2/\pi$.
The proof of these statements uses first-order separation,
two-sided perturbations vanishing to second order at the contacts,
and the constant-function perturbation for even $d$ with only one
contact sign, as in BINARY-ASYMPTOTIC §1 and [BINARY-FORMS](BINARY-FORMS.md).

For $0\le j\le d/2$ let $a_j$ be the amplitude of frequency $d-2j$
in $P$, with the absolute value for frequency zero. Put $e_j=1$
except at frequency zero, where $e_j=2$. Write $a=a_0>0$. We use
$$
 \begin{aligned}
  \mu:=2^{1-d}M&=\sum_j\frac{e_j a_j^2}{\binom dj},
       &e_j a_j&\le\mu\binom dj,&\sum_j e_j a_j^2&\le2,\\
  a&\le\mu\le a^2+2(1-a^2)/d,
       &a&\le 2/(d-2),&\mu&\le3/d .
 \end{aligned}                                                      \tag{2}
$$
The first line follows from the unitary coordinates
$(x\pm iy)/\sqrt2$, the cosine power expansion in (1), and Parseval.
The second follows by integrating $P^2+(G/d)^2\le1$ and using $a<1$
in the nonharmonic case. For the projective root set $\Gamma$ write
$$
  G(t)=c e^{-idt} B(e^{2it}),\qquad
        B(z)=\prod_{\alpha\in\Gamma}(1-ze^{-2i\alpha}),
                        \qquad |c|=da/2 .                          \tag{3}
$$

Choose an index $k$ giving a largest summand of $\mu$ and put
$n=d-2k$, $\beta=n/d$. By (2),
$$
          a_k\ge\frac1{d+1},\qquad
       \frac1{d+1}\le \mu\binom dk\le 2(d+1).                       \tag{4}
$$
We exclude in turn the ranges $\beta\ge99/100$, $\beta\le1/48$ and
the interval between them. All logarithms are natural.

## 1. The large-frequency endpoint

Put $q=-\log\mu\ge\log(d/3)>12$. We claim $q>d/20$.
Indeed, $B$ is zero-free on the open unit disk and bounded there
by $2/a$ by Bernstein's inequality. Harnack's inequality applied
to $\log(2/a)-\log|B|$ gives $|B|\le(2/a)^{2/5}$ on $|z|=1/4$.
Cauchy's coefficient bound in (3) gives
$$
               a_j\le\frac d{d-2j}\,4^j 2^{2/5} a^{3/5}
                        \qquad(2j<d).
$$
If $q\le d/20$, then for $j\le q/3$ the prefactor $d/(d-2j)$ is at
most $30/29$. Summing a geometric series and using $a\le e^{-q}$
gives
$$
       \sum_{j\le q/3} a_j
           \le \frac{30}{29}\,\frac43\, 2^{2/5}
                   e^{-(3/5-(\log4)/3)q}
           \le2e^{-0.13q}<1/2 .
$$
By (2) these terms contribute less than $\mu/2$ to $\mu$.
For $j_0=\lfloor q/3\rfloor+1$ one has
$j_0\le(1/3+1/12)q$ and hence $\log(d/j_0)>3.75$.
The remaining contribution is at most
$$
             2/\binom d{j_0}\le 2(j_0/d)^{j_0}
                           \le 2e^{-1.25q}<\mu/4.
$$
This proves the claim. Now (4) implies
$\log\binom dk>d/20-\log(d+1)>0.049d$. If $k/d\le1/200$,
the entropy bound $\binom dk\le\exp(d\mathcal H(k/d))$ gives
$\log\binom dk\le d\mathcal H(1/200)<0.032d$, a contradiction.
Here $\mathcal H(x)=-x\log x-(1-x)\log(1-x)$.
We obtain $\beta<99/100$.

## 2. The small-frequency endpoint

Suppose $\beta\le1/48$. By (4) and
$\binom dk\ge e^{d\mathcal H(k/d)}/(d+1)$,
$$
        M\le(d+1)^2 e^{d I(\beta)},\qquad
        I(\beta)=\log2-\mathcal H((1-\beta)/2)
                      \le\frac{\beta^2}{2(1-\beta^2)} .
$$
The last inequality follows by integrating $I''(\beta)=1/(1-\beta^2)$
twice from zero. It follows for $d\ge10^6$ that
$$
               \log(\pi d M/2)\le 0.00026d.                         \tag{5}
$$
For example $I(\beta)\le1/4606$, and
$\log(\pi d(d+1)^2/2)/d$ is decreasing in this range and below
$4.2\cdot10^{-5}$.

Rotate to make $|G(0)|=\max|G|$. By (3) and $a\le\mu$,
$$
        \prod_{\alpha\in\Gamma}|\sin\alpha|^{-1}
               =\frac{d a 2^{d-1}}{|G(0)|}\le\frac{\pi d M}{2}.
$$
Thus fewer than $d/280$ of the projective critical directions have
distance at least $\pi/8$ from $\pi/2$, since each of these would
cost at least $-\log\cos(\pi/8)\ge\pi^2/128$ in (5).

On the complex rectangle
$\pi/4-0.01\le\operatorname{Re}t\le3\pi/4+0.01$,
$|\operatorname{Im}t|\le0.01$,
every factor $|\sin(t-\alpha)|$ with $\alpha$ in the indicated
neighborhood of $\pi/2$ is bounded by
$\sqrt{\sin^2(3\pi/8+0.01)+\sinh^2(0.01)}<0.93$. All others are bounded by
$\cosh(0.01)<1.001$. Consequently
$$
       |G(t)|\le dM\,(0.93)^{279d/280}(1.001)^{d/280}
                                                 <e^{-0.071d}.
$$
The rectangle contains a real contact since there are more than $d/2$
of them. Integration from that point gives $|P(t)-\sigma|\le2e^{-0.071d}$
on the rectangle for a sign $\sigma$.

Fix $t_0=\pi/4$, $x_0=x_{t_0}$. In the complex polydisk of radius
$1/256$ about $x_0$, write $x=r x_t$. For precise branches take
$$
   u_\pm=(x_1\pm i x_2)e^{\mp i t_0},\qquad
   \log r=(\log u_++\log u_-)/2,\qquad
   t=t_0+(\log u_+-\log u_-)/(2i).
$$
As $|u_\pm-1|\le1/128$, the logarithms near $1$ have magnitude at most
$1/127$. Thus $t$ belongs to the preceding rectangle and $|r|\le e^{1/127}$.
For the local analytic branch $I(x)=r^d$ we have
$$
                |P(x)-\sigma I(x)|\le e^{-0.062d}.                  \tag{6}
$$
Here $P(x)$ again means the homogeneous form.

Let $J$ consist of all contact angles within projective distance
strictly less than $\pi/8$ of $t_0$. Its cardinality $m$ is less
than $d/280$ by the concentration bound. With
$(d)_j=d(d-1)\cdots(d-j+1)$ put
$$
       D=\frac{1}{(d)_{2m}}\prod_{i\in J}\partial_{x_{t_i}^\perp}^2 .
$$
At $x_0$ equation (1) then gives
$$
   |DP(x_0)|\le M\cos(\pi/8)^{d-2m}
          \le \exp\big(0.00026d-(\pi^2/128)(d-2m)\big)
          < e^{-0.075d}.
$$
Indeed all terms indexed by $J$ are killed and every differentiated
linear factor has magnitude at most one. Expanding the directional
derivatives in the two coordinates, Cauchy's estimate on (6) gives
$$
  |D(P-\sigma I)(x_0)|\le
      e^{-0.062d} 512^{2m}\frac{(2m)!}{(d)_{2m}}<e^{-0.05d}.
$$
Indeed $(2m)!/(d)_{2m}=1/\binom d{2m}\le(2m/d)^{2m}$
for $m>0$, giving an extra factor at most
$(512/140)^{d/140}<e^{0.01d}$. At $m=0$ the factor is one.
Hence $|DI(x_0)|\le e^{-0.049d}$.

On the real neighborhood $I(x)=\|x\|^d$. Rotation invariance gives
$I(x)=c_d\int_0^{2\pi}|x\cdot x_\phi|^d\,d\phi/(2\pi)$ with $c_d\ge1$.
This integral can be differentiated $2m<d$ times even in odd degree.
It gives
$$
     DI(x_0)=c_d\int_0^{2\pi}|\cos(t_0-\phi)|^{d-2m}
                    \prod_{i\in J}\sin^2(t_i-\phi)\,\frac{d\phi}{2\pi}.
$$
Restrict to $|\phi-t_0|\le h=1/20$. The average of each
$\log|\sin(t_i-\phi)|$ is at least $\log(2h/\pi)-1>-4.5$,
since the smallest integral over an interval of that length centers
the interval at a zero, and $\sin u\ge2u/\pi$ for $0\le u\le\pi/2$.
By Jensen's inequality and $\log\cos h>-0.002$,
$$
          DI(x_0)\ge\frac1{20\pi}e^{-0.002d-9m}>e^{-0.035d}.
$$
This contradiction proves $\beta>1/48$.

## 3. Curvature in the remaining interval

For $0<\beta<1$ let
$$
       L=\operatorname{arctanh}\beta
                 =\tfrac12\log((d-k)/k).
$$
On $0\le\tau\le L$ one has
$$
  \frac{n e^{n\tau}}{2(d+1)}
           \le \max_t |G(t+i\tau)|
           \le 2d(d+1)^2 e^{n\tau}.                                \tag{7}
$$
For the lower bound use the Fourier coefficient of frequency $-n$
and (4). For the upper bound, if $j\le k$ then
$$
 a_j\le\mu\binom dj\le2(d+1)\frac{\binom dj}{\binom dk}
                \le 2(d+1)e^{-2L(k-j)}.
$$
For $j>k$ use $a_j\le2$. The angular derivative costs at most $d$,
and there are at most $d+1$ terms. This proves (7).

Use the variable $x=\log\tanh\tau$ for $\tau>0$. Define
$$
 V(x)=\log\max_t|G(t+i\tau)|-d\log\cosh\tau,\qquad
 \Psi(x)=n\tau-d\log\cosh\tau .
$$
Extend $V$ to $x=0$ by its limit at $\tau\to\infty$.
It is convex. By (3), apart from a constant it is the
maximum over $t$ of sums of functions of the form
$$
       \tfrac12\log\big(\sin^2(t-\alpha)+e^{2x}\cos^2(t-\alpha)\big),
$$
which are convex by direct differentiation. The limiting value is
$$
   V(0)=\log(d a2^{d-1})\le\log(dM)
             \le d I(\beta)+\log(d(d+1)^2)
$$
by the first inequality of §2 for $M$, valid for all $\beta$.

At $x=\log\beta$ one has $\tau=L$ and $\Psi(x)=d I(\beta)$.
With $s=\tanh\tau$ the derivative of $\Psi(\log s)$ in $s$ is
$d(\beta-s)/(1-s^2)$. Hence
$$
  \Psi(\log\beta)-\Psi(\log(\beta/4))
      =d\int_{\beta/4}^{\beta}\frac{\beta-s}{1-s^2}\,ds
      \ge 9d\beta^2/32.
$$
Use the upper bound in (7) at $\log(\beta/4)$, the lower bound
at $\log\beta$, and the bound on $V(0)$. The convexity inequality
at the middle of these three ordered arguments, with left-end
weight $\log(1/\beta)/\log(4/\beta)$, forces
$$
     9d\beta^2/32\le
      \log\!\left(4(d+1)^3/\beta\right)
                \left(1+\frac{\log 4}{\log(1/\beta)}\right).          \tag{8}
$$
For $1/48\le\beta\le1/4$ the right side is at most
$2\log(192(d+1)^3)$ and the left side at least $9d/(32\cdot48^2)$.
At $d=10^6$ these bounds are respectively below 94 and above 122.
For $1/4\le\beta\le99/100$ use $140\log(192(d+1)^3)$ and
$9d/(32\cdot16)$, respectively below 6580 and above 17578 at
that degree. Each contradiction persists since
$\log(192(d+1)^3)/d$ decreases on the stated range. This proves
the theorem. $\square$

Thus from $10^6$ on, the local minimizers of the symmetric
uniform-to-Bombieri ratio are exactly the pure harmonic up to
rotations and scaling, and in even degree also the radial form up
to scaling. The proof does not imply failure in any smaller degree.
The spectral ball, normalization, real-root test and radial
exception are in [BINARY-FORMS](BINARY-FORMS.md).

The [Arb script](check_binary_effective.py) checks the numerical
margins at the cutoff with 192-bit balls. The monotonicity arguments
above are analytical. Run `python -B check_binary_effective.py` with
python-flint, and compare the [replay](check-binary-effective.txt).
