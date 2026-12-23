# Shifted leading powers in the quartic basis

Fix $n=4k$, $k=8$ or $11$, and let $d=k-2$.
This note uses independent polynomial calculations at the two
degrees. Write
$$
 q=X^4+aX^2+bX+c,\qquad V=(X+1)^n.
$$
Use the unique basis $X^l q^i$ with $0\le l<4$ and write
$$
 A_i=[Xq^i]V,\qquad B_i=[X^2q^i]V,\qquad
 C_j=[X^3q^{d-j}]V\quad(0\le j\le d).
$$
The coefficient of $X^3q^{k-1}$ is $n$. Put $A=A_d,\ B=B_d$.

**Theorem.** At each degree the equations $C_0=C_1=0$ define
a smooth real curve with three components. The locus $B=0$ on
it consists of four points and the locus $C_2=0$ consists of
seven other points. At each of the seven,
$$
                     bAB\ne0,\qquad C_3<0 .                        \tag{1}
$$
In fact there is no complex solution of $C_0=C_1=C_2=0$ with
$bAB C_3=0$. The seven real points are transverse intersections.
There is no sign or root condition on the original quartic.

## 1. Computing the equations

With $T=1+ax^2+bx^3+cx^4$ one has
$$
 \begin{aligned}
 A_i&=[x^{n-4i-1}]\,(1+x)^n(1+a x^2)T^{-i-1},\\
 B_i&=[x^{n-4i-2}]\,(1+x)^n T^{-i-1},\\
 C_j&=[x^{5+4j}]\,(1+x)^n T^{-(d-j+1)} .
 \end{aligned}                                                       \tag{2}
$$
Indeed in the quotient by $X^4=Z-aX^2-bX-c$ one has
$$
 \frac1{1-xX}
 =\frac{1+ax^2+bx^3+(x+ax^3)X+x^2X^2+x^3X^3}{T-x^4 Z}.
$$
Multiply by $(1+x)^n$ and extract $x^n$. The
[checker](shifted_coefficients.py) computes the required entries
both by (2) and by direct multivariate polynomial division.

The coefficient of $c$ in $C_0$ is $-n(k-1)$. Solving $C_0=0$
gives $c=c_*(a,b)$ as follows.
$$
 \begin{array}{c|l}
 n&c_*(a,b)\\ \hline
 32&4a^2+ab/4-155a-31b/2+899\\
 44&11a^2/2+ab/4-301a-43b/2+12341/5
 \end{array}
$$
Write $F=C_1|_{c_*}$ and $G=C_2|_{c_*}$. On this graph,
$$
      F_a=-d A,\qquad F_b=-d B,\qquad [b^3]F=-\binom{k}{3}.           \tag{3}
$$
To see the two derivative identities, differentiate the quartic
basis expansion of the fixed $V$, then extract $X^3q^{d-1}$.
Before inserting $c_*$ the derivatives of $C_1$ are
$-d(A-aC_0),-d B,-d C_0$ in the order $a,b,c$. The $-aC_0$
comes from reducing $X^5$. At $C_0=0$ the chain rule therefore
gives (3).

## 2. Elimination and real branches

Every expression below is restricted to $c=c_*$. Let
$R_H(a)=\operatorname{Res}_b(F,H)$ up to nonzero rational factors.
The nonzero constant leading coefficient of the cubic $F$
excludes projection roots at infinity in $b$. These are the exact
checks in the [transcript](shifted-coefficients-replay.txt).

* $R_B$ has degree 10, is square-free and has four real roots.
  It is proportional to the cubic discriminant, whose leading
  coefficient in $a$ is negative. The resultant $R_A$ has
  degree 11 and is relatively prime to $R_B$.
* $R_G$ has degree 21, is square-free and has seven real roots.
  It is relatively prime to each of $R_B,R_A,R_b,R_{C_3}$.
* For both $H=B,G$ the penultimate subresultant in $b$ has
  the form $L(a)b+M(a)$ with $L$ prime to $R_H$. Substitution
  of $-M/L$ in both equations gives zero modulo $R_H$ after
  clearing denominators. Thus every resultant root lifts to
  exactly one point, real when its first coordinate is real.
  The script also checks the signs of
  $F_aG_b-F_bG_a$ at all seven real intersections.

By (3) there is no singular point on $F=0$. Let
$\alpha_1<\cdots<\alpha_4$ be the real roots of $R_B$.
The following displays are rounded within $5\cdot10^{-7}$.
The signs and all root counts use exact rational arithmetic.

| $n$ | $\alpha_1$ | $\alpha_2$ | $\alpha_3$ | $\alpha_4$ |
|---:|---:|---:|---:|---:|
| 32 | −36.274193 | 8.940728 | 13.667991 | 47.824200 |
| 44 | −50.017884 | 12.790521 | 19.148277 | 65.296472 |

There are three distinct real values of $b$ on
$(\alpha_1,\alpha_2)$ and $(\alpha_3,\alpha_4)$, one outside the
two closed intervals, and one simple and one double root at
each endpoint. At every double root $F_{bb}<0$. Since the cubic
leading coefficient is negative, the upper two roots coalesce.
The least root therefore forms one global analytic graph, and
each pair of upper branches forms a compact oval with ordinary
folds. Each fold has $F_a\ne0$. The signs of $G$ at the folds in
increasing $a$ order are $-,+,+,-$.

Here are the $a$ coordinates of the seven zeros of $G$. The column
numbering uses 0 for the global graph, 1 and 2 for the ovals from
left to right. The sign column lists $A,B,C_3$ in that order
for both degrees. In a three-root fiber, $B<0$ labels the middle
root, and $B>0$ with $F_{bb}>0$ labels the least root. These
tests and the intervals above suffice to identify the indicated
branches.

| $a$ at 32 | $a$ at 44 | Component | Signs |
|---:|---:|---:|:---:|
| −22.190805 | −30.321918 | 1 | $++-$ |
| 7.879660 | 11.486536 | 1 | $---$ |
| 8.369700 | 11.822122 | 1 | $---$ |
| 8.452181 | 12.378378 | 0 | $-+-$ |
| 8.850843 | 12.696925 | 1 | $+--$ |
| 15.440767 | 21.505236 | 2 | $---$ |
| 43.415902 | 59.498934 | 2 | $++-$ |

Thus exactly one point is on the global graph, four on the
first oval and two on the second. This proves (1).

## 3. Two different first odd entries at an even quartic

Suppose $b=0$. The raw coordinate and the centered variation are
$$
 \gamma_{\rm raw}=A_{k-1}=\binom n3-n(k-1)a,\qquad
 \gamma_{\rm cent}=\gamma_{\rm raw}-2ka .
$$
Indeed the first-order change in the normalized, centered
polynomial starting from $q^k+\epsilon V$ is
$V-q^k-(q^k)'$. The last term removes $nX^3 q^{k-1}$
and also $2kaXq^{k-1}$. Neither $C_0$ nor $A_d$ is changed by
these subtractions. Solving $C_0=0$ together with each zero gives
the following exact data.

| $n$ | Zero coordinate | $a$ | $c$ | $A_d$ |
|---:|:---|---:|---:|---:|
| 32 | raw | $155/7$ | $-28024/49$ | $403101184/49$ |
| 32 | centered | $62/3$ | $-5363/9$ | $228001280/27$ |
| 44 | raw | $301/10$ | $-321769/200$ | $4304904967/50$ |
| 44 | centered | $86/3$ | $-73831/45$ | $2354737792/27$ |

Here $C_1<0$ and $B_d>0$ at all four points. When the centered
entry and $C_0$ vanish, the highest remaining odd term of the
variation is of degree $n-7$ with coefficient $A_d>0$.
This uses evenness of $q$. The raw entry corresponds instead to
dropping the leading cubic-basis term $nX^3q^{k-1}$ alone.

## 4. Which mixed limits need checking?

The following reduction concerns one regime of moving quartics.
It does not assert existence of the remaining mixed inverses.
Suppose the centered monic targets in the normalized frame, modulo
$E=\langle1,X,X^2,X^4\rangle$, have the form
$$
 q^k+L X^3+r\,p\big(V-q^k-(q^k)'\big)+o(r),\qquad r\downarrow0,
$$
where $q$ tends to a fixed centered monic quartic and $L,p$ have
finite nonzero limits. Match the top three coefficients using
$\widehat q=q+O(r)$ as in
[QUARTIC-DENSITY-67](QUARTIC-DENSITY-67.md).
Write $\widetilde A_i,\widetilde B_i,\widetilde C_j$ for the actual
nonpure target entries relative to $\widehat q$, and
$y=|\widetilde C_0|>0$. We have
$$
 \widetilde C_j=rp C_j+o(r)\quad(0\le j<d),\qquad
 \widetilde C_d=L+O(r),\quad
 \widetilde A_d=rp A+o(r),\quad \widetilde B_d=rp B+o(r).
$$
The first variation of $\widehat q^k$ from the match is
$k q^{k-1}(\widehat q-q)$, entirely above the indicated lower
layers. The basis change on the bounded perturbation costs only
$O(r^2)$, and $LX^3$ is unchanged. All other nonfree entries below
the matched top block are $O(r)$.

Use the ordinary order from QUARTIC-DENSITY-67 with $s=3$ or $4$,
$f^3=\widetilde C_0/(s N^2)$ and
$$
 N=\max\left\{
 \frac{s|\widetilde B_d|^{3/2}}y,\
 \max_{1\le j\le d}\left(\frac{s|\widetilde C_j|}y\right)^{1/j}
 \right\}.
$$
Then $N\to\infty$, $yN^d\gtrsim1$. The multiplication table tends
to $U^4=0$. The normalized cubic coordinates have magnitudes
$s|\widetilde C_j|/(yN^j)$ and the entry $\widetilde B_d$ has
magnitude $s^{2/3}|\widetilde B_d|/(yN)^{2/3}$. The first layer
is $O(r y^{-1/3}N^{-4/3})$, and the remaining second layer is
$O(r y^{-2/3}N^{-5/3})$. Pure lower terms vanish.

If the limit has $C_0\ne0$ or $C_1\ne0$ then $yN\gtrsim r$.
Only cubic positions 1 and $d$ can survive and
[CUBIC-PAIRS-67](CUBIC-PAIRS-67.md) applies.
On $C_0=C_1=0$ the following are the remaining **possible supports**
beyond the normalized leading cubic term.

| Condition | $n=32$ | $n=44$ |
|---|---|---|
| $C_2\ne0$ | $(B_6,C_1,C_2)$ or $(C_1,C_2,C_6)$ | $(B_9,C_1,C_2)$ or $(C_1,C_2,C_9)$ |
| $C_2=0$ | $(B_6,C_1,C_2,C_6)$ | $(B_9,C_1,C_2,C_3)$ or $(C_1,C_2,C_3,C_9)$ |

The table lists the positions of the **normalized** entries.
A limiting zero of an unscaled coefficient does not force its
normalized value to vanish. Subsets of the indicated supports
are allowed.

To prove the table first suppose $C_2\ne0$. Then $yN^2\gtrsim r$,
so all cubic positions $3,\ldots,d-1$ vanish. Both layer estimates
above tend to zero. If the normalized second-layer entry at $d$
survives on a convergent subsequence then $yN\lesssim r^{3/2}$.
Hence $N\gtrsim r^{-1/2}$ and $yN^d\gtrsim r N^{d-2}\to\infty$.
The last cubic coordinate vanishes.

At $C_2=0$, (1) gives $yN\gtrsim r^{3/2}$ and $yN^3\gtrsim r$.
Both lower layer estimates still tend to zero, and positions
$4,\ldots,d-1$ vanish. When $d=6$ the position 3 estimate is
$$
             \frac{r}{yN^3}
         \lesssim \min(r N^3,r^{-1/2}N^{-2})\le r^{1/10},
$$
using $N=r^{-3/10}$ as the split. When $d=9$, survival of the top
second-layer entry gives $yN\lesssim r^{3/2}$, hence
$N\gtrsim r^{-1/4}$ and $yN^9\gtrsim r N^6\to\infty$.
This proves the last row. A separate regular physical inverse on
each of the seven cubic lines at a given degree would remove
that row for the stated regime, by openness.

## 5. Dyadic data and reproduction

The [degree-32 rows](shifted-seven32.txt) and
[degree-44 rows](shifted-seven44.txt) each contain seven lines
in increasing order of the original $a$. Each line has four
integers $p,x,y,z$. With
$\rho=\max(\sqrt{|a|},\sqrt[3]{|b|},\sqrt[4]{|c|})$ they satisfy
$$
 \rho\le p<2\rho,\qquad
 \left\|(a/p^2,b/p^3,c/p^4)-2^{-160}(x,y,z)\right\|_\infty
                       < 2^{-161}.
$$
Here $p$ is a power of two. These are the signed coefficients
of $p^{-4}q(pX)$, so the multiplication table takes their
**negatives** with no input reflection. The normalized cubic-line
coefficient is $L/p^{n-3}$. All real $L$ are allowed.

The checker isolates every real projected root in a sign-changing
rational interval of width at most $10^{-98}$ and checks the count
by a separate exact root count. It evaluates the rational formula
for $b$ and the polynomial for $c$ by interval arithmetic, proves
all asserted signs and checks each dyadic rounding on the entire
interval. The default invocation recomputes and compares both
files. Run `python -B shifted_coefficients.py` with assertions enabled,
SymPy and python-flint. The optional `--emit` flag writes the data.
