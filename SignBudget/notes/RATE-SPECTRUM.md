# Growth rates for sign approximation under a multiplication budget

## 1. Setup and main results

Use the unrestricted [MF-01 model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-01/README.md). The error $E_m(\delta)$ is the infimum of the uniform sign error on $[-1,-\delta]\cup[\delta,1]$ over real straight-line programs from $1,x$ using at most $m$ nonscalar products. All real linear combinations are free. Write $\log$ for the natural logarithm and put

$$
L=\log 2,\qquad t(\delta)=\log\frac{1+\delta}{1-\delta},\qquad
g(t)=\frac{e^t-1}{e^t+1},\qquad S_m(t)=-\log E_m(g(t)).
$$

The functions $t(\delta)$ and $g(t)$ are inverse on $(0,1)$ and $(0,\infty)$. For $m\ge1$ define
$$
 R_m(\delta)=(-\log E_m(\delta))^{1/m}.
$$

**Theorem 1 (uniform amplification).** Let $\alpha_m=\lim_{t\to\infty} S_m(t)/t$. The endpoint theorem in `EndpointLaw.lean` supplies these limits without an attainment hypothesis. For every $t_0>0$,

$$
 \lambda=\lim_{m\to\infty}\alpha_m^{1/m}
 =\sup_{n\ge1}\alpha_n^{1/n}
 =\lim_{m\to\infty}\left(\inf_{t\ge t_0}\frac{S_m(t)}{t}\right)^{1/m}.
 \tag{1}
$$

The same $\lambda$ works for every $t_0$. For $0<c<\lambda$ there exists $C=C(c,t_0)>0$ such that $S_m(t)\ge Cc^m t$ for every $m\ge0$ and $t\ge t_0$. In particular $\lambda\le\liminf_m R_m(\delta)$ at each fixed gap.

**Theorem 2 (moving gaps).** There are two nonincreasing 1-Lipschitz functions $f_-,f_+$ on $[0,\infty)$ with the following property. Whenever $0<\delta_m<1$ and
$$
   \log t(\delta_m)/m\longrightarrow -aL,\qquad a\ge0,
   \tag{2}
$$
the set of subsequential limits of $R_m(\delta_m)$ is exactly
$$
   [\,2^{f_-(a)},\,2^{f_+(a)}\,].
   \tag{3}
$$
In particular, all fixed gaps give the same interval at $a=0$. For $a>0$ one may equivalently require $\delta_m=2^{-am+o(m)}$, since $t(\delta)\sim2\delta$ near zero. No monotonicity of the gaps is required. We have
$$
 \min(0,1-a)\le f_-(a)\le f_+(a)\le1-a,
 \qquad
 f_\pm(b)\ge\frac{1-b}{1-a}\,f_\pm(a)\quad(0\le a\le b<1).
 \tag{4}
$$
Consequently $(1-a)\log_2\lambda\le f_-(a)$ for $0\le a<1$. For $a\ge1$, $R_m(\delta_m)\to2^{1-a}$. At every scale in (2) the gain over the zero polynomial satisfies
$$
 (1-E_m(\delta_m))^{1/m}\longrightarrow 2^{\min(0,1-a)}.
 \tag{5}
$$

**Theorem 3 (inverse threshold law).** For $a\ge1$ and arbitrary gaps in $(0,1)$,
$$
 \frac{\log(-\log E_m(\delta_m))}{m}\longrightarrow (1-a)L
 \quad\Longleftrightarrow\quad
 \frac{\log\delta_m}{m}\longrightarrow -aL.
 \tag{6}
$$
Given any target errors $e_m\in(0,1)$ satisfying the left-hand limit with $e_m$ in place of $E_m(\delta_m)$, there exist gaps with $E_m(\delta_m)=e_m$ for every $m$, and every such choice has the right-hand limit. At $a=1$ this permits any constant error in $(0,1)$ and even an alternating pair of such errors.

At $0\le a<1$ the strictly positive lower rate implies $E_m(\delta_m)\to0$. At $a>1$ the error tends to 1 by (5).

The claims involving $\lambda$ use Theorem 1. The remaining conclusions of Theorems 2 and 3 hold without an assumption on endpoint exponents. Equality of the two curves below $a=1$, including the existence of a unique fixed-gap rate, remains open in this argument.

## 2. Composition and uniform amplification

Linear scaling of $x$ and the degree-based Chebyshev lower bound give
$$
 e^{-2^m t}\le E_m(g(t))\le e^{-t},\qquad
 t\le S_m(t)\le 2^m t.
 \tag{7}
$$
Both the budget and the logarithmic gap act monotonically on $S$. The exact composition inequality is
$$
 S_{m+n}(t)\ge S_n(S_m(t)).
 \tag{8}
$$
Indeed, divide an inner output of error $\varepsilon<1$ by $1+\varepsilon$. The resulting gap is at least $(1-\varepsilon)/(1+\varepsilon)$. As $\varepsilon$ decreases to the infimal error this gap tends to $g(S_m(t))$. A fixed outer polynomial with error $\eta$ at the limiting gap has error at most $\eta+\xi$ on all sufficiently close enlarged intervals, for every $\xi>0$. This follows by continuity at the two inner endpoints. Take the infimum over outer programs and let $\xi$ decrease to zero.

A useful bound with no gap threshold is $S_2(t)\ge 3t/2$. The two-product cubic $P(x)=x(3-x^2)/2$ maps the positive interval into $[P(\delta),1]$ and is odd. With $q=(1-\delta)/(1+\delta)$, optimal linear scaling of its output bounds the error by
$$
 \frac{1-P(\delta)}{1+P(\delta)}
 = q^2\frac{2+\delta}{2-\delta}\le q^{3/2},
$$
where the last inequality follows from $(1-\delta)(2+\delta)^2\le(1+\delta)(2-\delta)^2$. By (8),
$$
 S_k(t)\ge (3/2)^{\lfloor k/2\rfloor}t.
 \tag{9}
$$

Taking endpoint limits in (8) gives $\alpha_{m+n}\ge\alpha_m\alpha_n$, since $S_m(t)\ge t$. The bounds $1\le\alpha_m\le2^m$ allow Fekete's lemma on $\log\alpha_m$, proving the first two equalities in (1). For $0<c<\lambda$ choose $n$ with $\alpha_n>c^n$. For all $s\ge T$ we have $S_n(s)\ge c^n s$. Choose $M$ with $S_M(t_0)\ge T$ by (9). For all $m\ge M$ and $t\ge t_0$, (8) now gives $S_{m+n}(t)\ge c^n S_m(t)$. Induction using (7) yields $S_m(t)\ge C c^m t$ with $C=\max(1,c)^{-M-n}$. This gives the lower bound in the final limit in (1). The upper bound follows by taking $t\to\infty$ in the infimum at each fixed budget.

In particular $60^{1/8}\le\lambda\le2$ using [Sahraneshinsamani's mirrored contact construction](https://github.com/snima/mf01-optimal-sign-budget/tree/aab84c537aafc713edabb1b67ca3ab1687d30202). The eight-product output has error $O((1-\delta)^{60})$, so $\alpha_8\ge60$. This particular lower bound is independent of the later transfer arguments.

## 3. Budget transfer with exponentially small gaps

Write $u_m=t(\delta_m)$ and call (2) the scale $a$ of $u$. Let
$$
 Z_m(u)=\frac{\log S_m(u_m)}{m}.
$$
The construction in `LagUniform.lean` supplies a uniform response bound
$$
 1-E_k(\delta)\ \ge\ \frac1{1024}\min\{1,2^{k-K(k)}\delta\},
 \qquad K(k)=4p^2+57p+54,
 \tag{10}
$$
where $b=\lceil\log_2(k+1)\rceil$ and $p=\lceil\log_2(16(4b+18)^2)\rceil$. In particular $K(k)=o(k)$. Since $e^t\ge 1+t$ gives $g(t)\ge t/(2+t)\ge\min(1,t)/3$, and $-\log E\ge1-E$, (10) implies
$$
 \log S_k(t)\ge
 \min\{0,(k-K(k))L+\min(0,\log t)-\log3\}-\log1024.
 \tag{11}
$$
Together with (7) this bounds the lower and upper accumulation values of $Z_m(u)$ between $\min(0,1-a)L$ and $(1-a)L$. For $a\ge1$ the bounds coincide.

**Transfer lemma.** Let $u,v$ have scales $a,b\ge0$ respectively. If $i_m/m\to A$, $j_m/m\to B$ and
$$
 0<A<B,\qquad A(1-a)<B(1-b),
 \tag{12}
$$
then eventually $S_{i_m}(u_{i_m})\le S_{j_m}(v_{j_m})$.

To prove this, choose
$$
 0<d<\min\{B-A,B(1-b)-A(1-a)\}.
$$
Reserve $i_m$ products for the outer program. Use $k_m=j_m-i_m-\lfloor dm\rfloor$ products first, then $\lfloor dm\rfloor$ for (9). By (8), (9), and (11),
$$
 \liminf_m \frac{\log S_{j_m-i_m}(v_{j_m})}{m}
 \ge \frac d2\log(3/2)
       +\min\{0,(B-A-d-bB)L\}>-aAL.
$$
The last quantity is the limit of $\log u_{i_m}/m$. Monotonicity and (8) give the assertion. The strict gain furnished by the cubic stage covers $a=0$, even if $u_m$ tends to infinity subexponentially.

For either choice of sign let $z_\pm(u)$ be the liminf or limsup of $Z_m(u)$. If $0<r<1$ and $r(1-a)<1-b$, the lemma gives
$$
 r z_\pm(u)\le z_\pm(v).
 \tag{13}
$$
For the liminf use $i_m=\lfloor rm\rfloor,j_m=m$. For the limsup use $i_m=m,j_m=\lfloor m/r\rfloor$. In both cases divide the logarithmic comparison by $m$ and use boundedness of the normalized logarithms. When $a<1$ take a limit from below to extend (13) to $0<r\le1$ with $r(1-a)\le1-b$. At equal scales $a=b<1$, apply the result both ways to prove independence of the gap sequence. This also holds for $a\ge1$ by (11).

Define $f_\pm(a)=z_\pm(u)/L$ using any sequence of scale $a$, for instance $u_m=2^{-am}$. If $b>a$, a sequence of scale $b$ is eventually smaller than one of scale $a$, giving monotonicity. Formula (13) yields (4). In particular for $0\le a\le b<1$,
$$
 0\le f_\pm(a)-f_\pm(b)\le
 \frac{b-a}{1-a} f_\pm(a)\le b-a.
$$
For $b\ge1$ the bound $0\le f_\pm(a)-f_\pm(b)\le b-a$ follows from $f_\pm(b)=1-b$ and $f_\pm(a)\le1-a$. This proves the Lipschitz assertion. The lower bound from (1) follows by applying (4) from scale zero.

## 4. Why every intermediate value occurs

Take a sequence $u$ of scale $a<1$ and write $F_m=S_m(u_m)$. For each $1<r\le R<\infty$ we claim that, for all sufficiently large $m$,
$$
       rm\le n\le Rm \quad\Longrightarrow\quad F_m\le F_n.
       \tag{14}
$$
Otherwise there are counterexamples $i\to\infty,j/i\to B\in[r,R]$ by compactness of the ratio interval. Choose
$$
 1+a(B-1)<K<B,\qquad \frac{aB}{K}<b<\frac{K-1+a}{K}.
$$
The transfer lemma gives $F_i\le S_{\lfloor Ki\rfloor}(2^{-b\lfloor Ki\rfloor})$ for all sufficiently large $i$. Here $\lfloor Ki\rfloor<j$ and $2^{-b\lfloor Ki\rfloor}<u_j$ eventually, since $bK>aB$. Monotonicity contradicts the counterexamples. This proves (14).

Suppose some open interval $(p,q)$ strictly inside $(z_-(u),z_+(u))$ is eventually missed by $Z_m(u)$. We have $p>0$ by (11). Choose $r>1$ with $pr^3<q$. By (14), from any sufficiently late index $i$ with $Z_i(u)\ge q$ there can be no $n\in[ri,r^3i]$ with $Z_n(u)\le p$, since
$$
 q i\le\log F_i\le\log F_n\le pn\le pr^3 i.
$$
Choose an arbitrarily late high index $m$ and the first low index $n\ge rm$. Such indices exist by the strict interior choice of $p,q$. We must have $n>r^3m$. Now take $i=\lfloor n/r\rfloor$. For large enough $n$, $ri\le n\le r^2 i$, so $rm<i<n$. Minimality of $n$ and the missing interval force $Z_i(u)\ge q$, a contradiction. Thus every intermediate value is a subsequential limit. The endpoints are subsequential limits by boundedness. Exponentiation proves (3).

## 5. Gain and the inverse threshold law

For $S=-\log E>0$ we have
$$
 \tfrac12\min(1,S)\le1-E\le\min(1,S)
$$
by $e^S\ge1+S$ and $1-e^{-S}\le S$. Hence $\log(1-E_m(\delta_m))/m$ differs from $\min(0,Z_m(u))$ by at most $L/m$. The bounds following (11) give (5).

To recover the input limit in (6), assume only that $Z_m(u)\to(1-a)L$ for some $a\ge1$. The preceding clipping estimate gives the same limit for $\log(1-E_m(\delta_m))/m$. By (7), $1-E_m(\delta_m)\le2^{m+1}\delta_m$, using $1-q^N\le N(1-q)$ with $q=(1-\delta_m)/(1+\delta_m)$. Thus $\liminf_m\log\delta_m/m\ge-aL$.

For each $0<b<a$, the reference sequence $v_m=2^{-bm}$ has $z_-(v)>(1-a)L$. For $b\ge1$ this follows from (4). For $b<1$ it follows from $f_-(0)\ge\log_2(3/2)/2>0$ by (9) and transfer. Eventually $S_m(u_m)<S_m(v_m)$, so $\delta_m\le u_m<v_m$. Letting $b$ increase to $a$ gives the required upper limit. The implication from the input limit to the output limit in (6) follows from (11) and (7).

Finally, fix $m$ and $e\in(0,1)$. Put $T=-\log e$. By (7), $S_m(T/2^m)\le T\le S_m(T)$. Continuity of $E_m$ on $(0,1)$, supplied by the interval expansion estimate for the infimum, gives some $t$ with $E_m(g(t))=e$. Applying this separately at each budget and invoking (6) proves the trajectory assertion.

## Formalization guide

The entries below are Lean module names under **SignBudget**. The main rate statements are in the **SignBudget.Rate** namespace.

| Claim | Module and declarations |
|---|---|
| Endpoint input | **EndpointLaw** — **Endpoint.squeeze_limit** |
| Composition and supermultiplicativity | **Squeeze** — **squeeze_comp**, **alpha_supermul** |
| Formula (1) | **EndpointRate** — **endpointRate_tendsto**, **uniform_geometric**, **amplification_tendsto**, **fixed_gap** |
| Cubic gain and moving gaps at scale zero | **MovingGap** — **squeeze_cubic**, **moving_gap** |
| Response bound and vanishing fractional cost | **LagUniform** — **lag_score_clog** and **Cost** — **cost_ratio** |
| Transfer | **GapScale** — **GapScale.compare**, **GapScale.rates**, **GapScale.invariant** |
| Curves and threshold | **GapSpectrum** — **curves_transfer**, **curves_lipschitz**, **exponential_threshold** |
| Complete cluster interval | **RateInterval** — **cluster_spectrum**, **fixed_cluster_spectrum**, **exponential_cluster_spectrum** |
| Gain and converse | **GrowthThreshold** — **gain_limit**, **threshold_iff**, **realize_trajectory** |
| Auxiliary inputs | **Stretch** — **continuous_error** and **Asymmetric** — **Asymmetric.upper_witness** |
