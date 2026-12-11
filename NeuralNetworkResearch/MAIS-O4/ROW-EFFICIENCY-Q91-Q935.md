# Geometric donor replay through activation 0.967

The exact three-feature plateau extends from the earlier cutoff at \(q=0.91\) through \(q=0.967\), using 192 additional accepted slabs with no gaps. In this interval the common-length all-negative equilateral model is globally optimal once the cap reaches \(1/2\). The page also records narrower production replays on \([0.93999,0.94]\) and \([0.94999,0.95]\). [Earlier replay](ROW-EFFICIENCY-Q90-Q91.md) · [Row-efficiency comparison](ROW-EFFICIENCY-FRONTIER.md)

## Projected donor geometry

Write \(p_i=G_{ii}^2/\|Ge_i\|^2\), \(D=2-\sum_i p_i\), and use a rank-two projector \(P=I-zz^\top\) whose range contains the Gram range. Set \(s_i=P_{ii}\) and \(w_i=z_i^2\). The vectors \(r_i=Ge_i/G_{ii}\) and \(r_i^*=Pe_i/s_i\) have own coordinate one, and their difference is orthogonal to \(Pe_i\). Consequently
\[
\|r_i-r_i^*\|^2=\frac{s_i-p_i}{s_i p_i},\qquad \sum_i(s_i-p_i)=D.
\]

Suppose a single bad row has \(p_b\le m\) and allowance \(\epsilon\). Let \(K_->0\) be the certified lower bound on the tangent slope. If \(D\ge\epsilon/K_-\), the rank deficit pays the allowance. Otherwise divide this deficit range into \(N\) bins. In bin \(j\), put \(d=(j+1)\epsilon/(N K_-)\) and \(r=\epsilon(1-j/N)\). The rank deficit has paid at least \(j\epsilon/N\), and the two good efficiencies sum to at least \(2-m-d\).

For a donor of efficiency in \([l,u]\), we have \(w_i\ge1-u-d\), \(w_b\ge1-m-d\), and \(w_k\le u+m+d-1\) for the third feature. The ideal off magnitudes are \(\sqrt{w_iw_b}/s_i\) and \(\sqrt{w_iw_k}/s_i\). Passing from the ideal row to the actual row can shrink their absolute difference by at most \(\sqrt{2d}/l\). Thus a valid lower bound on the actual off-magnitude difference is
\[
\left[\frac{\sqrt{(1-u-d)_+}}{u+d}
\left(\sqrt{(1-m-d)_+}-\sqrt{(u+m+d-1)_+}\right)_+
-\frac{\sqrt{2d}}{l}\right]_+.
\]

Put \(h=1-(m+d)/2\). With fixed width \(\eta\), a good row of efficiency at least \(h+\eta\) pays all of \(r\). Otherwise both good efficiencies lie in \([h-\eta,h+\eta]\) and each pays \(r/2\) using the off-magnitude restriction. With the tilted option, each good row instead pays
\[
\min\left(r,\max\left(0,\frac r2+\frac{r}{2\eta}(p-h)\right)\right).
\]
The affine demands sum to at least \(r\). A row reaching the upper truncation pays \(r\) alone, and the lower truncation increases the sum when neither row reaches the upper one. The verifier certifies the tilted target with its exact affine slope in \(p\), using an outward upper credit bound on each current shared row box. The adaptive option evaluates the off-magnitude difference directly on that box's current efficiency intersection. The existing two- and three-bad-row comparisons still apply.

## Reference and equal-off reductions

The reference bias solves the checked stationary equation \(F(\beta,q)=0\). For an activation subinterval \(J\), the original derivative enclosure \(I\) of \(-F_q/F_\beta\) gives the smaller bias bracket \(\beta(q_c)+I(J-q_c)\) by the mean value theorem. Taking the hull of the target and tangent derivatives evaluated on these subintervals tightens the reference derivative while keeping a single exterior cover for the original slab.

The affine row comparison has an endpoint fallback in the geometric donor mode. At fixed activation its gap is affine in efficiency, including an affine donor credit. At either endpoint \(p\), write \(\delta=q-q_c\) and \(\mu_c=q_c/2\). The variation of the gap from the center activation is enclosed by
\[
\delta\left[A'+K'(p-2/3)-\mu_c-(1/3-\mu_c)p\right]-\frac{1-p}{4}\delta^2,
\]
using the certified reference derivative intervals. Keeping this expression together preserves the cancellation between the affine intercept and efficiency slope. A positive lower bound at both endpoints certifies the whole efficiency interval. The original check still handles every domain it certifies directly.

For an all-negative row with off magnitudes \(u,v>0\), let \(a=u^2+v^2\), \(s=u+v\), \(\mu=q/2\), and \(\alpha=B-\mu s\). On \(B\ge\max(u,v)\) and \(B+1\ge s\), integrating the own input gives
\[
C=C_{\rm aff}+q^3 T_5/120,\qquad
H=H_{\rm aff}-q^3 T_5/60-(1-q)q^2 T_4/12,
\quad T_k=\frac{((1-\mu)s-\alpha)_+^k}{uv}.
\]
Here the affine terms depend on \(a,\alpha,q\). At fixed \(a,\alpha\), the sign of the derivative of \(T_k\) where its numerator is positive is the sign of
\[
(1-\mu)((k-2)s^2-ka)+2s\alpha.
\]
The verifier requires \(\alpha\ge0\), nonnegative signs for \(k=4,5\), and the upper chamber inequality \((1-\mu)\sqrt{2a}-\alpha\le1\) at the equal-off endpoint. Along the path to that endpoint, \(s\) and \(B\) increase, \(\max(u,v)\) decreases, and both derivative expressions stay nonnegative. The gain therefore increases towards the equal-off row, with strict increase away from it when the endpoint has positive clipping correction. The verifier uses a two-dimensional cover of the equal-off profile to omit eligible boxes in the ordinary row comparison. The conditional donor covers keep their own magnitude-difference requirements.

## Exact replay

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py` from the repository root with the listed arguments. Decimals are exact rationals.

## Common flags for the continuous strips

```text
--row-efficiency --upper-hinge --tilted-local --activation-polynomial --nonnegative-offset --merge-efficiency-donors --asymmetric-donor-bins 3 --reference-subdivisions 32 --jobs 2
```

A fixed donor row `m e w` becomes `--efficiency-deficit-tier m e --efficiency-split-donor w`. A tilted donor row `m e w0 w1 w2` becomes `--efficiency-deficit-tier m e --asymmetric-donor-widths w0 w1 w2`.

## [0.91,0.915]

The production replay accepted ten slabs.

```text
.91 .915 --width 1/2000 --local-bias-slope 37/20 --tilted-local-box .012 .006 --tied-ratio-cap 18
```

The first eight fixed donor rows are common to the first three strips.

```text
.55 .000016 .030
.495 .000043 .038
.45 .000074 .040
.415 .000104 .034
.3875 .000138 .038
.36 .000165 .036
.34 .000197 .038
.3175 .000226 .038
```

Finish the lower strip with these rows.

```text
.2975 .000260 .042
.2775 .000304 .038
.25 .000355 .036
.2175 .000430 .038
.1725 .000538 .036
.105 .000715 .032
```

## [0.915,0.919]

The production replay accepted eleven slabs. The prefix option retains the original activation center and grid.

```text
.915 .92 --prefix-end .919 --width 1/2000 --local-bias-slope 37/20 --tilted-local-box .012 .006 --tied-ratio-cap 18
```

Append these rows after the eight common fixed donor rows.

```text
.2975 .000259 .042
.2775 .000301 .038
.25 .000351 .036
.2175 .000421 .038
.1725 .000523 .036
.105 .000675 .032
```

## [0.919,0.92]

The production replay accepted four slabs.

```text
.919 .92 --width 1/4000 --local-bias-slope 187/100 --tilted-local-box .0105 .005 --tied-ratio-cap 18 --adaptive-donor-contrast
```

Append these rows after the eight common fixed donor rows.

```text
.2975 .000256 .042
.2775 .000297 .038
.25 .000345 .036
.2175 .000411 .038
.1725 .000511 .036
.105 .000663 .032
```

## [0.92,0.925]

The production replay accepted ten slabs with the following tilted rows.

```text
.92 .925 --width 1/2000 --local-bias-slope 15/8 --tilted-local-box .010 .005 --tied-ratio-cap 19
```

```text
.5425 .000027 .060 .042 .020
.475 .000079 .070 .052 .024
.4125 .000150 .080 .058 .028
.35 .000245 .096 .058 .028
.285 .000377 .100 .066 .032
.195 .000620 .100 .066 .034
.05 .000820 .100 .074 .038
```

## [0.925,0.93]

The production replay accepted ten slabs.

```text
.925 .93 --width 1/2000 --local-bias-slope 189/100 --tilted-local-box .0095 .0045 --tied-ratio-cap 20
```

```text
.5525 .000020 .058 .032 .020
.495 .000056 .070 .058 .024
.44 .000108 .084 .060 .026
.3875 .000173 .094 .058 .028
.335 .000256 .098 .060 .030
.275 .000376 .100 .064 .030
.1875 .000608 .100 .070 .034
.05 .000780 .100 .074 .038
```

## [0.93,0.935]

The production replay accepted ten slabs.

```text
.93 .935 --width 1/2000 --local-bias-slope 19/10 --tilted-local-box .0085 .004 --tied-ratio-cap 21
```

```text
.5625 .000013 .036 .034 .020
.515 .000039 .074 .052 .024
.465 .000077 .074 .056 .026
.4175 .000125 .080 .054 .028
.3725 .000183 .096 .056 .030
.325 .000258 .092 .062 .030
.27 .000365 .100 .066 .032
.19 .000566 .100 .066 .034
.05 .000755 .100 .074 .038
```

## [0.935,0.94]

The production replay accepted ten slabs.

```text
.935 .94 --width 1/2000 --local-bias-slope 191/100 --tilted-local-box .0078 .0038 --tied-ratio-cap 22 --adaptive-donor-contrast
```

```text
.5725 .000008 .046 .024 .020
.54 .000022 .062 .034 .024
.4975 .000047 .070 .058 .028
.455 .000080 .080 .048 .028
.415 .000120 .100 .056 .030
.3775 .000165 .098 .060 .030
.3375 .000223 .096 .058 .030
.2925 .000299 .096 .062 .032
.2325 .000425 .100 .068 .032
.135 .000697 .100 .070 .034
```

## [0.94,0.945]

The production replay accepted twenty slabs.

```text
.94 .945 --width 1/4000 --local-bias-slope 48/25 --tilted-local-box .0065 .003 --tied-ratio-cap 23 --adaptive-donor-contrast
```

```text
.58 .000005 .036 .024 .020
.56 .000012 .078 .030 .022
.53 .000025 .074 .040 .024
.495 .000045 .070 .048 .026
.46 .000070 .084 .056 .028
.4275 .000099 .086 .054 .028
.3975 .000130 .098 .056 .028
.3675 .000166 .094 .062 .028
.3375 .000208 .096 .062 .032
.3025 .000263 .100 .066 .032
.255 .000352 .100 .066 .030
.1825 .000520 .100 .068 .034
.0425 .000790 .100 .074 .038
```

## [0.945,0.95]

The production replay accepted twenty slabs.

```text
.945 .95 --width 1/4000 --local-bias-slope 193/100 --tilted-local-box .0048 .0022 --tied-ratio-cap 24 --adaptive-donor-contrast
```

```text
.5875 .000007 .062 .052 .020
.5475 .000020 .066 .036 .026
.505 .000040 .100 .048 .030
.4675 .000064 .092 .060 .028
.435 .000091 .100 .064 .028
.4025 .000121 .096 .056 .030
.3725 .000155 .094 .066 .030
.3425 .000193 .098 .064 .030
.31 .000240 .100 .064 .032
.2675 .000312 .100 .068 .034
.205 .000440 .100 .068 .034
.095 .000744 .100 .074 .036
```

## [0.95,0.955]

The production replay accepted twenty slabs.

```text
.95 .955 --width 1/4000 --local-bias-slope 97/50 --tilted-local-box .0043 .002 --tied-ratio-cap 25 --adaptive-donor-contrast
```

```text
.5975 .000004 .044 .030 .036
.5675 .000012 .078 .048 .032
.53 .000025 .094 .058 .026
.4975 .000041 .082 .066 .028
.4675 .000060 .080 .058 .030
.44 .000081 .086 .064 .028
.415 .000102 .100 .062 .030
.3925 .000124 .096 .060 .030
.37 .000147 .100 .064 .030
.3475 .000175 .100 .064 .030
.3225 .000208 .096 .070 .030
.29 .000255 .100 .064 .034
.2475 .000328 .100 .068 .034
.18 .000469 .100 .070 .034
.05 .000836 .100 .074 .038
```

## [0.955,0.96]

The production replay accepted 24 exact slabs after automatic refinement of the initial quarter-millislab grid. Use 64 reference subdivisions for this strip.

```text
.955 .96 --width 1/4000 --local-bias-slope 39/20 --tilted-local-box .0035 .0017 --tied-ratio-cap 26 --adaptive-donor-contrast --reference-subdivisions 64
```

```text
.605 .000002 .100 .100 .020
.595 .000004 .100 .034 .020
.5725 .000009 .048 .058 .022
.545 .000018 .092 .050 .026
.515 .000030 .090 .058 .028
.4875 .000044 .088 .076 .036
.4625 .000059 .094 .062 .030
.44 .000075 .100 .072 .032
.42 .000091 .098 .062 .032
.4025 .000106 .096 .068 .032
.385 .000122 .100 .068 .032
.37 .000138 .100 .064 .030
.3525 .000158 .098 .064 .032
.3325 .000181 .100 .066 .030
.31 .000211 .100 .072 .032
.2825 .000250 .098 .062 .034
.245 .000311 .100 .068 .034
.185 .000429 .100 .068 .034
.07 .000726 .100 .074 .036
```

## [0.96,0.965]

The replay entry keeps the original reference interval of each proof and adds breakpoints for its accepted subdivisions. It checks the complete sequence below. The explicit breakpoints make the accepted prefix replays independent of rejected trial intervals. [Replay configurations](verify_high_activation_geometric_bridges.py)

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_high_activation_geometric_bridges.py
```

Use `--piece` to replay one of the following parts.

| Part | Verified interval | Accepted slabs |
| --- | --- | ---: |
| `prefix` | \([0.96,0.96475]\) | 20 |
| `tightened` | \([0.96475,0.9649375]\) | 2 |
| `join` | \([0.9649375,0.965]\) | 1 |

The first part uses the affine endpoint comparison. The production verifier uses that same calculation when the original affine bound does not certify a geometric donor region. The last two parts use the updated weak-row budgets and a narrower bias box. Their accepted subintervals meet exactly at \(15439/16000\).

## [0.965,0.966]

The last four configurations of the same replay entry extend the activation interval. The initial two preserve their reference intervals and accepted subdivisions. The rotation bound is enabled for the two final parts. [Replay configurations](verify_high_activation_geometric_bridges.py)

| Part | Verified interval | Accepted slabs |
| --- | --- | ---: |
| `first-tail` | \([0.965,0.965125]\) | 1 |
| `tail-prefix` | \([0.965125,0.965828125]\) | 7 |
| `rotation-head` | \([0.965828125,0.9659140625]\) | 1 |
| `rotation-tail` | \([0.9659140625,0.966]\) | 3 |

### Projected row rotation

Let a donor have efficiency \(p\), projector diagonal \(s\), and sorted normalized off magnitudes \(u\le v\). Put \(r=(s-p)/(1-p)\). The signed normalized Gram row and its ideal projector row have own coordinate one. Their off pairs \(x,y\) satisfy \(\|x\|^2=(1-p)/p\), \(\|y\|^2=(1-s)/s\), and \(x\cdot y=\|y\|^2\). Thus \(y=kx\pm\sqrt{k(1-k)}Jx\) with \(k=p(1-s)/(s(1-p))\) and \(J\) a right-angle rotation. Since \(|y_j|=\sqrt{(1-s)w_j}/s\), if \(r\le p/(1+p)\) both partner null squares satisfy

\[
\sqrt{w_j}\le A\sqrt{1-r}+B\sqrt r,\qquad
A=\frac{pv}{\sqrt{1-p}},\quad B=u\sqrt{\frac{p}{1-p}}.
\]

Under an upper bound \(D\le d\), the weak partner's efficiency deficit is at most \(d-(s-p)\). Consequently

\[
1-p_b\le d+A^2+[B^2-A^2-(1-p)]r+2AB\sqrt{r(1-r)},\qquad 0\le r\le d/(1-p).
\]

The right side increases with \(p,u,v\) at fixed \(r\) by its equivalent squared form. Using their upper endpoints gives a concave enclosure in \(r\). If its derivative is nonnegative at the upper endpoint, its value there bounds the full interval. Otherwise \(d+(A+B\sqrt{r_{\max}})^2\) is an upper bound. A strict bound below \(1-m\) excludes a partner with efficiency at most \(m\). The verifier uses this test on narrow boxes in the tilted donor regions.

In deficit bin \(j\), starting at zero, the earlier comparison multiplies the donor share by \(\epsilon(N-j)/N\). If the rotation test excludes a weak partner at the midpoint deficit, the attained deficit has already paid another \(\epsilon/(2N)\). Multiplying that row's demand by \(1-1/[2(N-j)]\) is valid. The remaining budget used for each donor still bounds the actual unpaid allowance, and the sum of the two certified shares pays that allowance. A row paying the full allowance retains the original bound.

## [0.966,0.967]

The final configuration bisects the three highest weak-row tiers at \(0.5975\), \(0.55875\), and \(0.52375\). The tighter allowance for each upper half reduces the demand on donors near the equilateral efficiency. The replay checks the 19 tiers and their matching projected donor comparisons on eight rational slabs of width \(1/8000\). [Replay configuration](verify_high_activation_geometric_bridges.py)

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_high_activation_geometric_bridges.py --piece split-tail
```

## Production anchors

The following fixed activation intervals each accepted one exact slab. For both anchors use `--row-efficiency --upper-hinge --tilted-local --activation-polynomial --nonnegative-offset --merge-efficiency-donors --asymmetric-donor-bins 3`. Pass the rows as tilted donor rows.

### [0.93999,0.94]

The local Hessian check used 503 boxes.

```text
.93999 .94 --local-bias-slope 37/20 --tilted-local-box .008 .004 --tied-ratio-cap 22
```

```text
.57 .000009 .052 .024 .020
.535 .000024 .048 .048 .024
.495 .000049 .070 .048 .026
.4525 .000082 .078 .048 .028
.4125 .000123 .098 .056 .028
.375 .000168 .096 .058 .030
.335 .000226 .100 .064 .030
.2875 .000309 .100 .066 .032
.2175 .000462 .100 .068 .032
.0925 .000845 .100 .072 .036
```

### [0.94999,0.95]

The local Hessian check used 115 boxes.

```text
.94999 .95 --local-bias-slope 37/20 --tilted-local-box .0045 .002 --tied-ratio-cap 24 --adaptive-donor-contrast
```

```text
.5875 .000007 .062 .052 .020
.545 .000021 .100 .052 .024
.5025 .000042 .096 .048 .028
.465 .000067 .100 .060 .030
.43 .000095 .094 .060 .030
.3975 .000127 .094 .060 .030
.365 .000165 .100 .064 .032
.33 .000210 .100 .062 .032
.2875 .000277 .100 .062 .032
.2275 .000390 .100 .068 .032
.1225 .000658 .100 .072 .034
```

## Near-dense obstruction to independent amplitudes

At \(q=99999/100000\), independent amplitude profiling gives a strictly greater gain than the all-negative symmetric equilateral reference used in the comparison. Use \(t=821/500\), \(h=-39/20000\), and
\[
G=\begin{pmatrix}a&-g&-g\\-g&b&-j\\-g&-j&b\end{pmatrix},\quad
 a=\frac{2(1+h)}{t^2+2},\quad
 g=\frac{t(1+h)}{t^2+2},\quad
 b=\frac{t^2(1+h)}{2(t^2+2)}+\frac{1-h}{2},\quad
 j=\frac{1-h}{2}-\frac{t^2(1+h)}{2(t^2+2)}.
\]
The null vector is \((t,1,1)\), the two positive eigenvalues are \(1-h\) and \(1+h\), and the maximum absolute correlation is below \(5/8\). Use the centered biases \(1683062946268579/2500000000000000\) in row one and \(123168850248883/1000000000000000\) in rows two and three. The checker evaluates the moments exactly on the normalized row shapes of this Gram and proves that the summed independent-amplitude gains exceed three times the equilateral reference gain by more than \(43/2000000000\). This comparison relaxes the amplitude tying across Gram rows. [Exact obstruction verifier](verify_near_dense_relaxation_obstruction.py)

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_near_dense_relaxation_obstruction.py
```

## Preserved verifier modes

The production q=.90 old split-donor replay accepted [0.89999,0.90] in one slab and 203 cleared local Hessian boxes. The production weighted bridge regression accepted the first original slab [0.62501,0.626008], retaining the reference center and grid of the original bridge.

```text
.62501 .63499 --prefix-end .626008 --row-efficiency --nonnegative-offset --weighted-anisotropy --anisotropy-compensation 32997/4000000 --anisotropy-slope=-3/40 --anisotropy-penalty 29/50 --integrated-weighted-local --activation-polynomial --tied-ratio-cap 7 --width 1/1000
```
