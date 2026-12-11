# A six-line critical-cap bound at high sparsity

For every planar architecture with \(m\ge6\), every unrestricted optimum has at least six stored columns for \(0<q=1-S\le1/50\). The critical cap satisfies the following bounds.

| Activation interval | Critical cap |
| --- | --- |
| \(0<q\le 1/50\) | \(c^*>867/1000>\cos(\pi/6)\) |
| \(0<q\le 9/1000\) | \(c^*>7/8\) |

At either cap \(c_0\), neighboring projective lines have angular gaps at least \(\alpha=\arccos c_0>\pi/6-\delta>\pi/7\), for \(\delta=1/500\) at \(867/1000\) and \(\delta=19/1000\) at \(7/8\). Thus at most six columns can be stored. When six are stored, every gap is at most \(\pi-5\alpha\), and every sum of two successive gaps is at most \(\pi-4\alpha\). Rational trigonometric bounds give the lower normalized correlations in the table. [Exact support verifier](exact_support_loss.py)

| Cap | Adjacent lines | Lines at cyclic distance two |
| --- | ---: | ---: |
| \(867/1000\) | \(0.860\) | \(0.493\) |
| \(7/8\) | \(0.814\) | \(0.432\) |

Choose consecutive representatives with increasing angles in a half-turn and let \(s_i\) be the stored sign relative to its representative. A half-turn changes the representative's sign, so \(s_{i+6}=-s_i\). The product of adjacent correlation signs is \(\prod_{i=0}^5s_is_{i+1}=-1\). There are one, three, or five positive adjacent edges. The sign of a distance-two correlation is the product of the two adjacent signs, since their two-gap angle is acute.

If at least three adjacent edges are positive, retain any three. If there is only one, retain it together with the four positive distance-two edges. In this case the distance-two edges give two paths on three vertices, and the adjacent edge joins two endpoints. In both cases the retained degrees \(d_i\) satisfy \(d_i\le2\) and \(\sum_i d_i^2\le18\).

## Lower bounds for six stored columns

For a graph with three selected adjacent edges, assign to each edge both leakage losses and half of the own singleton loss at each endpoint. With nonpositive bias, the assigned cost in a row with ratio \(u\) is at least \((1/3-I_2(u))/2\), where \(I_2\) is the decreasing profile with doubled leakage. On an edge of normalized correlation at least \(\rho\), the two ratios multiply to at least \(\rho^2\). If the larger lies in \([l,h]\), use \(l\) and \(\rho^2/h\) in the cost bound. Each selected edge costs at least \(153/1000\) at the first cap and \(14/100\) at the second. [Two-leakage profile](EXACT-FIVE-LINE-CAP.md#1-limiting-reduction-and-the-signs-of-the-frame)

Lowering a positive bias \(\delta_i=(b_i)_+\) to zero can increase its own singleton loss by at most \(\delta_i\) and decreases the partner leakage. The assigned loss comparison therefore costs at most \(d_i\delta_i/2\) in singleton units. The empty-input penalty is \(S^6\sum_i\delta_i^2\). Completing squares gives the six stored rows a full loss of at least
\[
3E_{\rm edge}\,qS^5-\frac98 q^2S^4,
\]
where \(E_{\rm edge}\) is the edge floor for the relevant cap.

For the path with one positive adjacent edge, retain each row's own singleton and the event in which only its positive path partners can be active. In units of \(qS^5\), the row bound is the positive-partner formula with weight \(S^{1-d_i}/q\). It handles both signs of the bias. Along an edge of consecutive path vertices use \(s=r_{\rm next}/(r_{\rm current}+r_{\rm next})\), where \(r\) is column length. On each of 128 intervals for \(s\), lower-bound the two directed ratios from the endpoints. For a fixed bin of the last processed edge, retain the largest cumulative row gain among the bins of the previous edge. An internal row depends on those two bins alone. Adding the final row bounds the sum of gains over all paths of bins and gives loss floors of \(0.4178qS^5\) and \(0.3475qS^5\) at the respective caps. [Row formula](PENTAGON-ORIENTATION.md#a-bound-using-the-positive-partners-of-each-row) · [Path replay](verify_six_line_path.cjs)

## Comparison with a six-column trial

Subtract the common inactive-row contribution \((m-6)v\), with \(v=q/3-q^2/4\). At most four stored columns leave at least \(2v\). For exactly five, the global pentagon singleton bound gives leading conditional cost above \(79/1000\) at nonpositive biases. Using the empty-input penalty to allow arbitrary biases gives a lower bound of \(v+(79/1000)qS^4-(5/4)q^2S^3\). [Global pentagon singleton minimum](GLOBAL-PENTAGON-PLATEAU.md#2-global-singleton-lower-bound)

Take six directions spaced by \(\pi/3\), common squared length \(43/25\), and bias \(-(43/25)(7/20)\). The conditional cube formula evaluates its loss as a rational polynomial. Bernstein coefficients certify that it beats the two six-row floors and the two smaller-support floors on the respective activation intervals. This excludes every fit at cap \(c_0\) and every fit with at most five stored columns from the unrestricted optimum. Attainment of the critical cap gives the strict inequalities. [Exact support verifier](exact_support_loss.py) · [Critical-cap attainment](STATIONARY-CRITICAL-CAP.md)

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_pentagon_angular_tangent.py
node NeuralNetworkResearch/MAIS-O4/verify_six_line_path.cjs
python -B NeuralNetworkResearch/MAIS-O4/exact_support_loss.py
~~~
