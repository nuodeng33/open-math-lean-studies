# MAIS-O4 planar frontiers and critical coherence

Let \(q=1-S\) and \(v=q/3-q^2/4\). The planar packing caps for three, four and five nonzero columns are \(1/2\), \(1/\sqrt2\) and \(\cos(\pi/5)\). The [original problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md) asks for the capped loss, its analytic regularity, and the smallest cap attaining the unrestricted loss.

## All-parameter scalar answers

The [finite root formula](FINITE-ROOT-FORMULA.md) determines the loss at arbitrary caps and the first cap attaining the unrestricted loss by explicit polynomial coefficient signs and ordered univariate roots. It covers the two requested planar dimensions and general \(m>n\ge2\). The [fixed-sparsity obstruction](FIXED-SPARSITY-NONANALYTIC-ENDPOINT.md) disproves the closed-piece extension in part (2). The [first packing jump](SIMPLEX-JUMPS.md) shows discontinuity in every admissible dimension and sparsity. See the [independent proof checks and computation scope](ROOT-FORMULA-REVIEW.md). This is a candidate solution in the exact root sense. The coefficient table is large. Concrete regimes with more explicit formulas are recorded below.

Two other formulas give the same quantities by convergent series. The [planar expansion](UNIFORM-PLANAR-SERIES.md) has a uniform quadratic resolution bound through the packing jumps. The [critical-cap expansion](CRITICAL-CAP-SERIES.md) gives increasing finite lower bounds in all dimensions. The [optimizer and phase-cell construction](OPTIMIZER-AND-PHASE-CELLS.md) recovers an actual minimizing encoder, support and saturation labels, also at ties.

## Planar frontiers

The [finite stationary-value selector](PLANAR-STATIONARY-FRONTIER.md) gives an exact root rule for \(P_{3,2,S}(c)\) and \(P_{5,2,S}(c)\) at algebraic inputs, and a uniform semialgebraic graph construction at arbitrary real inputs. Ordered projective gaps give the coherence constraints. Fixing the saturated gaps eliminates one free gap rationally and makes each cap face a regular parameter domain.

| Regime | Proved result |
| --- | --- |
| All sparsities at the first cap | [Exact equilateral minimum at \(c=1/2\)](RECIPROCAL-Q-SLABS.md). Below it at most two columns are stored and the loss is \((m-2)v\). |
| Sufficiently high sparsity, all caps | [Three-feature frontier](UNIFORM-THREE-FEATURE-FRONTIER.md) and [five-feature frontier](HIGH-SPARSITY-FIVE-FEATURE-FRONTIER.md). The five-feature proof joins the saturated four-line branch to the interior branch and then reaches the pentagon cap and its plateau. |
| \(0.600\le q\le0.967\), all three-feature caps | [Global equilateral plateau](ROW-EFFICIENCY-FRONTIER.md) above the first packing cap, with \(c^*=1/2\). The [combined correction](COMBINED-ROW-EFFICIENCY.md) covers the lower end. |
| \(0.979\le q\le0.980\) and \(0.989999\le q\le0.990001\), all three-feature caps | [Projected three-row comparison](TIED-PROJECTOR-SLAB-Q979.md) and [tied global equilateral optima](TIED-ACTIVATION-Q98.md), with \(c^*=1/2\). |
| \(0.967\le q\le1\), near the rank-two equilateral projector | [Scalar comparison](TIED-SCALAR-NEAR.md) for every orientation and bias when \(\max w_i\le0.35\) and \(D\le0.003\). The exterior needs a separate bound. |
| \(0.72\le q\le0.785\) at the four-line cap | [Exact five-feature plateau](SECOND-CAP-ROW-REDUCTION.md) across \(1/\sqrt2\). |
| \(0<q\le0.173\) at the five-line cap | [Strict third packing jump](ATTAINMENT-AND-PLANAR-JUMPS.md#an-explicit-third-packing-jump-through-q0173), with all five projective lines equally spaced at the cap. |
| \(0<q\le0.087\) at the five-line cap | [Regular pentagon directions in every optimum](PENTAGON-ORIENTATION.md). The line lengths and biases are further classified in the sufficiently high-sparsity regime. |
| \(0<q\le0.158\), \(m\ge5\) | [At least five columns in every unrestricted optimum](ATTAINMENT-AND-PLANAR-JUMPS.md#unrestricted-support-of-at-least-five-columns), giving \(c^*\ge\cos(\pi/5)\). |
| \(0<q\le0.02\), \(m\ge6\) | [Strict six-line critical-cap bounds](SIX-LINE-CRITICAL-CAP.md), giving \(c^*>0.867\), or \(c^*>0.875\) for \(q\le0.009\), and at least six stored columns in every unrestricted optimum. |
| \(0\le S\le10^{-8}\) at the five-line cap | [Left continuity and four-feature reduction](DENSE-PENTAGON-FOURIER-LOCALIZATION.md), with \(P_5=P_4+v\) for \(\cos(\pi/5)\le c\le\cos(\pi/5)+10^{-11}\). |
| \(0\le S\le10^{-11}\), \(m\ge5\) | [Explicit critical-cap lower bound](DENSE-FIVE-SUPPORT-ONSET.md#4-a-uniform-five-column-gain-at-caps-9991000-and-1), giving \(c^*>\cos(\pi/5)+10^{-11}\). |
| Five-feature support onset for \(0\le S\le10^{-11}\) | [All five features are necessary at the unrestricted optimum](DENSE-FIVE-SUPPORT-ONSET.md). The first strict five-column advantage begins in \([\cos(\pi/5)+10^{-11},0.999)\), with algebraic onset for algebraic \(S\). |
| Dense four-line cap | [Exact dense optimizer](DENSE-FOUR-LINE-CAP.md) and [analytic right-hand switches](DENSE-FOUR-LINE-RIGHT.md). |

The [planar jump classification](PLANAR-CONTINUITY-AND-SWITCH.md) restricts jumps to packing caps and proves coexistence of two distinct optimizers at the end of every strict equilateral plateau. The [balanced-pair crossing](THREE-FEATURE-SPARSE-FIRST-CAP-SEPARATION.md) verifies that a strict plateau end occurs whenever \(q<q_{\rm pair}\), with \(q_{\rm pair}\in(.5218,.5219)\). The [first departure from the balanced pair](THREE-FEATURE-SPARSE-FIRST-CAP-SEPARATION.md#a-separated-first-departure-from-the-balanced-pair) occurs at an algebraic activation in \((1/200,q_{\rm pair}]\) with two distinct global optimizers. The [fixed-sparsity endpoint expansion](FIXED-SPARSITY-NONANALYTIC-ENDPOINT.md) disproves part (2) via a nonzero \((1-c)^{3/2}\) term as \(c\) tends to one. The [general endpoint estimate](ENDPOINT-LINEAR-ORDER.md#linear-endpoint-bound-at-arbitrary-sparsity) gives a finite left derivative at one for every sparsity and width at least two.

## Critical coherence

The [full-rank and stationary-root proof](STATIONARY-CRITICAL-CAP.md) gives an exact constructive rule for \(c^*(m,n,S)\). In the one-excess case, a single dependent block and exact orthogonal singletons suffice. The corank-one stress identity requires every internal correlation of the unrestricted dependent block to be nonzero. The dense four-column trial forces at least four features in the block when \(n\ge3\) and \(0\le S\le1/16000\). The [larger simplex comparisons](STATIONARY-CRITICAL-CAP.md#larger-circuit-lower-bounds) force at least five for \(n\ge4\) and at least six for \(n\ge5\) throughout \(0\le S\le1/80000\), and at least seven for \(n\ge6\) throughout \(0\le S\le1/300000\).

For sufficiently high sparsity, the [orthogonal block theorem](HIGH-SPARSITY-CRITICAL-CAP.md) gives \(c^*=1\) for each fixed \(n<m\le2n\). For three planar features, the [explicit sparse comparison](EXPLICIT-THREE-FEATURE-CRITICAL-CAP.md#6-extension-through-activation-0005) gives this conclusion through \(q=1/200\), with the balanced-pair loss at \(c=1\) and a strict gap below that cap. The exact planar equilateral regimes give \(c^*(3,2,S)=1/2\). The new sign table replaces the residual multivariate feasibility computations of the stationary selectors. Explicit phase evaluations outside the regimes above remain part of the research.

For every one-excess architecture \(m=n+1\ge3\), the [explicit block comparison](EXPLICIT-ONE-EXCESS-CRITICAL-CAP.md#extension-to-the-larger-activation-interval) gives the exact balanced-pair loss and \(c^*=1\) for \(q\le1/(2000m^2)\).

The [separated balanced-pair departure](THREE-FEATURE-SPARSE-FIRST-CAP-SEPARATION.md#extension-to-arbitrary-width-with-one-excess-feature) gives an algebraic activation with distinct unrestricted co-optimizers for every one-excess width. The departure activations are nonincreasing with width. The [tied-amplitude collinearity exclusion](ONE-EXCESS-ANGULAR-INSTABILITY.md#quantitative-exclusion-from-activation-052495-through-0615) gives \(c^*<1-1/100000\) on \(q\in[0.52495,0.615]\) in all these dimensions.

The [local stability threshold](ONE-EXCESS-ANGULAR-INSTABILITY.md#exact-loss-of-local-stability-of-the-antipodal-branch) of the padded antipodal pair lies in \((0.5511,0.5512)\) in every one-excess width. A cubic descent at the threshold resolves the degenerate angular quadratic.

For \(m=n+1\ge3\) and \(q\in[0.605,0.69999]\), the [uniform collinearity separation](DENSE-CRITICAL-CAP.md#uniform-explicit-subunit-cap-on-the-middle-plateau) gives \(c^*<1-1/25000\). Together with the [dense continuation](DENSE-CRITICAL-CAP.md#dense-continuation-of-the-subunit-bound) and the tied-amplitude comparison, this gives \(c^*<1-1/125000\) throughout \(q\in[0.52495,1]\).

## Verification entry points

Run these from the repository root with Python and SymPy, or Node.js for the interval cover.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_finite_root_formula.py
python -B NeuralNetworkResearch/MAIS-O4/verify_uniform_planar_series.py
python -B NeuralNetworkResearch/MAIS-O4/verify_stationary_gram.py
python -B NeuralNetworkResearch/MAIS-O4/verify_dense_circuit.py
python -B NeuralNetworkResearch/MAIS-O4/verify_planar_stationary_frontier.py
python -B NeuralNetworkResearch/MAIS-O4/verify_extended_sparse_three_cap.py
python -B NeuralNetworkResearch/MAIS-O4/verify_one_excess_sparse_cap.py
python -B NeuralNetworkResearch/MAIS-O4/verify_one_excess_subunit_cap.py
python -B NeuralNetworkResearch/MAIS-O4/verify_first_cap_pair_crossing.py
python -B NeuralNetworkResearch/MAIS-O4/verify_early_collinear_exclusion.py
python -B NeuralNetworkResearch/MAIS-O4/verify_dense_collinear_bridge.py
python -B NeuralNetworkResearch/MAIS-O4/verify_balanced_pair_angular_threshold.py
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py capped-combined-lower --width 1/2000 --jobs 5
python -B NeuralNetworkResearch/MAIS-O4/verify_tied_three_feature_anchor.py --activation 0.979-0.98
python -B NeuralNetworkResearch/MAIS-O4/verify_tied_three_feature_anchor.py
python -B NeuralNetworkResearch/MAIS-O4/verify_tied_three_feature_anchor.py --activation 0.99
node NeuralNetworkResearch/MAIS-O4/verify_tied_three_feature_scalar.cjs
node NeuralNetworkResearch/MAIS-O4/verify_dense_pentagon_fourier.cjs
node NeuralNetworkResearch/MAIS-O4/verify_dense_pentagon_cap.cjs --five-nuisance-envelope
python -B NeuralNetworkResearch/MAIS-O4/verify_dense_five_critical_cap_ratios.py
node NeuralNetworkResearch/MAIS-O4/verify_dense_five_critical_cap.cjs
node NeuralNetworkResearch/MAIS-O4/verify_dense_five_critical_cap.cjs --quantitative
node NeuralNetworkResearch/MAIS-O4/verify_dense_five_support_onset.cjs
node NeuralNetworkResearch/MAIS-O4/verify_dense_five_support_onset.cjs --finite-cap
node NeuralNetworkResearch/MAIS-O4/verify_dense_acute_pair_obstruction.cjs
~~~

The theorem pages give the full replay for each activation cover, including the higher-activation tier tables for [0.88 to 0.90](ROW-EFFICIENCY-Q88-Q90.md), [0.90 to 0.91](ROW-EFFICIENCY-Q90-Q91.md), and [0.91 to 0.965](ROW-EFFICIENCY-Q91-Q935.md). The [Lean index](../Formal/README.md#o4-packing-and-row-efficiency) identifies the verified rank, stress, sparse-input transfer, and row-deficit lemmas.
