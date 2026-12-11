# MAIS-O4 planar frontiers and critical coherence

Let \(q=1-S\) and \(v=q/3-q^2/4\). The planar packing caps for three, four and five nonzero columns are \(1/2\), \(1/\sqrt2\) and \(\cos(\pi/5)\). The [original problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md) asks for the capped loss, its analytic regularity, and the smallest cap attaining the unrestricted loss.

## Planar frontiers

The [finite stationary-value selector](PLANAR-STATIONARY-FRONTIER.md) gives an exact root rule for \(P_{3,2,S}(c)\) and \(P_{5,2,S}(c)\) at algebraic inputs, and a uniform semialgebraic graph construction at arbitrary real inputs. Ordered projective gaps give the coherence constraints. Fixing the saturated gaps eliminates one free gap rationally and makes each cap face a regular parameter domain.

| Regime | Proved result |
| --- | --- |
| All sparsities at the first cap | [Exact equilateral minimum at \(c=1/2\)](RECIPROCAL-Q-SLABS.md). Below it at most two columns are stored and the loss is \((m-2)v\). |
| Sufficiently high sparsity, all caps | [Three-feature frontier](UNIFORM-THREE-FEATURE-FRONTIER.md) and [five-feature frontier](HIGH-SPARSITY-FIVE-FEATURE-FRONTIER.md). The five-feature proof joins the saturated four-line branch to the interior branch and then reaches the pentagon cap and its plateau. |
| \(0.69999\le q\le0.94\), all three-feature caps | [Global equilateral plateau](ROW-EFFICIENCY-FRONTIER.md) above the first packing cap. The weighted comparison also [certifies lower activation intervals](THREE-FEATURE-ANISOTROPY-COMPENSATION.md). |
| \(0.62499\le q\le0.67624\), all three-feature caps | [Continuous equilateral plateau with moving reference](THREE-FEATURE-ANISOTROPY-COMPENSATION.md#continuous-extension-through-activation-067624) and \(c^*=1/2\). |
| \(0.72\le q\le0.785\) at the four-line cap | [Exact five-feature plateau](SECOND-CAP-ROW-REDUCTION.md) across \(1/\sqrt2\). |
| \(0\le S\le10^{-8}\) at the five-line cap | [Left continuity and four-feature reduction](DENSE-PENTAGON-FOURIER-LOCALIZATION.md), with \(P_5=P_4+v\) at the cap and on a short right interval. |
| Dense limit, \(m\ge5\) | [Critical coherence strictly above the five-line cap](DENSE-FIVE-CRITICAL-CAP.md), with a strict loss decrease when adding a fifth column at every dense four-feature optimizer of cap \(\cos(\pi/5)\). |
| Dense four-line cap | [Exact dense optimizer](DENSE-FOUR-LINE-CAP.md) and [analytic right-hand switches](DENSE-FOUR-LINE-RIGHT.md). |

The [planar jump classification](PLANAR-CONTINUITY-AND-SWITCH.md) restricts jumps to packing caps. The [fixed-sparsity endpoint expansion](FIXED-SPARSITY-NONANALYTIC-ENDPOINT.md) disproves part (2) via a nonzero \((1-c)^{3/2}\) term as \(c\) tends to one.

## Critical coherence

The [full-rank and stationary-root proof](STATIONARY-CRITICAL-CAP.md) gives an exact constructive rule for \(c^*(m,n,S)\). In the one-excess case, a single dependent block and exact orthogonal singletons suffice. The corank-one stress identity requires every internal correlation of the unrestricted dependent block to be nonzero. The dense four-column trial forces that block to contain at least four features when \(n\ge3\) and \(0<S\le1/40000\).

For sufficiently high sparsity, the [orthogonal block theorem](HIGH-SPARSITY-CRITICAL-CAP.md) gives \(c^*=1\) for each fixed \(n<m\le2n\). For three planar features, the [explicit sparse comparison](EXPLICIT-THREE-FEATURE-CRITICAL-CAP.md#6-extension-through-activation-0005) gives this conclusion through \(q=1/200\), with the balanced-pair loss at \(c=1\) and a strict gap below that cap. The exact planar equilateral regimes give \(c^*(3,2,S)=1/2\). The general selectors determine values by finite root and feasibility computations. Explicit phase evaluations outside the regimes above remain part of the research.

For every one-excess architecture \(m=n+1\ge3\), the [explicit block comparison](EXPLICIT-ONE-EXCESS-CRITICAL-CAP.md#extension-to-the-larger-activation-interval) gives the exact balanced-pair loss and \(c^*=1\) for \(q\le1/(2000m^2)\).

## Verification entry points

Run these from the repository root with Python and SymPy, or Node.js for the interval cover.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_stationary_gram.py
python -B NeuralNetworkResearch/MAIS-O4/verify_dense_circuit.py
python -B NeuralNetworkResearch/MAIS-O4/verify_planar_stationary_frontier.py
python -B NeuralNetworkResearch/MAIS-O4/verify_extended_sparse_three_cap.py
python -B NeuralNetworkResearch/MAIS-O4/verify_one_excess_sparse_cap.py
node NeuralNetworkResearch/MAIS-O4/verify_dense_pentagon_fourier.cjs
python -B NeuralNetworkResearch/MAIS-O4/verify_dense_five_critical_cap_ratios.py
node NeuralNetworkResearch/MAIS-O4/verify_dense_five_critical_cap.cjs
~~~

The theorem pages give the full replay for each activation cover, including the higher-activation tier tables for [0.88 to 0.90](ROW-EFFICIENCY-Q88-Q90.md), [0.90 to 0.91](ROW-EFFICIENCY-Q90-Q91.md), and [0.91 to 0.94](ROW-EFFICIENCY-Q91-Q935.md). The [Lean index](../Formal/README.md#o4-packing-and-row-efficiency) identifies the verified rank, stress, sparse-input transfer, and row-deficit lemmas.
