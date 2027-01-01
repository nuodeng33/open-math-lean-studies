# Antipodal dictionary recovery and interference-penalty transfer

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) · [O45 preprint](https://doi.org/10.5281/zenodo.25077103) · [Original Lean sources](https://github.com/nuodeng33/open-math-lean-studies/tree/942a443e9148528cafe9153993db879b139eb929/NeuralNetworkResearch/Formal)

When must every optimal dictionary recover the prescribed directions? The first theorem gives a finite decision procedure for a planar source. The second gives a fixed example in which changing the training penalty changes what can be guaranteed about **every** optimal interpreter. The [MAIS discussion](https://github.com/Math-for-AI-Safety/MAIS/issues/62#issuecomment-7606462849) supplies problem context. The two results selected in [comparator.o45.json](comparator.o45.json) are from the preprint linked above. Later extensions are outside this selection.

## 1. A decision for four signed axes

[Statement](statement/O45PalomarChallenge.lean#L960) · [Proof of `MAIS.O45GainGraph.paper_antipodalRecovery_decide`](proof/O45NormalizedDecision.lean#L10)

Fix a dictionary width $d\ge 4$, sparsity $0<S<1$, coding penalty $\tau>0$ and cosine tolerance $\varepsilon<1$. There is no additional lower bound on $\varepsilon$.

Each of four independent features is zero with probability $S$ and otherwise uniform on $[0,1]$. Their signed coordinate directions give the planar observation $h=(X_1-X_2,X_3-X_4)$. Lean uses the [distribution of each difference](statement/O45PalomarChallenge.lean#L115), derived from the [two independent features](proof/MAISPlanarCoding.lean#L140).

A dictionary $D$ has $d$ planar columns, each of Euclidean norm at most one. For a fixed observation $h$, take the supremum over codes $z\ge 0$ of

$$
2\langle h,Dz\rangle-\|Dz\|_2^2-2\tau\sum_i z_i.
$$

The [population gain](statement/O45PalomarChallenge.lean#L137) is the expectation of this supremum. A global optimum maximizes it over all admissible dictionaries. [A maximizer exists](proof/MAISO45OptimalDictionaries.lean#L182).

For each such $d$, the test branches on signs of rational-coefficient polynomials in $(S,\tau,\varepsilon)$. It returns **true if and only if every globally optimal admissible dictionary admits an injective match from the four signed axes** $e_1,-e_1,e_2,-e_2$ **to nonzero columns**. For each axis $a$, the assigned column must satisfy

$$
\frac{\langle a,D_{f(a)}\rangle}{\|D_{f(a)}\|_2}\ge 1-\varepsilon.
$$

The [matching](statement/O45PalomarChallenge.lean#L98) can depend on the dictionary. Its four indices must be distinct. One nonrecovering optimum makes the answer false.

For $0<\tau<\sqrt{2}$, every optimal dictionary has [distinct unit columns](proof/MAISO45OptimalDictionaries.lean#L738), so the normalized test reduces to dot products. At $\tau\ge\sqrt{2}$, the [zero dictionary is optimal](proof/MAISO45.lean#L813) and cannot match any axis. The test therefore returns false, including at equality. The proof builds a [gain graph](proof/MAISO45GainGraph.lean#L156) by vertical slicing, compares attainable and obstructed gains, and eliminates real quantifiers using polynomial signs. It establishes correctness of the finite test without a running-time guarantee.

## 2. A fixed change in the recovery guarantee

[Statement](statement/O45PalomarChallenge.lean#L941) · [Proof of `MAIS.O45Transfer.paper_transfer_witness`](proof/MAISO45Transfer.lean#L1355)

**Training.** Use two independent sparse-uniform inputs $X=(X_1,X_2)$ with inactive mass $S=1/100$ each, equal feature importance $I=1$ and one hidden coordinate. Vary both tied weights $w=(w_1,w_2)$ and both biases $b=(b_1,b_2)$ over all real values. Compare the two training penalties $\lambda=1$ and $\lambda=0$. In each case [the training objective](statement/O45PalomarChallenge.lean#L896) has a global minimum. With ReLU acting coordinatewise, the objective is

$$
\mathbb E\,\|\operatorname{ReLU}(w(w^\top X)+b)-X\|_2^2+2\lambda(w_1w_2)^2.
$$

**Interpretation.** For each trained minimizer, hold the weights fixed. The observation is the scalar $h=w_1 X_1+w_2 X_2$. Optimize a [three-column scalar dictionary](statement/O45PalomarChallenge.lean#L923) with $|D_i|\le 1$ using the scalar version of the population gain above. Both training cases use the same interpreter coding penalty $\tau=19/20$, so the coefficient of the sum of the nonnegative codes is $2\tau=19/10$. The cosine tolerance is $\varepsilon=1/4$. [Recovery](statement/O45PalomarChallenge.lean#L102) assigns each nonzero weight index to a distinct nonzero interpreter column with cosine at least $3/4$. For scalars this requires the same sign.

- **Training penalty 1.** For every global training minimizer an optimal interpreter exists, and every optimal interpreter recovers. Each trained minimizer has [exactly one nonzero weight](proof/MAISO45Transfer.lean#L231), of absolute value one.
- **Training penalty 0.** For every global training minimizer there exists an optimal interpreter that fails to recover. [Both trained weights are nonzero](proof/MAISO45Transfer.lean#L386). The [witness dictionary](proof/MAISO45Transfer.lean#L1343) has a single nonzero column, so it cannot supply the two distinct indices. This conclusion requires only one failing optimum per training minimizer.

These quantifiers apply to this fixed two-feature, one-hidden-coordinate, three-column example.

## Formalization and licenses

[The independent Challenge](statement/O45PalomarChallenge.lean) imports only Mathlib and has two theorem placeholders. [The Solution](proof/O45PalomarSolution.lean) imports the proof modules independently. They use a [shared definition core](proof/O45StatementCore.lean) to preserve the definitions in the two environments. The [cosine lemmas](proof/O45CosineBridge.lean) justify the normalized matching predicates.

The original local checks used Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. All 33 proof modules passed strict compilation and individual kernel replay. The full exports passed `Lake.Check.compareAt` and `Lake.Check.checkAxioms` with the three standard axioms listed in the comparison configuration. See [formalization.yaml](formalization.yaml) for provenance and verification details.

The Lean sources are released under [Apache-2.0](LICENSE). The article retains CC BY 4.0. See [LICENSE-SCOPE.md](LICENSE-SCOPE.md).
