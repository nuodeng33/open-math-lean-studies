# MAIS O49 three-column population witness

[MAISExtraStorage.lean](MAISExtraStorage.lean) formalizes the biased triple in [Three on one axis](../MAIS-O49/THREE-ON-ONE-AXIS.md). The hidden axis is linear, the decoder is tied, and the output bias is free. Its squared error is integrated against the same finite product law used in [MAISAlignmentFrontier.lean](MAISAlignmentFrontier.lean). Each input coordinate has law $(1-q)\delta_0+q\,\operatorname{Unif}[0,1]$.

## Integrated trial and support

- **Trial.** The weights are $(12/13,5/13,-1)$ and the biases are $(-35/676,0,0)$. The proof expands the product integral into the atom, three singleton components, three double components, and the triple component. It bounds the singleton risk sum by $1/3-\gamma$, where $\gamma=(35/169)^2/8$, and bounds the joint-activation risk pointwise by $4$ on the cube. The theorem `trial_risk_bound` bounds the actual population risk by $q(1/3-\gamma)+12q^2$.
- **Scalar support.** The theorem `dropped_column_lower` gives the variance floor $q/3-q^2/4$ for any tied one-axis three-feature dictionary with a zero weight, with arbitrary biases. The theorem `dropped_column_gap` gives the gap $q\gamma-(49/4)q^2$. Throughout $0<q<\gamma/(49/4)$, every dictionary with risk at most the trial risk has all three weights nonzero. The population infimum is strictly below the variance floor throughout that interval. At $q=1/10000$ the certified gap is $4725511/11424400000000$.
- **General support reduction.** For an arbitrary tied matrix, `tied_zero_columns_lower` establishes the sum of the zero-column variance floors. Below the strict $(m-2n)$-variance threshold, `support_count_of_risk_lt_floor` forces at least $2n+1$ stored columns, `axis_with_three_columns` forces one hidden axis to carry at least three columns, and `all_columns_of_risk_lt_variance` forces full support when $m=2n+1$.

## Scope

The general support reduction takes the indicated risk threshold as a hypothesis. The formal trial proves the threshold for $(m,n)=(3,1)$. The manuscript supplies the larger block trials, attainment, and the sign-class argument that gives the exact block pattern and value decomposition at $m=2n+1$.

[Standalone Lean verification log](verification-extra-storage.txt)

