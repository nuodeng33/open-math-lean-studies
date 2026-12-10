# Both-sided coupling can have two rank-three input blocks

There is an exact single-frequency fit at order five and width nine with four neurons in each nonzero orbit and one constant neuron, both output spans coupled, and both input block ranks equal to three. Its Jacobian rank is $105$. The normalized example below lies inside the prescribed norm ball. This establishes that input rank four cannot be assumed in either orbit. The rank calculation pertains to this individual fit.

## Parameters

Write $C_k(t)=\cos(2\pi kt/5)$ and $S_k(t)=\sin(2\pi kt/5)$, using the same symbols in each input and output coordinate. Put $X_1=C_1+S_1$ and $X_2=-C_2+S_2$. Each row specifies left and right nonconstant parts, the sum $d$ of their two constant parts, and the output column. Split $d$ evenly between the lookup tables.

| Orbit | Left | Right | $d$ | Output column |
| --- | --- | --- | ---: | --- |
| 1 | $C_1$ | $C_1$ | $0$ | $(C_1-S_1)/5$ |
| 1 | $S_1$ | $-S_1$ | $0$ | $(C_1+S_1)/5$ |
| 1 | $X_1$ | $X_1$ | $1/2$ | $(S_1+S_2)/10$ |
| 1 | $X_1$ | $X_1$ | $-1/2$ | $(S_1-S_2)/10$ |
| 2 | $S_2$ | $S_2$ | $0$ | $(-C_2+S_2)/5$ |
| 2 | $-C_2$ | $C_2$ | $0$ | $(-C_2-S_2)/5$ |
| 2 | $X_2$ | $X_2$ | $1/2$ | $(-S_2-S_1)/10$ |
| 2 | $X_2$ | $X_2$ | $-1/2$ | $(-S_2+S_1)/10$ |

The ninth preactivation is one. Its output column is the constant target column $1/5$ minus the total constant contribution of the eight other neurons.

In each orbit the two rows with equal nonconstant preactivation shapes differ in their constants and both are active. The two distinct shapes of the other rows together with this repeated shape span exactly three directions. The spans of the output columns are $E_1\oplus\mathbb R S_2$ and $E_2\oplus\mathbb R S_1$, respectively, where $E_k=\operatorname{span}(C_k,S_k)$.

## Exactness and verification

Expanding the squared preactivations gives the canonical two frequency blocks on the mixed input Fourier coordinates. For the pure terms, the doubled harmonic from orbit $1$ is $X_2 S_1/5$ on each input side. The doubled harmonic from orbit $2$ is $-X_1 S_2/5$, using the alias $2\cdot 2=-1$ modulo five. The differences of the two shifted squares supply precisely the opposing sign via
$$
(\ell+1/2)^2-(\ell-1/2)^2=2\ell .
$$
All remaining constant terms are compensated by the ninth neuron.

For the norm calculation, divide the two lookup tables of each repeated-shape neuron by $\sqrt2$ and multiply its output column by two. This gauge change preserves the exact fit and the Jacobian rank. The normalized squared input and output norms, including the constant neuron, are $175/4$ and $289/80$, respectively. Their sum is $3789/80<451/10+13<R_5^2$, since the canonical squared norm is $451/10>36$.

The [exact checker](verify_double_coupled_rank_three.py) verifies the target in complex Fourier coordinates, both orbit input, mixed and output ranks, the full Jacobian rank, and the norm comparison. Run it with

    python -B NeuralNetworkResearch/MAIS-O6/verify_double_coupled_rank_three.py

The computation uses the [rational Fourier replay](verify_single_frequency_rank_counterexample.py). All ranks are computed over $\mathbb Q(i)$ with no numerical thresholds.
