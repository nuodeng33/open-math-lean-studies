# MF-25 beyond six products

We use the [catalog's real same-degree Euclidean model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md).
Write $\Delta(m)=m^2-d(m)$. A lower bound on $\Delta$ is an obstruction to approximation. An upper bound on $\Delta$ here comes from exact real evaluation.

## Results under study

* [Pivot losses and the high rows of the Jacobian](PIVOT-GAPS.md) prove $\liminf\Delta(m)/m^{3/2}\ge 1/\sqrt{12}$. This permits arbitrary intermediate degrees, including cancellations far above the target. In particular neither a linear deficit nor an $O(m\log m)$ deficit is possible.
* [Growth and a finite integer sieve](KHAN-SIEVE.md) give $d(m)\le m(m-1)-1$ for every $m\ge10$. The proof from $14$ onward is by hand. [The script](khan_sieve.py) covers $10$ through $13$.
* [Two perturbations and a binary tree](GENERAL-BINARY.md) give $\limsup\Delta(m)\log_2(m)/m^2\le1$. The construction evaluates **every** real polynomial through the stated threshold exactly. [Four finite-field checks](general_binary.py) exercise the Jacobian and the subtraction of the fixed polynomial.

These are classical arguments. Only the stated finite part of the sieve depends on a computation. The growth order of $\Delta$, the exact function $d(m)$ and the separate [six-product decision](../README.md) remain open in this work.

## Checks

Run from this directory with Python 3 and python-flint for the second script. The [saved output](replay.txt) was obtained with assertions enabled.

```sh
python -B khan_sieve.py
python -B general_binary.py
```

The arguments build on [Hernandez's asymptotic construction](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/hernandez-mf25-2026-12-01/SOLUTION.md)
and [Khan's obstruction](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/467).
The [replay of Khan's fixed revision](KHAN-REPLAY.md) checks the cited work. None of the new bounds above is covered by that Lean replay.
