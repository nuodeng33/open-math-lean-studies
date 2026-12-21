# MF-25 beyond six products

We use the [catalog's real same-degree Euclidean model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md).
Write $\Delta(m)=m^2-d(m)$. A lower bound on $\Delta$ is an obstruction to approximation. An upper bound on $\Delta$ here comes from exact real evaluation.

## Leading term of the deficit

[中文证明导读](GUIDE.zh.md) · [Degree counting](ENERGY.md) · [Concentration estimate](SHIFT-DISPERSION.md) · [Specialization and the final bound](PROB-PACK.md) · [Exact construction](GENERAL-TAPERED.md)

$$
 \lim_{m\to\infty}\frac{\Delta(m)\log_2 m}{m^2}=1,\qquad
 d(m)=m^2-(1+o(1))\frac{m^2}{\log_2 m}.
$$

The argument allows arbitrary intermediate degrees and cancellations. For each fixed $c<1$, every sufficiently large budget $m$ and every integer $r\ge m^2-cm^2/\log_2 m$, the exact-degree outputs satisfy a nonzero rational polynomial relation. For the other inequality we give exact real evaluation at every degree through the threshold of the construction.

To check the lower bound on the deficit, start with [§1 of the growth proof](ROBUST-GROWTH.md) for the field point and Jacobian, then read [§§1–3 of the degree estimate](ENERGY.md), [the sampling lemma](SHIFT-DISPERSION.md) and [the packing argument](PROB-PACK.md). Section 6 of the last file assembles the result. The sampling argument proves existence by a probability estimate and needs no simulation. The shorter [growth proof](ROBUST-GROWTH.md) and the [bound of one half](ADAPTIVE-HALF.md) give earlier, weaker constants by an independent method.

The [refined estimate](BLOCK-DEFICIT.md) prepares distributions in successive time intervals. It combines [a one-step choice lemma](LOCAL-FLAG.md), [transfer between intervals](BLOCK-TRANSFER.md), [Fourier concentration](PIVOT-CONCENTRATION.md) and [a uniform sumset estimate](SUMSET-WITNESSES.md). With $t=\log_2 m$, the unrestricted bound is
$$
        \Delta(m)=m^2/t+O\!\left(m^2(\log_2 t)^2/t^2\right).
$$

An [earlier quantitative version](QUANTITATIVE.md) uses only one initial collection of pivots and gives the weaker error estimate
$$
        \Delta(m)=m^2/t+O(m^2\sqrt{\log_2 t}/t^{3/2}).
$$

## Bounded intermediate degrees

[Logarithmic degree counting](ENERGY.md) gives the first two terms of the deficit under a cap on all register degrees. When the cap is the target degree itself, or any bound between that degree and $Cm^2$ for fixed $C\ge 1$, the deficit is
$$
       \frac{m^2}{t+\log_2 t}+O\!\left(\frac{m^2}{t^2}\right),
       \qquad t=\log_2 m .
$$
This estimate allows degree drops. The second term in the expansion of this restricted deficit has yet to be established here without a degree cap.

## Related arguments and finite budgets

* [Pivot losses and the high rows of the Jacobian](PIVOT-GAPS.md) prove $\liminf\Delta(m)/m^{3/2}\ge 1/\sqrt{12}$. This permits arbitrary intermediate degrees, including cancellations far above the target. In particular neither a linear deficit nor an $O(m\log m)$ deficit is possible.
* [A weighted family of cuts](MULTICUT.md) strengthens this to $\liminf\Delta(m)/m^{3/2}\ge\sqrt{2}/3$. For each earlier pivot we get pairs of degrees from two reverse sensitivities. A forest argument across different gates prevents overcounting.
* [Growth and a finite integer sieve](KHAN-SIEVE.md) give $d(m)\le m(m-1)-1$ for every $m\ge10$. The proof from $14$ onward is by hand. [The script](khan_sieve.py) covers $10$ through $13$.
* [Two perturbations and a binary tree](GENERAL-BINARY.md) give $\limsup\Delta(m)\log_2(m)/m^2\le1$. The construction evaluates **every** real polynomial through the stated threshold exactly. [Four finite-field checks](general_binary.py) exercise the Jacobian and the subtraction of the fixed polynomial.
* [A construction with chains of different lengths](GENERAL-TAPERED.md) sharpens the bound to $\Delta(m)\le m^2/(t+\log_2 t)+O(m^2/t^2)$ for $t=\log_2 m$. The proof starts from the circuit itself and can be read independently. [Additional checks](general_tapered.py) cover the variable widths, base polynomial and degree estimates.

These are classical arguments. Only the stated finite part of the sieve depends on a computation. In the unrestricted model the next term of the deficit, the exact function $d(m)$ and the separate [six-product decision](../README.md) remain open in this work.

## Checks

Run from this directory with Python 3 and python-flint for the two constructions and the boundary cases. The [first run](replay.txt) and [the variable-width checks](tapered-replay.txt) were obtained with assertions enabled.

```sh
python -B khan_sieve.py
python -B general_binary.py
python -B general_tapered.py
python -B taper_edges.py
python -B energy.py
```

[Boundary tests for the tapered chains](taper-edges-replay.txt) include one chain group, single leaves and alternative scalar values. [Degree overlap tests](energy-replay.txt) use exact rational endpoint ratios.

The arguments build on [Hernandez's asymptotic construction](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/hernandez-mf25-2026-12-01/SOLUTION.md)
and [Khan's obstruction](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/467).
The [replay of Khan's fixed revision](KHAN-REPLAY.md) checks the cited work. None of the new bounds above is covered by that Lean replay.
