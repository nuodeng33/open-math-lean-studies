# Chapter 6 · Four unrestricted coefficients on the cubic lines

The [six endpoints](CubicFreeLine.lean#L507) use the original centered monic charts of degrees 32, 44 and 56 at budgets 6, 7 and 8. The namespace is `Ch6Upper.CubicLine.FreeRows`.

For each of the three budgets, the theorem ending in `four_free` uses [Centered](CubicFreeLine.lean#L255). It requires a nonzero cubic coefficient and the scaled bound

$$|y_i|\le 2^{-31}|y_3|^{(r-i)/(r-3)}\quad (5\le i\le r-2).$$

There is no bound on $y_0,y_1,y_2,y_4$. The construction takes the [earlier inverse](../../Lean/Ch6Upper/CubicLineTails.lean) at the target with those four entries set to zero. In each [original chart](../../Lean/Ch6Upper/CubicLineCharts.lean#L64), adding the four entries back changes only the final readout slots. The derivative stays invertible. The seven- and eight-product parameters retain $\kappa>3$ and $\kappa>1/8$, respectively.

The [two-tail statement](CubicFreeLine.lean#L331) gives one $M>0$ for a fixed polynomial $P$ of degree $r$. Whenever $|c|\ge M$, the displayed parameter vector and signed scale are analytic at $c$ and realize $P+cX^3$ by the stated affine transformation. The statement includes exact computability at the same budget.

## Evidence

The [index](Index.json) records this one new module, the [inspection](CubicFreeInspect.lean), and the 125 sources in the relevant part of the [earlier bundle](../../Evidence/Upper/manifest.json). Its immediate parent is bound by both source and object digests. A fresh strict compilation, a declaration audit and the original verbose Lean checker were run for the new module. The parent dependencies reuse the published checks. To check the archived results offline, run from the repository root with Python 3.11.

~~~sh
python3 -B MonographV2/Chapter06/CubicFree/replay.py
python3 -B MonographV2/Chapter06/CubicFree/test_replay.py
~~~

For a new Lean run, supply the earlier bundle's compiled search path and pinned Mathlib packages, add the current directory to `LEAN_PATH` and use Lean 4.37.1. Reproduce the commands in the three records in this directory, in strict, audit and kernel order.
