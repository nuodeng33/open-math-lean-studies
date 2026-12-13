# O8 — width one at lengths seven and eight

Use the original initialization at any $\sigma>0$, length
$L=7$ or $8$, and any fixed $0<\varepsilon\le1$. Then for
all sufficiently small fixed positive steps depending on
$L,\varepsilon$, the strict probe indicator is almost surely
eventually constant and
\[
      \bar q_\varepsilon(1,\sigma,L,\eta)
        =\sum_{t\ge0}\Pr(D_t)+\Pr(\mathcal B)
\]
with the [first-death and bounded switching events](FINITE-EXCEPTION-SELECTION.md#1-statement).
For every **rational** diversity the second term is zero.
The proof also works with any absolutely continuous
initialization for the pathwise verdict. This extends the
ordinary-limit result at lengths four through six. It
does not supply a uniform step over the diversities.

## Infinite readout reversals

Use the [finite-exception reduction](FINITE-EXCEPTION-SELECTION.md).
It covers all persistent directions, all cases with at most
one recurrent gate, and every isolated direction passing one
of its tests. Negative limiting probe preactivations need
no further analysis. For the remaining 12 isolated directions
at length seven and 20 at length eight, use
[the suffix-middle theorem](SUFFIX-MIDDLES.md).
This covers a total of $91+39+3+12=145$ isolated
nonnegative-probe directions at length seven and
$154+63+4+20=241$ at length eight. The original step
restrictions can be taken together by finite minima.
Thus infinite reversals contribute zero. The
[eventual-sign verdict](PROBE-TIES-ALL-LENGTHS.md#3-consequence-for-one-neuron)
and dominated convergence prove the first assertion.

## Removing the bounded term at rational diversity

The only additional work beyond the finite-exception
reduction is at the same 32 directions. There the fixed
signs can be handled separately. Let $s$ be the eventual
readout sign. Use weights $w_i$ equal to the original
training weights times any single positive constant.
Start with $G=\sum_{i\ \rm strictly\ active}s w_i y_i x_i$.
Keep a list of unassigned ties.

For a tie $X$ compute the minimum and maximum of
\[
              X\cdot\left(G+\sum_{i\in S}s w_i y_i x_i\right)
\]
over all subsets of the unassigned ties. Include all
negative increments for the minimum and all positive
ones for the maximum. If the minimum is positive, the
actual gate strictly increases on a late tail, since all
training logits tend to zero and only finitely many
masks occur. It converges to zero, so assign it **off**.
If the maximum is negative, assign it **on** by the same
argument and include its term in $G$. Repeat. These are
necessary statuses on the tail, without any independence
assumption on gates.

The exact calculation leaves no free gates in 60 of the
64 orientation tests. The remaining four all have $s=+1$:

| $L$ | Diversity | Ray | Free $(p,c)$ | Case |
|---:|---:|---|---|---|
| 7 | $147/173$ | $(-7,2,1)$ | $(3,1)$ | $\alpha=31/77$ |
| 7 | $42/61$ | $(39,-2,-5)$ | $(7,5)$ | $\alpha=13/18$ |
| 8 | $1184/1247$ | $(-8,3,2)$ | $(2,1)$ | $\alpha=55/222$ |
| 8 | $2/3$ | $(17,-1,-2)$ | $(5,6)$ | matching label |

The matching label cannot recur by the
[finite potential](ALL-DIVERSITY-ORIGIN-MASKS.md). In the
other three rows $\alpha=X\cdot G/(w_X\|X\|^2)$ and the
transverse component is nonzero by the signed separator,
as in [the all-length reduction](FINITE-EXCEPTION-SELECTION.md#3-persistent-rays-and-the-verdict).
Apply [rational switching](ODD-RETURN-WINDOWS.md) on the
remaining gate. This proves $\Pr(\mathcal B)=0$ as claimed.

Run `python -B verify_o8_suffix_middles.py` and
`python -B verify_o8_fixed_78.py`. An independent AI review
also checked the 31 general cases and the separate signed
case of the suffix-middle proof. These results leave the
stronger two-sided computation conditional on its own
hypotheses. Ruling out a positive limiting verdict on
survival does not by itself give an effective tail bound.
