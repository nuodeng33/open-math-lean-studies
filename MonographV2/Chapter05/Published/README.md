# Chapter 5 · Existing public source links

The table `claims.tsv` points to 45 named theorem statements in the public Monograph source tree. Each entry includes its section, module path, declaration line and reported axioms. The input ledger binds their 507 transitive local sources to 21 existing audit records. To recheck the links, run `python -B verify.py PATH_TO_MONOGRAPH` using the matching public directory containing `Legacy4371`, `KhanSieve`, `SharpLimits` and the other Lean packages.

The table distinguishes several logically different uses of these results.

- In §5.1 the sharp obstruction, the asymptotic equivalence and the small-gap result use the same exact-degree definitions. The tapered construction proves the equivalence with the stated reverse bound. The proof of that reverse bound is in the separate Rolling package.
- In §§5.2 and 5.3 the field extension, the Khan sieve, closure and positive separation, the layer controls, and the raw degree cap refer to actual histories.
- In §§5.4 and 5.5 the original derivative sweep includes the linear readout in addition to the input slots. The rank and quotient estimates in the public files are given in that convention. The energy bound allows any subset of gates, and the multiplicity argument extracts disjoint repeated differences.
- §5.6 uses ordinary and alternative projective choices. The stability theorem records constants 3187 and 226. The weighted Fourier estimate in §5.7 is `MultiplicationBudget.OriginalIndex.weighted_fourier_one` in the Rolling package. The operational preparation estimate in §5.8 is documented there separately from the unrestricted §5.10 theorem.
- The §5.9 witness results control the exceptional probability uniformly over the second set of integers.
- In §5.11 the public integer estimate proves the 613/1000 lower bound for the layout's reciprocal remainder. The original `bound_from_wiring` takes a wiring argument. The new construction and cut proofs are checked in their respective packages.

These are historical source matches. This index carries no new kernel replay claim.
