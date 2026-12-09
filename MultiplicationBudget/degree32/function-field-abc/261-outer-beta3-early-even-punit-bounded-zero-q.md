# 261. The rigid first layer when p is a unit and bounded q has zero residue

Keep the active, later-odd, early-even hypotheses of 259. Let
p be a unit, q and t integral, and the residue of q be zero.
The residue of t is unrestricted. Outside the intrinsic pure-i
quadratic of 260, all such places have the same leading odd
profile as the three pole charts: h=3U/8, k=pU/4, J0=rU/8, v=Ul/8.
We use the low and corrected high original rows rather than any
generic mixed-pivot assumption.

Scale to p=1 for computations. Let H,K,J,V denote the differences
from the four baseline values; these are coefficient differences,
not new free circuit parameters. Bounds from 205 and 259 allow
taking the order-e row H18, order-three H17, and order-(3+e)
H23,H19,corrected H15. Terms involving positive powers of q
contribute strictly higher order because q has zero residue.
There is no error from the use of the additional H15+tH23 row:
it is an exact consequence of the circuit equations.

Set E=(10+6t)a+(3t−15)l. H18 gives E=0. The leading H17 gives
(10+6t)H+(3t−15)K=0. Those coefficients cannot vanish together:
at t=5 the first is 40. Outside the pure-i case, (a,l) is therefore
a spanning vector for this one-dimensional kernel. Write
(H,K)=lambda(a,l). H23 gives V=lambda(6al−18a²).
H19 then gives lambda(l²+4al−16a²)=0.
If lambda is nonzero, a cannot vanish, because then l would also
vanish. Scale l by a in this homogeneous system. The baseline
of H15 is U E/2, so its homogeneous residual also vanishes.
The replay checks that E, the H19 condition and the H15 residual
under these substitutions generate the unit ideal in Q[t,l/a].
Thus lambda is zero, so H=K=V=0.

Only J remains. Its four original low coefficients cannot all
vanish with the two early even rows: at a≠0 this is the unit ideal
already checked in 260 using a=1, and at a=0 the present replay
checks the unit ideal using l=1. Therefore J=0. The pure-i case
was already shown even in 260, using intrinsic r/p² only.

Run replay-outer-beta3-early-even-punit-bounded-zero-q.sh with
Python, SymPy and python-flint. This does not determine the next
coefficients, the bounded q-unit chart, or global parity.
