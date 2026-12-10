# O51 finite-root selector: local replay, 2026-12-10

The following checks were actually executed using Python/SymPy:

```
32 chamber pairs; degrees P,Q: 4 6 C1 identities: 512
Independent rational moment comparisons: 219
Pure-threshold quotient identity: PASS
Local endpoint formula and sign comparison: PASS
Equal-importance first-order region S>=2/3: exact polynomial certificate PASS
Stationary threshold witness at I=1,S=9/10: unique root in (0.049,0.05), all 3 ambient derivatives PASS
Exact rational lower bound on its value: 877847232032051101991925867/34400000000000000000000000000
```

The stationary witness is not certified as the full global threshold. Its algebraic root was isolated and all ambient derivative conditions were checked. Analytic completeness of the finite-root construction is the subject of FINITE-ROOT-PHASE-DIAGRAM.md, not a consequence of those tests.

The independent [Hermite replay](../MAIS-O45/verify_hermite.py) verifies existence of a root in ((49/1000,1/20)) and excludes derivative roots in ((0,1)) by exact rational arithmetic. Rolle's theorem yields uniqueness in the isolating interval. Run `python -B NeuralNetworkResearch/MAIS-O45/verify_hermite.py` from the repository root.

Prototype queries using libz3:
- `python critical_value_selector.py phase 1 9/10 1/20`: exact pure phase, gain 43/1200, loss 37/1200, by variance rigidity.
- `python critical_value_selector.py threshold 1 9/10 --balanced-only --timeout-ms 3000`: unknown, unresolved chamber (0,2,2), no strict improvements returned. This solver result is not evidence of absence; the separate univariate exact check gives a feasible positive stationary value.
- Exploratory full stationary-system search at I=1, S=1/2, lambda=1/100, 1500 ms per chamber: some UNSAT, most unknown. No complete classification claimed for that point by this run.

No full parameter-space CAD or all-chamber root enumeration was executed. No independent referee review or end-to-end Lean verification is claimed.

Local Git blob SHA:
- verify_stationary_selector.py: 1caa8eddd57d984d820d66ad114b4b21bb76a6e9
- critical_value_selector.py: a120e66ba6816992600ad20f549b69ce533fa02a
