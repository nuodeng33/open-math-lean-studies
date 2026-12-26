# Chapter 5 · Full derivative rank for segmented schedules

The result in `SegmentTransfer/Full.lean` is `MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.full_of_cert`. Given a verified template, the associated degree check, a legal placement and the depth bound, it constructs a scheduled circuit with at most the prescribed number of raw products and full derivative rank at the prescribed output degree. This intermediate archive covers the joint-rank argument. Specialization to all eight templates, eventual wiring, the asymptotic real boundary and the prefix table are separate obligations.

The source application follows §5.11 and the cited SEGMENT-TRANSFER construction. The original schedule, parameter model and degree cap enter through `CircuitData`, `Setup` and `build_circuit`.

1. `Source`, `StepSpan`, `Drives` and `Initial` construct all ordered-pair tangent controls. They use the source V determinant and a single simultaneous J solve per pair of instances.
2. `Residues`, `OffSupport`, `Parameter`, `RankLift` and `Generic` prove residue support for arbitrary parameter values, specialize finitely many determinant polynomials at one common point and add the diagonal directions.
3. `IntervalRank`, `Pieces`, `Rows`, `Scaling` and `Assembly` keep a separate summand for each occupied interval. The row normalization permits shared template controls to influence multiple long pieces. Specialization at zero removes spill from earlier intervals. A nonzero real parameter then works in the physical circuit.
4. `Full` completes the remaining gap and top coordinates by genuine additional coefficient controls. It exhibits an actual circuit satisfying the full-rank test.

The package includes 134 local Lean files. The direct rank closure comprises 31 modules, with 2722 declarations checked individually by both `collectAxioms` and `#print axioms`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Fresh explicit kernel logs cover 31 of the 31 rank modules. Frozen upstream receipts cover the unchanged original MatrixCertificates, Connections.SecondTerm and BudgetAsymptotics sources.

## Offline verification

Run `python -B verify.py --check-only` to check the archived file identities, direct project import hashes, kernel logs and declaration records. To rebuild, use `python -B verify.py --mathlib PATH_TO_MATHLIB --lean-bin PATH_TO_LEAN_BIN --build-dir NEW_DIRECTORY` with Lean 4.37.1 and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The Mathlib checkout and package objects must be available locally. The verifier does not download dependencies. It rebuilds outside this archive. Supply any additional package root using `--library`. The legacy foundation retains its audited compiler settings. All newly authored rank modules use trust zero, warnings as errors, both implicit-variable modes disabled and a single compiler thread.

The supplied receipts describe the checked run. Subsequent independent builds should compare the source digests, declaration coverage, axiom sets and checker exits. Object digests can depend on the platform and build path.
