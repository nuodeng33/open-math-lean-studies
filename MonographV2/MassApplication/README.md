# Applying the boundary certificates to the second pencil

The [direction graph](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52150652789) and [second-pole implication](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52157271199) have 650 modules in common. This [check](apply.py) requires byte-for-byte equality of the source and all compiled files for every shared module. It verifies both graphs against their recursive fingerprints before building [SecondActualEven](../SecondAssembly/Lean/SecondActualEven.lean).

The two conclusions concern the full mass on the original second pencil and the degree of the intermediate map. Neither statement takes a boundary certificate as a hypothesis. The graph has 2,091 modules, including the new endpoint. The [three parent replays](../PencilKernel/README.md) account for 1,984 distinct modules. The complementary check replays the other 107, including the endpoint, in the joint environment. Complete verification requires all four checks.

Use `python3 -B MonographV2/MassApplication/apply.py` to inspect the inputs or add `--verify FILE --sha SHA256` to check a saved record. The [workflow](../../.github/workflows/mass-application.yml) specifies the exact build inputs.
