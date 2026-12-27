# Relative pullback and finite index calculation

[The index formula](Lean/EulerIndex481.lean) uses the actual section derivative in each physical chart. It gives a class $g$ generating the top group, with $2g=0$, and a sum of local indices equal to $N_B g$. The generator may vanish. If the ordered degree is even, the sum vanishes. The [pullback result](Lean/EulerPullback481.lean) applies to every class on the total space relative to its nonzero vectors, with coefficients from the orientation cover. It does not require choosing a Thom class.

The graph imports the original 1,079 modules from [the group proof](../Section47) and adds three chapter modules plus nine files here. Run `python -B euler.py` to check the inputs. The [Linux job](../../.github/workflows/euler-extension.yml) verifies the earlier objects byte for byte, builds the extension, audits all its declarations and runs the stock checker on every additional module.
