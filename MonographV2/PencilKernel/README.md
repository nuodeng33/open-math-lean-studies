# Independent kernel checks for the second pencil

The [driver](replay_kernel.py) matches the full table of recursive input and output digests from each strict build. The [workflow](../../.github/workflows/pencil-kernel.yml) runs three independent jobs. Only the objects in the selected graph enter the Lean search path.

| Selection | Modules | Statement inspected |
| --- | ---: | --- |
| `axis` | 822 | Exclusion of the axis using the four original membership proofs of 193 |
| `finite` | 168 | The unit ideal for 234 within the four finite checks 234, 236, 249 and 275 |
| `second` | 1,651 | Evenness of the original second pole mass under the stated boundary and axis hypotheses |

These counts overlap. Each job runs the stock checker on its complete graph, checks the exact set of names reported in each batch, and audits the declarations of the selected endpoint. The implication on the second pencil has two hypotheses. Its application requires both original certificates in the same Lean environment.

Run `python3 -B MonographV2/PencilKernel/replay_kernel.py --part second` to inspect the inputs. Add `--verify FILE --sha SHA256` to check a saved replay. The pinned objects were produced in the [direction build](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52150652789) and the [two-pencil build](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52157271199). The second graph includes only successful modules reachable from its verified root.
