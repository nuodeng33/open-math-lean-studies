# MF-25, issue 467, reproduction at one revision

On 2026-12-21 we checked [A. Khan's submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/467) at
[1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd](https://github.com/akhan343/Mathematics/tree/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/polynomial-evaluation).
The public statements are in [Statements.lean](https://github.com/akhan343/Mathematics/blob/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/polynomial-evaluation/lean/Statements.lean).

Khan proves $d(m)<m(m-1)$ for $m\ge19$ in the real same-degree model, including programs with arbitrary intermediate degrees. At $m=19$ this gives $d(19)\le341$. The explicit separated target for each excluded degree is a further result. The general problem of finding the exact function survives.

## Independent run

We checked the pinned sources against Git objects and used an isolated Linux work directory. Lean was 4.37.0-rc1 (commit `0b77e12952ad39077d80d8bd6b66d601f225c321`), with the pinned Lake manifest, including mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and Tau Ceti `e0e414ce57522ba17560057ad0d7f2edab91bf0c`. From the root of Khan's tree we ran

```sh
lake exe cache get
sh polynomial-evaluation/check.sh
LEAN_NUM_THREADS=1 lake env leanchecker --verbose MF25
```

All three returned status zero. The build reported 7405 jobs. The audit checked 309 declarations in eight project modules. The axiom reports for `MF25.equation`, `MF25.upper`, `MF25.conjecture_false` and `MF25.separation` listed only `propext`, `Classical.choice` and `Quot.sound`. The Lean replay visited Main, Model, Histories, Growth, Gates, Parameters, Witness and the umbrella module. This used Lean's own kernel.

The finite six-gate part separately returned 70 possible histories in the enlarged list, 41 exact certificate checks, agreement of 41 coefficient maps and Jacobians modulo 1000000007, and rejection of three corrupted inputs. Those numerical and integer checks do not enter the main refutation. The segment theorem uses external certificates. Even a segment in each fixed direction through the monomial does not by itself provide a common radius for all real directions.

The six-product alternative in [Xu's earlier work](https://doi.org/10.5281/zenodo.24690891) remains $d(6)\in\{30,32\}$. The audit above does not verify the new arguments in this directory.
