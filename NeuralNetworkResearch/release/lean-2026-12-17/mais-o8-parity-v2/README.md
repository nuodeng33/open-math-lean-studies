# Failure of the selection limit in the coin-line ReLU model

Lean formalization of the **version 1** paper, not a classification for other lengths or widths.
[Paper and supplementary sources](https://github.com/nuodeng33/open-math-lean-studies/tree/9850588e4aadaa38de2275d075a3336fe865b832/NeuralNetworkResearch/MAIS-O8/Parity) · [Archive](https://doi.org/10.5281/zenodo.25235939).

## Start here

Read `MAIS.CoinLine.Parity.Original.original_827` in [ParityPaper.lean](ParityPaper.lean).
It has no hypotheses. The width is 1, length 827, mixing parameter 255499169/1017554298, and probe (414,0).
The step is fixed before the Gaussian scale is chosen. For all sufficiently small positive steps both limits exist at every positive scale. At each such step the even limit exceeds the odd limit for every sufficiently small positive scale; equality can occur only at isolated positive scales. Thus the unseparated scalar sequence fails to converge at all sufficiently small positive scales.

`coinProbability` uses the entire Gaussian initialization, never a conditional basin or a count of successful trajectories.
[GaussianRow](GaussianRow.lean) and [GaussianFreeze](GaussianFreeze.lean) take independent centered Gaussians of variance σ²; [ParityModel](ParityModel.lean) uses the original simultaneous update and strict event `0 < f`. A zero output is not a hit. [ParityScalar](ParityScalar.lean) defines each `limitMass` as the probability of eventual strict hits on that parity, rather than assuming convergence or inequality.

## Statement index

Names in the second column are suffixes under `MAIS.CoinLine`. The proof uses some different intermediate arguments and does not claim that every intermediate estimate in the preprint is a literal Lean statement.

| Paper | Lean entry points and scope |
|:--|:--|
| §1, (1)–(2) | `Parity.input`, `Parity.Original.exact_probability`, `Parity.Original.paper`, `Parity.Original.original_827`. The abstract `PaperStatement` reduces definitionally to the four displayed conclusions. |
| §2 | `Parity.Original.no_single_actual` and `Parity.Original.ray_actual` are almost-everywhere statements for visible endpoints in the exact low-energy region. The latter joins the two-tie classification and single-tie exclusion. The high-energy contribution is estimated, not dropped. |
| §3 | `Parity.Original.positive_patch` gives open positive-volume sets with all physical probe decisions, arbitrarily small positive readout and an explicit energy margin. |
| §§4–5 | `Parity.Original.guarded`, `Parity.Original.excise_mass`, `ParityChart.physical_local_XI`, `Parity.Original.strict_mass_actual`. The local negative-entry inequality and the tail estimate combine before the Gaussian normalization. |
| Appendix A | [ParityGeneralMain](ParityGeneralMain.lean): `ParityGeneral.claim`, `equation_A2`, `both_parities`. These separately cover length ≥8, 0<ε≤1, W≥2L, 0<η≤1/(512(2L+1)³), with (A.2) for any finite initial measure. No other-length unconditional global parity gap is asserted. |
| Appendix B.1–B.4 | [ParityValAssembly](ParityValAssembly.lean): `ParityChart.B_obstructions` gives the actual finite cut and return obstructions used by the main theorem. |
| Appendix B.5 | [ParityB5Original](ParityB5Original.lean): `ParityChart.B5.limit_upper` gives the all-length root limsup at a fixed positive transcendental step, arbitrary real curvature, and an arbitrary compact starting box. [ParityB5CommonBox](ParityB5CommonBox.lean) gives common-box stability for a fixed block under a shared positive denominator margin, with controlled graph and signed-guard errors. [ParityB5FiniteCover](ParityB5FiniteCover.lean) proves the finite curvature-subcover conclusion, allowing a separate length in each neighborhood. |
| Appendix B.6 | [ParityB6Original](ParityB6Original.lean) and [ParityB6CommonBox](ParityB6CommonBox.lean): `ParityChart.B6.original_finite_block` and `original_finite_block_common_box` choose a finite block before the small-step threshold, for all sufficiently small positive **real** steps and every admissible curvature and compact box. The denominator margin is used for box stability, not for the pointwise count. |
| Appendix C | [ParityC3CompactArea](ParityC3CompactArea.lean): `ParityChart.CompactC3.C3_area_compact` is the relative density and uniform positive area gap for arbitrary compact positive longitudinal intervals with curvature in (0,1), in the original model. [ParityRelease](ParityRelease.lean) retains the exact interval specialization used in §§4–5. |

## Replay

The Lake roots are `ParityRelease`, `ParityB5FiniteCover`, `ParityB6CommonBox`, and `ParityC3CompactArea`. `ORDER.txt` lists every source once in dependency order.

Pinned toolchain: Lean 4.24.0, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. No stored compiled objects or external numerical answer is part of the source proof. Start in a clean directory, with the pinned Mathlib dependency and its transitive packages available. Check the supplied digests and replay the sources in dependency order:

```sh
sha256sum -c SHA256SUMS --quiet
lake exe cache get
lake env bash -eu -c '
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  while IFS= read -r f; do
    lean --trust=0 -o "${f%.lean}.olean" "$f"
  done < ORDER.txt
'
```

The main and appendix entry modules print their axiom dependencies. The only foundational axioms used are standard Lean axioms, among `propext`, `Classical.choice`, and `Quot.sound`. This is a formal result about the stated model, not a human peer-review certificate.
