# Normalized logits and representation selection on finite multiplication tables

Lean source and reproducibility files for the original O5 manuscript, v1, DOI [10.5281/zenodo.25053990](https://doi.org/10.5281/zenodo.25053990), original PDF SHA-256 `41ef5c48c4faf2d31d69f11f1d630161b99f4ee140da821f4587af9bb7ec2b0b`. The package does not redefine “selection” or substitute generic class coordinates for the actual representation projections.

## One kernel, no external assertions

- Lean `4.37.0-rc1`, commit `0b77e12952ad39077d80d8bd6b66d601f225c321` ([official release](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1)); observed Linux x86-64 release archive SHA-256 `2e1bbb832870bb81b7131cb70b13aec2cc7ed9f22e2bdbb236b86076ae20382d`.
- Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, exact dependency versions recorded in `mathlib-lake-manifest.json`.
- The standard analytic gradient inequality is proved by the pinned Lean donor [fxeqxmulfx/transformer@81de463fb080dae67cde610dea100e35702f1f07](https://github.com/fxeqxmulfx/transformer/tree/81de463fb080dae67cde610dea100e35702f1f07), by Mikhail Borisov. Original donor source (MIT) and license are included under `donor/`. The one added donor-side bridge `PinnedDonorCheck.lean` shows exact type matching with the usual Euclidean gradient inequality in the paper proof. It is not an axiom or unverified dependency.
- `o5/` contains the private-review source corresponding to the original manuscript, ported to this one pinned toolchain. See `PROOF-INDEX.md` for the claim-to-theorem map and limitations.
- The archived original component release on Lean/Mathlib 4.24.0 is a separate version. Do not mix its compiled artifacts with this package.

## From clean outputs

1. Install Lean via Elan (`elan toolchain install leanprover/lean4:v4.37.0-rc1`), then place that version's `lean` and `lake` on PATH. If using a standalone release archive, use the official build above.
2. Create a separate checkout of the pinned Mathlib commit. In that checkout run `lake exe cache get` to install its version-matched verified library artifacts, or build the required modules there. To reduce cache download size, pass actual import roots as in `required-mathlib-modules.txt`; in shell from the Mathlib checkout use `lake exe cache get $(cat /absolute/path/to/required-mathlib-modules.txt)`. Check the Mathlib commit and manifest do not change.
3. From this source package: `bash replay.sh /absolute/path/to/mathlib /absolute/path/to/new-build-dir`. The second path **must not exist**. The script checks the source SHA-256 manifest, creates new project artifacts, checks every donor and O5 source with `lean --trust=0`, and prints main endpoint axiom lists. No authored .olean is included in the package. Library prerequisites are the version-pinned Lean/Mathlib artifacts.
4. Check the actual final marker `O5_FULL_NATIVE_REPLAY_PASS` and the individual entries in the fresh folder's `logs/`. Accepted nonlogical assumptions are only ordinary mathematical hypotheses in the exact theorem types (positive decay/initial scale and fixed measurable family of complete original trajectories). Permitted supporting Lean axioms are `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`, native-evaluation axiom, or extra analytic inequality assumption at the main endpoints.

The attached source/proof verification is not human peer review. See the manuscript's AI assistance statement for authorship and contribution disclosure.
