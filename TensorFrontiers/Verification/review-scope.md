# Review scope

Three independent OpenAI Codex agents reviewed the [frozen inventory](reviewed.sha256). Its SHA-256 is f8d455fcc0bb079cfb389360cc78511be1a98fa9aa7e73ec47d0028cec7bf5cb. The reports cover the [statement and exact determination](scope.md), [small-format geometry](geometry.md), and [structural formulas and dictionaries](structure.md). These source checks are distinct from Lean kernel replay and from human peer review.

After the reviews, the 274 files were compared byte for byte using LF endings. The sole change concerned one sentence above the private lemma `common` in [FourPfaffian/Cubic.lean](../Lean/TensorFrontiers/TR19/FourPfaffian/Cubic.lean). In that comment, “first four coordinates” was corrected to “last four coordinates” because the vector begins with zero. All definitions and proof terms in the sources are unchanged.

| File version | SHA-256 |
|---|---|
| Reviewed | `fbd6a4296e8bb87b1c6f5d020be404f63038af1a1457c827c9c38bca6c9d680d` |
| Rebuilt | `9e7b3ab2e70ad4012982354ec1ded3ab34ba5ecdfef24d3ecc1bee8435a4b72b` |

Use [sources.sha256](sources.sha256) for the verification run. It lists the final files used for replay.
