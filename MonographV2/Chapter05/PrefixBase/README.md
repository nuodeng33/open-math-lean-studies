# Chapters 5 and 6 · Shared finite calculations

This source package supplies the exact imports of the prefix rank calculation in Chapter 5 and the horizontal and tilted constructions also used in Chapter 6. The upstream source archive is identified by SHA-256 in `receipts/input-digests.json`. Each active module has been freshly compiled and replayed with Lean 4.37.1 against the stated Mathlib revision. The original sources are unchanged.

The 12 active modules comprise the three chart and evaluation helpers, HorizontalHistories, QuarticCompetition, HorizontalCylinder, TiltedClosure, TiltedDegree, RankBridge, PackedCert, PrefixPhysicalRank and PrefixWordCore. Each of their 1496 declarations has both an explicit axiom print and an independent collected axiom set. All dependencies lie in the standard three-axiom set. There are 12 named successful kernel replay targets. The 16-file project closure also contains the required immutable foundation sources and a declaration audit module.

The chart and rank helpers alone do not assert a sharp degree or a prefix minimum. The chapter endpoints supply those statements separately.

Run `python -B verify.py --check-only` to verify the archived digests, local import links, logs and axiom records. For a full rebuild, use `python -B verify.py --mathlib PATH_TO_MATHLIB --lean-bin PATH_TO_LEAN_BIN --build-dir NEW_DIRECTORY` with the pinned Lean and Mathlib versions, including the locally built package objects. Any additional Lean library root can be supplied with `--library`. The rebuild writes outside this archive. Platform-specific object hashes can differ.
