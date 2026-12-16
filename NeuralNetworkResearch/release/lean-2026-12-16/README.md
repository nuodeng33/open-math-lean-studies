# Lean reproduction snapshots — 16 December 2026

Six completed scopes, independently kernel-checked. Each ZIP is standalone: extract it and run bash replay.sh in its directory.

| Result | Lean source and instructions | Reproduction ZIP |
| --- | --- | --- |
| clipped-projections | [27 Lean modules](clipped-projections/README.md) | [Download](clipped-projections-lean-reproduction.zip?raw=true) |
| MAIS-O44 | [8 Lean modules](MAIS-O44/README.md) | [Download](MAIS-O44-lean-reproduction.zip?raw=true) |
| MAIS-O50 | [9 Lean modules](MAIS-O50/README.md) | [Download](MAIS-O50-lean-reproduction.zip?raw=true) |
| MAIS-O92 | [14 Lean modules](MAIS-O92/README.md) | [Download](MAIS-O92-lean-reproduction.zip?raw=true) |
| group-decay | [65 Lean modules](group-decay/README.md) | [Download](group-decay-lean-reproduction.zip?raw=true) |
| MAIS-O8 Finite Decisions | [98 module replay and optional smoke test](mais-o8-finite-decisions/README.md) | [Download](mais-o8-finite-decisions-lean-reproduction.zip?raw=true) |

Lean 4.24.0 / Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Replay uses --trust=0 and tests the named declarations for exactly propext, Classical.choice, and Quot.sound, with no sorryAx. AI-assisted checking is not human peer review. See the individual READMEs for the exact statements and scope.

## ZIP SHA-256

- 0908161e08392f48c724abbddaa9c227eb227d15012e4d11ba3796bf9bd3ae17  clipped-projections-lean-reproduction.zip
- 3ae04825df79191038730be1affa307fbb182a0e1c6fb5d5f498d0759c1808c8  MAIS-O44-lean-reproduction.zip
- 29a797de35dd58d94fbb161644e23d1644a7cb6b3a0aab39a532c6b6e12cec66  MAIS-O50-lean-reproduction.zip
- 7add0cde7d93a2021f9892bf3587e01796397b0f892c62caddc7d8a2ff38dccd  MAIS-O92-lean-reproduction.zip

- 07bdc760e61c5e7e1a9d122ffdc8ee31d1e0b5edd2d6363f465c94d005308f4f  group-decay-lean-reproduction.zip

- 0eb3b25385d0caedfd9b244f543bc6a6153fedab73518102ffbb2e59e78742bf  mais-o8-finite-decisions-lean-reproduction.zip
