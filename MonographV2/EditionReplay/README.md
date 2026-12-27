# Independent source replays for five first-edition chapters

The [archived source graphs](../EditionOne/README.md) retain their original entry points, sources and dependency revisions. The [driver](original.py) verifies the archived evidence before any build, then starts from an empty directory for each chapter. Each project source is compiled with Lean 4.37.1 at trust level zero, with implicit variable creation disabled and warnings treated as errors.

The [workflow](../../.github/workflows/chapter-source-replay.yml) uses five independent Linux runners. Each runner checks all declarations for unexpected axioms, records proof counts, and replays the entire project graph with the stock `leanchecker`. The build records the source and product hashes before and after replay. The final report verifies the exact order, coverage, commands and transcripts. An incomplete build does not produce an accepted receipt.

From the repository root, run `python3 -B MonographV2/EditionReplay/original.py --chapter 2` to inspect the source graph for Chapter 2. Substitute 1, 7, 8 or 9 for another chapter. Supply `--verify FILE --sha SHA256` to validate a saved receipt. For a fresh build, use a new absolute work path, the pinned Lean binary directory and the pinned Lake packages as shown in the workflow.
