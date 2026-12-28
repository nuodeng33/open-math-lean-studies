# Verifying statements across the recent chapter builds

[Statements.tsv](Statements.tsv) gives each selected statement a stable identifier derived from its module and fully qualified Lean name. Follow the link to read the full hypotheses and conclusion at the revision used by the compiler. The final columns give the actual axiom list, the scope and worker that inspected this declaration and the corresponding GitHub Actions run.

## How to trace a proof

1. Start with a book section in [Statements.tsv](Statements.tsv). A section can contain several different claims. For instance, the existence of seven marks and regularity of the 21 pairs are separate assertions.
2. Look up the module in [Modules.tsv](Modules.tsv) for its source digest, proof object digest, declaration totals, direct project imports and kernel workers. Files shared between builds have a single row. Every project import in the table is itself indexed.
3. [Scopes.tsv](Scopes.tsv) separates the size of each compilation graph from the number of modules replayed by that group. For each scope the corresponding folder ending in `Receipts` contains the saved records and the source-specific checker.
4. Use the [notes on the mathematical statements](Chapter10.md) for the hypotheses in Sections 10.6–10.11. For the original chapters see the [source guide](../SourceGuide/README.md). The full monograph includes a separate declaration index.

## Reproduction

Run `python -B replay.py` to regenerate the tables in memory and compare all bytes. Run `python -B test_replay.py` for 16 rejection checks. The [book-wide procedure](../EvidenceReview/README.md) also runs each underlying checker, including the declaration and kernel log checks.

The twelve groups here cover 3,160 distinct modules. Of these, 2,055 occur in more than one group. They have 1,498 selected axiom lists and 277 kernel batches. All compiled file hashes agree on overlaps. [SharedOrdered.tsv](SharedOrdered.tsv) compares a further 285 common modules to the [5,946-module ordered-degree graph](../OrderedConclusionReceipts/README.md). These counts describe the listed calculations only.

The coefficient targets have their stated exact degrees. The determinant calculations supply nonvanishing and the specified numerical identities. For the real conclusions use the statements on actual programs and their closures. The exact thresholds at budgets 6, 7 and 8 are open.
