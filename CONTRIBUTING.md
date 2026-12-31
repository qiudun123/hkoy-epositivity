# Contributing

Use the [pinned dependencies](docs/DEPENDENCIES.md). Keep shared mathematics below the paper layer. Supply a short mathematical description of any assumptions, changed normalizations and boundary cases.

1. Work on a branch. Keep the public examples small enough to read independently.
2. Update the corresponding entries in [the claim map](Verification/Manuscript.json) and [the guarded target list](Verification/Targets.json) when a statement moves.
3. Review changes to the independent specification separately. Its only imports are from Mathlib. Keep the question and solution headers synchronized.
4. Regenerate the declaration queries and links, review the changes to the pinned counts, and run the source checks.

```sh
python3 Verification/generate_audit.py --write
python3 Verification/indices.py --write
python3 Verification/hygiene.py
```

Any change to the library sources requires rebuilding `audit/library.sha256`, with one SHA-256 digest and two spaces before each sorted relative path in `Papers` and `SymmetricFunctions`. Keep the inventory of entry points and consumers synchronized. Commit the source changes before running a clean audit. See [verification](docs/VERIFICATION.md) for release checks.

Report a suspected discrepancy with the paper by giving the source line, the Lean name, the expected quantifiers and the smallest relevant example. Keep manuscripts, credentials, machine-specific logs and generated build trees outside the repository.
