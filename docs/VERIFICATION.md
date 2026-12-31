# Reproducing the checks

Use a fresh checkout or the source archive. The proof, the challenge and the replay tools are
separate inputs. A build needs Lean 4.35.0, Python 3.11 or newer and Git. Use a case-sensitive
filesystem and UTF-8. For comparison and replay use Linux with working bubblewrap namespaces.
The initial dependency fetch needs access to the pinned package repositories. No manuscript
or original development checkout is required.

## Clean audit

```sh
lake exe cache get
bash Verification/run.sh
```

Running `lake build` alone checks all proofs, including the independent solutions. The audit
additionally verifies the Git snapshot when present and checks every dependency revision
and license file. It clears the local package outputs with `lake clean HKOY`, leaving the
packages under `.lake/packages` available. It compiles again and fails on warnings.

The audit regenerates the inventory in memory. Every recorded declaration is checked by name
against the kernel environment. Declaration and axiom parser tests, deliberately failing
hygiene cases, 24 compiled API examples and 60 explicit type ascriptions are required.
The manuscript map checks the result links, the enumerated items, the equation index and all three figures.
It also indexes the proof blocks, the 86 unnumbered displays and embedded diagrams and tables.
The challenge is excluded from the proof import graph. Its 43 holes are required to occur
only in the question file.

The latest successful or attempted clean run is described by
`.verification/ACCEPTANCE.json`. Its `run` points to the individual logs. Check the status
and the input digests together. The audit records the following files.

| File | Meaning |
|---|---|
| `AXIOM_AUDIT.log` | Raw complete multiline records from Lean, one per named declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. |
| `Types.log` and `Types.json` | Complete `#check @` output and its index. Universes, proofs and deep terms are printed. Truncations, unexpected records and missing entries fail the audit. |
| `Graph.jsonl` | One kernel declaration per line, followed by the entry count. Fields record the name, module, kind, type references, all direct references and transitive axioms. Follow references recursively to inspect a local proof. External constants are named at the edges. |
| `Numbered.log` | Type checks for 60 selected results and intermediate statements. |
| `PublicAPI.log` and `ReadResults.log` | Checks of [the two example files](../Examples). Successful examples need no printed output. |

The source inventory has 11,229 named declarations. It includes structures, constructors, projections, instances and aliases. Some projections and instances are proofs. The checker reads their kinds directly from the kernel. The declaration graph additionally includes generated helper declarations.

## Independent statements

```sh
lake comparator
```

This invokes Lake's comparator with the pinned [configuration](../comparator.json).
It builds the independent [challenge](../comparator/Challenge.lean) and the
[solution](../comparator/Solution.lean) in separate environments. Only the challenge has
expected placeholder warnings. The solution imports a copy of the exact definitions from
[ChallengeDefs](../HKOY/ChallengeDefs.lean). The definitions are included verbatim. Every comparison target is a theorem.
The comparator checks the theorem statements and the declarations reachable from their
types, checks allowed axioms and replays the solution with the default Lean kernel.

## All named proofs and six checkers

After the clean audit run

```sh
python3 scripts/replay.py
```

The default runs one checker at a time. `--jobs 6` is suitable on a large-memory host.
This command needs the pinned binary distribution with the six executables, a working C
toolchain for the guard, and permission for a 256 MiB process stack. The comparator and
kernel commands use real bubblewrap. The checker inputs and the toolchain are read-only.
The workspace is resolved from prepared dependencies with networking isolated.

The script exports every named proof and definition from `Solution` in one packet, including
all transitive type and proof dependencies. Unrelated declarations in imported libraries
are outside this export. An additional packet contains the independent challenge.
[PacketGuard](../Verification/PacketGuard.lean) uses the pinned official LeanExport parser,
`Lake.Check.checkAxioms` and `Lake.Check.compareAt`. It checks the theorem and definition lists by kind and checks every structure against its constructor. It also inspects axiom references in the entire packet. It rejects a missing theorem, a changed theorem type, a changed definition body and the use
of a placeholder proof. The guard is compiled with the pinned Lean compiler.

Lake runs its comparator on the saved packets, including the primitive checks and the
default Lean kernel. The other five executables run on exactly the same solution bytes.
They are Lean paranoid, lean4lean, Nanoda, con-leche and con-ron. Nanoda uses its main
thread with an enlarged process stack. The entire packet is checked. A separate input stream carries the complete argument list into the sandbox, where a single exporter process receives all roots. Neither sandbox
isolation nor proof coverage depends on this resource setting.

As a control each checker first receives the valid small closure of `LeanSF.HKOYEPositivity.MLQ.letter_blank`.
It then receives a copy in which exactly that proof has been replaced by its statement.
Success requires the original to pass and the altered packet to fail. Diagnostics are
recorded separately. A process abort gives less information than a reported type mismatch.
The lean4lean reader also receives a packet with a duplicate declaration, for which a
specific duplicate-name error is required.

Inspect `.verification/REPLAY.json`, its referenced run and the packet hashes. The conclusion
concerns the pinned source, build inputs and exported terms. Checking the source-to-paper
correspondence still requires reading the [semantic review](SEMANTICS.md). A local audit
does not establish the result of any hosted CI run.

## Maintaining the evidence

Use `python3 Verification/hygiene.py` for the source-only gate. The producer commands are
listed in [CONTRIBUTING](../CONTRIBUTING.md). Build outputs, downloaded dependencies, proof
packets and volatile logs belong outside the tracked tree. The checked-in workflow runs
the clean audit. The memory-intensive multi-kernel replay is a separate release check.
