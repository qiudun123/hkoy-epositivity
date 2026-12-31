# Architecture

The [proof guide](PROOF.md) follows the mathematics. This page follows the Lean imports. The proof side starts at [`Solution`](../comparator/Solution.lean), which imports [`HKOY.Bridge`](../HKOY/Bridge.lean). For a narrower entry point, import the file containing the theorem you want.

## Where the definitions live

| Location | Role |
|---|---|
| [SymmetricFunctions](../SymmetricFunctions) | The underlying graded algebra, finite alphabets, bases, pairings, plethysm, Macdonald operators, and integer polynomial comparison lemmas. |
| [Papers/QtKostka](../Papers/QtKostka) | Earlier proofs used for the Kostka inputs, branching, principal evaluation and changes of basis. |
| [Papers/HKOYEPositivity](../Papers/HKOYEPositivity) | The mathematical development for revision 5 and the earlier draft supplement. Most statements use the namespace `LeanSF.HKOYEPositivity`. |
| [HKOY](../HKOY) | The independent definitions and proofs that relate them to the implemented objects. The equivalence lemmas are in `HKOY.Bridge`. |
| [comparator](../comparator) | Question and answer files with the same theorem names in `HKOY.Challenge`, loaded separately. The [configuration](../comparator.json) records their order. |
| [Verification](../Verification) and [audit](../audit) | Source inventory, manuscript mapping, dependency inspection, and generated queries about types and axioms. |

The symmetric-function library has no paper imports. Its Core and Models entry points expose the results needed by the papers. The QtKostka inputs carry their proof dependencies. The HKOY development uses both layers.

## Three ways to follow a proof

**From the manuscript.** Locate a statement in the [manuscript index](MANUSCRIPT.md), then look up its Lean name in [Declarations.json](../Verification/Declarations.json). A definition of type `Prop` may name the goal. Follow the theorem establishing that proposition, including any hypotheses in the theorem type.

**From a Lean result.** Start at [NormalizedVector](../Papers/HKOYEPositivity/NormalizedVector.lean) for `hkoy` or [ASEPIdentity](../Papers/HKOYEPositivity/ASEPIdentity.lean) for `elementary_pathSum`. The former works with the normalized specialization. The latter instantiates the recurrence with the inverse coefficients of the actual queue basis. For finite results, [SpectrumSummary](../Papers/HKOYEPositivity/SpectrumSummary.lean) assembles the elementary unimodality proofs and [SmallDegrees](../Papers/HKOYEPositivity/SmallDegrees.lean) assembles the supplementary Schur block proofs.

**From a comparison target.** Read the predicates in [Challenge](../comparator/Challenge.lean), then the statement with the same name in [Solution](../comparator/Solution.lean). The definitions in [ChallengeDefs](../HKOY/ChallengeDefs.lean) mirror the question's Mathlib-only definitions. The solution can use the project through the bridges. The question file contains the comparison placeholders and is excluded from the proof imports.

| Bridge | Identification |
|---|---|
| [OrdinaryBridge](../HKOY/OrdinaryBridge.lean) | Stable functions from finite alphabets, scalar products and the ordinary and integral Macdonald families |
| [SpecializationAux](../HKOY/SpecializationAux.lean) and [SpecializationBridge](../HKOY/SpecializationBridge.lean) | Integral representatives, evaluations, the normalized vector and its sorted shape |
| [RevisedEvaluation](../HKOY/RevisedEvaluation.lean) | Modified form, diagram substitution and the unique stable Schur interpolant |
| [PathBridge](../HKOY/PathBridge.lean) and [LimitBridge](../HKOY/LimitBridge.lean) | Relational paths, their weights, marked counts and real limits |
| [RevisedBridge](../HKOY/RevisedBridge.lean) | Split existence, cell order, polynomial witnesses, the Jack product and signed positive-power sums |
| [BlockBridge](../HKOY/BlockBridge.lean) and [RestrictedBridge](../HKOY/RestrictedBridge.lean) | Supplementary Laurent expansions and prescribed leg multiplicities |

## Scope of a build

[Lake](../lakefile.toml) separates the proof targets from the question target. Compiling the proofs, comparing the independently specified theorem statements, and replaying proof dependencies are separate operations. The [verification guide](VERIFICATION.md) describes how to run them. The [semantic guide](SEMANTICS.md) explains what still requires mathematical reading, including the distinction between a conditional implication and an existence assertion.

Historical module names such as [SectionSevenExtras](../Papers/HKOYEPositivity/SectionSevenExtras.lean) preserve the import interface. This file concerns the **earlier draft supplement**. The numbered sections of revision 5 end at Section 6.
