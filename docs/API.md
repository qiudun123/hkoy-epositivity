# Reading the formal results

Use `Papers.HKOYEPositivity.Main` for the paper results. For smaller algebraic arguments, import an individual public module under `SymmetricFunctions.Core` or `SymmetricFunctions.Models`. Both styles are exercised by [public library examples](../Examples/PublicAPI.lean) and [paper examples](../Examples/ReadResults.lean).

```lean
import Papers.HKOYEPositivity.Main

open LeanSF LeanSF.SymmetricFunction LeanSF.CoefficientField LeanSF.HKOYEPositivity

#check (hkoy : ElementaryPositivity)
#check (wilson : WilsonPositivity)
#check (normalizedF_paths : NormalizedPaths)
#check (normalizedF_eq_iff_shifted : ShiftCriterion)
#check (row_gap_iff_arm_lt : RowGapCriterion)
#check (positiveElementary_reciprocal : ReflectedCoefficients)
#check (positiveElementary_unimodal : FiniteUnimodality)
```

A partition has type `Nat.Partition n`, so the two labels already have a common size. The symbol `q` in this example belongs to `RationalFunction`, the fraction field in two independent parameters. A conclusion with `∃! p : Polynomial ℕ` supplies both the natural polynomial and its uniqueness. The path formula also gives a concrete finite expression for this witness.

- [Main](../Papers/HKOYEPositivity/Main.lean) contains the named propositions used in the [type guards](../Verification/HKOYBaseline.lean).
- [NormalizedVector](../Papers/HKOYEPositivity/NormalizedVector.lean) connects the independent formula to the negative-power specialization.
- [Rearrangement](../Papers/HKOYEPositivity/Rearrangement.lean) proves both directions of Lemma 5.1. [CellCriterion](../Papers/HKOYEPositivity/CellCriterion.lean) proves Lemma 5.3.
- [ConcludingReciprocity](../Papers/HKOYEPositivity/ConcludingReciprocity.lean) gives the reflected coefficients and the vanishing beyond the span for all positive exponents.
- [SpectrumSummary](../Papers/HKOYEPositivity/SpectrumSummary.lean) proves weak unimodality for every pair of partitions of size at most eleven and every exponent from one through five. The [examples](../Examples/ReadResults.lean) specialize this to both upper endpoints.

## Earlier draft supplement

The following entry points are retained for reuse. The block conjecture belongs to an earlier draft. The general Schur quotient still appears as equation (2).

- [PositivePower](../Papers/HKOYEPositivity/PositivePower.lean) defines the two open statements. Its implication theorem takes an expansion as input.
- [PositiveQuotient](../Papers/HKOYEPositivity/PositiveQuotient.lean) identifies the divisibility formulation with the original quotient and proves it through degree nine.
- [HistoricalDivisions](../Papers/HKOYEPositivity/HistoricalDivisions.lean) gives the nonzero support and exhaustive division theorem for the reconstructed certificates.

For a different starting point, look up a statement in the [manuscript index](MANUSCRIPT.md). A claim may use several declarations, each linked at its actual definition.
