module

public import Papers.HKOYEPositivity.MacdonaldSpecialization
public import Papers.HKOYEPositivity.HookExamples
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Supplementary degree-two example under general parameter specialization

Identify the two direct hook computations with the uniform modified Kostka lift.
The resulting symmetric functions coincide on the diagonal even at zero. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.PathExamples

open CoefficientField SymmetricFunction

/-- The polynomial computed from the hooks is the uniform modified Kostka
representative, with the Schur index first in the latter. -/
theorem degreeTwoLift_eq_modifiedKostkaPolynomial (μ ν : Nat.Partition 2) :
    degreeTwoLift μ ν = modifiedKostkaPolynomial ν μ := by
  apply polynomialEmbedding_injective
  rw [degree_two_lift, modifiedKostkaPolynomial_spec, modifiedKostka_eq_hall,
    (hallForm_isSymm RationalFunction).eq]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The two full degree-two Schur expansions commute with specialization. -/
theorem modified_two_at (x y : R) :
    modifiedMacdonaldAt part2 x y = schur R part2 + x • schur R part11 ∧
    modifiedMacdonaldAt part11 x y = schur R part2 + y • schur R part11 := by
  have h : part11 ≠ part2 := by decide +kernel
  have hn : part2 ∉ ({part11} : Finset (Nat.Partition 2)) := by decide +kernel
  simp only [modifiedMacdonaldAt, map_modifiedMacdonaldPolynomial, degree_two_univ,
    Finset.sum_insert hn, Finset.sum_singleton, ← degreeTwoLift_eq_modifiedKostkaPolynomial,
    degreeTwoLift, ite_true, ite_eq_right h, evalParameters_X, map_one, one_smul]
  exact ⟨rfl,rfl⟩

/-- Equality of the two full symmetric functions on t=q, including at q=0. -/
theorem modified_two_at_diagonal (x : R) :
    modifiedMacdonaldAt part2 x x = modifiedMacdonaldAt part11 x x :=
  (modified_two_at x x).1.trans (modified_two_at x x).2.symm

end LeanSF.HKOYEPositivity.PathExamples
