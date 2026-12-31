module

public import Papers.HKOYEPositivity.SmallDegrees
public import Papers.HKOYEPositivity.FixedBlocks
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Uniqueness and nonvanishing of integral Schur representatives

The polynomial parameters are independent before passing to the fraction
field. Substitution back into the two nested rational polynomial rings gives
a left inverse after extension of the integer coefficients.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate

open CoefficientField SymmetricFunction Separation

/-- The two variables are the generating indeterminates of the parameter ring. -/
noncomputable def parameterLift : Poly →+* ParameterPolynomial :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Int.castRingHom ParameterPolynomial) (MvPolynomial.X 0))
      (MvPolynomial.X 1)

/-- Extension to rational coefficients while retaining the two polynomial variables. -/
noncomputable def rationalCoefficients : Poly →+* Polynomial (Polynomial ℚ) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- Reinsert the variables in the same order as the two nested polynomial rings. -/
noncomputable def readParameters : ParameterPolynomial →+* Polynomial (Polynomial ℚ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) (fun i =>
    if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)

/-- Extending coefficients is the composite of polynomial insertion and readback. -/
theorem read_parameters_lift : readParameters.comp parameterLift = rationalCoefficients := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [readParameters, parameterLift, rationalCoefficients]
  · simp [readParameters, parameterLift, rationalCoefficients]

/-- The chosen realization differs from parameter insertion only by the fraction map. -/
theorem realize_eq_parameterLift :
    realize = (algebraMap ParameterPolynomial RationalFunction).comp parameterLift := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [realize, parameterLift, q, parameter]
  · simp [realize, parameterLift, t, parameter]

/-- The ordinary two-variable evaluation in the actual field is injective. -/
theorem realize_injective : Function.Injective realize := by
  rw [realize_eq_parameterLift]
  apply polynomialEmbedding_injective.comp
  intro p r h
  have he : rationalCoefficients p = rationalCoefficients r := by
    rw [← read_parameters_lift]
    exact congrArg readParameters h
  exact Polynomial.map_injective _ (Polynomial.map_injective _ (Int.cast_injective (α := ℚ))) he

/-- Integral representatives are unique in all degrees whenever they exist. -/
theorem representative_unique {n : ℕ} {μ ν : Nat.Partition n} {p r : Poly}
    (hp : realize p = hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν))
    (hr : realize r = hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν)) :
    p = r := realize_injective (hp.trans hr.symm)

/-- In the checked degrees, being a representative determines the polynomial explicitly. -/
theorem representative_iff {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) (p : Poly) :
    realize p = hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ↔
      p = integralSchur μ ν := by
  rw [← realize_integralSchur hn, realize_injective.eq_iff]

/-- The actual pairing vanishes precisely when its Laurent table coefficient vanishes. -/
theorem schur_zero_iff {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) = 0 ↔
      ((tableByDegree n).row (partitionRows μ)).laurent (partitionRows ν) = 0 := by
  rw [← realize_integralSchur hn, ← integralSchur_laurent hn]
  exact Iff.trans ((realize_injective.eq_iff' (map_zero realize))) <|
    (extend_injective.eq_iff' (map_zero extendCoeffs)).symm

end LeanSF.HKOYEPositivity.Certificate
