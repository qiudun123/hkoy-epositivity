module

public import SymmetricFunctions.Core.MacdonaldEvaluation
public import SymmetricFunctions.Models.MacdonaldModes
public import Papers.QtKostka.OddFormula
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Stable Schur coefficients of the modified Macdonald functions -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- All diagram specializations of the stable interpolant beyond the prescribed
first-row threshold are integral bivariate polynomials. -/
theorem stableSchurInterpolant_integral_values {r : ℕ} (δ : Nat.Partition r)
    (D : YoungDiagram) (hD : r + partitionPaddedRow δ 0 ≤ D.card) :
    ∃ a : IntegralParameterPolynomial, integralParameterEmbedding a =
      diagramAlphabet D (stableSchurInterpolant δ) := by
  let μ := D.toPartition (n := D.card) rfl
  obtain ⟨p, hp, _⟩ := QtKostka.kostkaPositivity D.card (stablePartition δ hD) μ
  refine ⟨MvPolynomial.map (Nat.castRingHom ℤ) p, ?_⟩
  rw [integralParameterEmbedding_of_natural, hp, modifiedKostka_eq_hall,
    (hallForm_isSymm RationalFunction).eq, stableSchurInterpolant_apply]
  change scalarAlphabet (diagramB (YoungDiagram.ofPartition (D.toPartition rfl))) _ = _
  rw [YoungDiagram.ofPartition_toPartition]
  rfl

/-- The interpolant has coefficients in ℤ[q,q⁻¹,t,t⁻¹]. A single power of qt
clears all negative exponents, uniformly in the diagram and size. -/
theorem stableSchurInterpolant_integral {r : ℕ} (δ : Nat.Partition r) :
    HasIntegralLaurentCoefficients (stableSchurInterpolant δ) :=
  hasIntegralLaurentCoefficients_of_diagram_values _ _ (stableSchurInterpolant_integral_values δ)

/-- Garsia–Tesler stable evaluation, with integral Laurent coefficients
and every admissible first row, including the empty case. -/
theorem garsiaTesler {r : ℕ} (δ : Nat.Partition r) :
    ∃ K : Symmetric, HasIntegralLaurentCoefficients K ∧
      ∀ (n : ℕ) (hn : r + partitionPaddedRow δ 0 ≤ n) (μ : Nat.Partition n),
        hallForm RationalFunction (modifiedMacdonald μ)
          (schur RationalFunction (stablePartition δ hn)) =
          scalarAlphabet (partitionB μ) K :=
  ⟨stableSchurInterpolant δ, stableSchurInterpolant_integral δ,
    fun _ hn μ => stableSchurInterpolant_apply δ hn μ⟩

/-- Every Schur coordinate, for a fixed shape, has the same integral Laurent
interpolant for all modified Macdonald functions of that size. -/
theorem modifiedKostka_garsiaTesler {n : ℕ} (τ : Nat.Partition n) :
    ∃ K : Symmetric, HasIntegralLaurentCoefficients K ∧
      ∀ μ : Nat.Partition n, modifiedKostka τ μ = scalarAlphabet (partitionB μ) K := by
  obtain ⟨r, δ, hn, rfl, _, _⟩ := exists_stablePartition τ
  obtain ⟨K, hK, h⟩ := garsiaTesler δ
  refine ⟨K, hK, fun μ => ?_⟩
  rw [modifiedKostka_eq_hall, (hallForm_isSymm RationalFunction).eq, h n hn μ]

end LeanSF.HKOYEPositivity
