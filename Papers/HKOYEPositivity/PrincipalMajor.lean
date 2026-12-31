module

public import SymmetricFunctions.Core.MacdonaldEvaluation
public import Papers.QtKostka.PrincipalEvaluation
public import Papers.QtKostka.CutEquivalence
public import Papers.QtKostka.BlockSeries
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # The q-hook quotient and the major index on standard Young tableaux -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction QtKostka
open scoped Classical

/-- The major index is the sum of the one-based descents of the standard tableau. -/
noncomputable def tableauMajor {n : ℕ} {μ : Nat.Partition n} (x : SYT μ) : ℕ :=
  descentMajor (n := n) (tableauDes x)

/-- The hook quotient in the single-row case is the generating function of the
major index over all standard Young tableaux of the prescribed shape. -/
theorem tableauHookQuotient_major {n : ℕ} (μ : Nat.Partition n) :
    tableauHookQuotient μ = ∑ x : SYT μ, q ^ tableauMajor x := by
  apply tableauHookQuotient_eq_sum_descent μ (fun x : SYT μ => tableauDes x)
  intro b hb
  refine ⟨fun x => blockSeries q⁻¹ n (b - (tableauDes x).card), ?_, ?_⟩
  · change principalEval q⁻¹ b (schur RationalFunction μ) = _
    rw [principalEval_cutSeries]
    apply Finset.sum_congr rfl
    intro x _
    have hc := Finset.card_le_univ (tableauDes x)
    rw [Fintype.card_fin] at hc
    exact cutSeries_eq q⁻¹ n (A := tableauDes x) (b := b) (by omega)
  · intro x
    exact blockSeries_mul q⁻¹ n (b - (tableauDes x).card)

/-- In particular the single-row quotient is a polynomial in q with natural coefficients. -/
theorem tableauHookQuotient_polynomial {n : ℕ} (μ : Nat.Partition n) :
    ∃ f : Polynomial ℕ, Polynomial.eval₂ (Nat.castRingHom RationalFunction) q f =
      tableauHookQuotient μ := by
  refine ⟨∑ x : SYT μ, Polynomial.X ^ tableauMajor x, ?_⟩
  rw [tableauHookQuotient_major]
  change Polynomial.eval₂RingHom (Nat.castRingHom RationalFunction) q _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [map_pow]
    exact congrArg (· ^ tableauMajor x) (Polynomial.eval₂_X _ _)

end LeanSF.HKOYEPositivity
