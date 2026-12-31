module

public import Papers.HKOYEPositivity.IntegralBackground
public import Papers.HKOYEPositivity.BlockCases
public import Mathlib.RingTheory.PowerSeries.Inverse
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Boundary conditions in the earlier draft's block argument

In the single-column case, separating the origin from the product
uses positive degree. The final product and both block conclusions
remain true in degree zero. We record all three empty values explicitly.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- The supplementary power-series argument for block divisibility over the integers. -/
theorem inverse_one_sub_series (n : ℕ) :
    ∃ g : PowerSeries ℤ, (1 - PowerSeries.X)^n * g = 1 := by
  have h : IsUnit (1 - PowerSeries.X : PowerSeries ℤ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  exact (h.pow n).exists_right_inv

/-- The empty diagram contains no possible distinguished corner. -/
theorem degree_zero_cells (μ : Nat.Partition 0) :
    (YoungDiagram.ofPartition μ).cells = ∅ :=
  Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition μ)

/-- At size zero the non-hook classification does not imply vanishing. -/
theorem degree_zero_nonhook (μ : Nat.Partition 0) :
    ¬ IsHookPartition μ ∧
      hallForm RationalFunction (oneMinusParameter 1 (schur RationalFunction μ))
        (schur RationalFunction (Nat.Partition.indiscrete 0).conjugate) = 1 := by
  have he : μ = (Nat.Partition.indiscrete 0).conjugate := by
    exact Nat.Partition.ext (by simp)
  refine ⟨fun h => (Nat.not_lt_of_ge (partitionLength_le_degree μ)) h.1, ?_⟩
  simp only [← he, schur_zero, map_one]
  simpa [schur_zero] using hallForm_schur_schur RationalFunction μ μ

/-- With the empty hook index set, the sum is zero and the empty product is one. -/
theorem degree_zero_hook_sum (μ : Nat.Partition 0) (w : RationalFunction) :
    (∑ r : Fin 0, (t ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) *
      tInversion (hallForm RationalFunction (modifiedMacdonald μ)
        (schur RationalFunction (hookPartition 0 r.val r.isLt)))) * w ^ r.val) ≠
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells.erase (0,0), (t^c.1 + q^c.2 * w) := by
  simp [degree_zero_cells]

/-- The final product includes the unit term in degree zero and has the empty
block product as its witness. -/
theorem degree_zero_column (μ : Nat.Partition 0) :
    hallForm RationalFunction (macdonaldJ μ)
      (schur RationalFunction (Nat.Partition.indiscrete 0).conjugate) = 1 ∧
    BlockCase μ (Nat.Partition.indiscrete 0).conjugate := by
  exact ⟨by rw [macdonaldJ_singleColumn, degree_zero_cells, Finset.prod_empty],
    BlockCase.column μ⟩

end LeanSF.HKOYEPositivity
