module

public import Papers.HKOYEPositivity.UnsortedTerms
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # The strict arm bound and the sign of an unsorted hook factor -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Finset FiniteGeometric

variable {k : ℕ}

/-- The first column absent from the next row gives a one-cell leg at any strict drop. -/
theorem row_gap_cell (D : YoungDiagram) (i : ℕ) (hi : D.rowLen (i+1) < D.rowLen i) :
    let u := (i, D.rowLen (i+1))
    u ∈ D ∧ cellHeight D u = 1 ∧ cellArm D u + 1 = D.rowLen i - D.rowLen (i+1) := by
  have hu : (i, D.rowLen (i+1)) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr hi
  have hlo : i < D.colLen (D.rowLen (i+1)) := YoungDiagram.mem_iff_lt_colLen.mp hu
  have hhi : D.colLen (D.rowLen (i+1)) ≤ i+1 := by
    by_contra! he
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr he))
  exact ⟨hu, show D.colLen (D.rowLen (i+1)) - i = 1 by omega,
    show D.rowLen i - D.rowLen (i+1) - 1 + 1 = _ by omega⟩

/-- The adjacent row bound is equivalent to the strict arm bound on all cells. -/
theorem row_gap_iff_arm_lt (D : YoungDiagram) (k : ℕ) :
    (∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) ↔
    (∀ u ∈ D, cellArm D u < k * cellHeight D u) := by
  refine ⟨arm_lt_mul_leg D, ?_⟩
  intro h i
  by_cases hi : D.rowLen (i+1) < D.rowLen i
  · obtain ⟨hu, hL, ha⟩ := row_gap_cell D i hi
    have hs := h _ hu
    rw [hL, mul_one] at hs
    omega
  · omega

/-- When the arm exceeds kL the normalized unused factor is a negative
shifted geometric sum of positive length. -/
theorem unsortedHook_of_gt {K : Type} [Field K] (x : K) (hx : x ≠ 1)
    {D : YoungDiagram} {u : ℕ × ℕ} (h : k * cellHeight D u < cellArm D u) :
    unsortedHook x k D u = -(x ^ (k * cellHeight D u) *
      qInteger x (cellArm D u - k * cellHeight D u)) := by
  rw [unsortedHook, LowDegree.geometric_fraction x hx, ← mul_div_assoc,
    mul_sub, ← pow_add, Nat.add_sub_of_le h.le, mul_one, ← neg_div, neg_sub]

/-- Coefficientwise sign of the unused factor on its entire support. -/
theorem negative_shifted_coeff (b a j : ℕ) :
    (-(Polynomial.X ^ b * qInteger Polynomial.X (a-b)) : Polynomial ℤ).coeff j =
      if b ≤ j ∧ j < a then -1 else 0 := by
  rw [Polynomial.coeff_neg, qInteger, mul_sum, Polynomial.finsetSum_coeff]
  simp only [← pow_add, Polynomial.coeff_X_pow]
  by_cases hj : b ≤ j ∧ j < a
  · rw [ite_eq_left hj, sum_eq_single_of_mem (j-b) (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega)]
    · intro i _ hi
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hj, sum_eq_zero, neg_zero]
    intro i hi
    have := mem_range.mp hi
    rw [ite_eq_right (by omega)]

/-- The integer polynomial describing the negative factor realizes the actual quotient. -/
theorem negative_shifted_realize {K : Type} [Field K] (x : K) (hx : x ≠ 1)
    {D : YoungDiagram} {u : ℕ × ℕ} (h : k * cellHeight D u < cellArm D u) :
    Polynomial.eval₂RingHom (Int.castRingHom K) x
      (-(Polynomial.X ^ (k * cellHeight D u) *
        qInteger Polynomial.X (cellArm D u - k * cellHeight D u)) : Polynomial ℤ) =
      unsortedHook x k D u := by
  rw [unsortedHook_of_gt x hx h]
  simp only [map_neg, map_mul, map_pow, qInteger, map_sum, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X]

end LeanSF.HKOYEPositivity
