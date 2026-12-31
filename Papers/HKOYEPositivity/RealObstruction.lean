module

public import Papers.HKOYEPositivity.PositivePower
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Supplementary examples from an earlier draft on positive powers

A genuine Macdonald coefficient in degree three is negative after division
for every real 1 < k < 2 and every real 0 < x < 1. The bivariate polynomial
is evaluated directly, without a specialization of the entire function field.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Certificate

/-- In a single row the column coefficient has consecutive q-powers. -/
theorem row_column_coefficient (n : ℕ) :
    hallForm RationalFunction (macdonaldJ (Nat.Partition.indiscrete n))
      (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) =
      ∏ j ∈ Finset.range n, (q^j-t) := by
  rw [macdonaldJ_singleColumn, partitionDiagram_indiscrete, rectangleDiagram,
    Finset.prod_product]
  simp

/-- The two summands of the degree-two Schur coefficient in an earlier draft. -/
theorem schur_two_terms :
    hallForm RationalFunction (macdonaldJ (Nat.Partition.indiscrete 2))
      (schur RationalFunction (Nat.Partition.indiscrete 2).conjugate) =
      (1-t)*(1-q*t) + (q-1)*(1-t)*(1+t) := by
  rw [row_column_coefficient, Finset.prod_range_succ, Finset.prod_range_one]
  ring

/-- At the specialization x^k the summands in this formula have opposite signs. -/
theorem schur_two_signs {x : ℝ} (hx : 0 < x) (hx' : x < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < (1-x^k)*(1-x*x^k) ∧ (x-1)*(1-x^k)*(1+x^k) < 0 := by
  have e := pow_lt_one₀ hx.le hx' (show k ≠ 0 by omega)
  have h : x*x^k < 1 := (mul_lt_of_lt_one_left (pow_pos hx k) hx').trans e
  exact ⟨mul_pos (sub_pos.mpr e) (sub_pos.mpr h),
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hx') (sub_pos.mpr e))
      (add_pos one_pos (pow_pos hx _))⟩

/-- A polynomial representative over the integers, before any real substitution. -/
noncomputable def rowThreeColumn : Certificate.Poly :=
  let Q := Polynomial.C (Polynomial.X : Polynomial ℤ)
  let T := (Polynomial.X : Certificate.Poly)
  (1-T)*(Q-T)*(Q^2-T)

/-- The cubic is the actual degree-three coefficient. -/
theorem rowThreeColumn_realize :
    realize rowThreeColumn =
      hallForm RationalFunction (macdonaldJ (Nat.Partition.indiscrete 3))
        (schur RationalFunction (Nat.Partition.indiscrete 3).conjugate) := by
  rw [row_column_coefficient, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  simp only [rowThreeColumn, map_mul, map_sub, map_pow]
  simp [realize]

/-- Evaluation of two independent indeterminates at ordinary real values. -/
noncomputable def realSpecialization (x y : ℝ) : Certificate.Poly →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom ℝ) x) y

/-- The numerator factors have exactly one negative sign throughout the interval. -/
theorem rowThreeColumn_negative {x k : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hk : 1 < k) (hk' : k < 2) :
    realSpecialization x (x^k) rowThreeColumn < 0 := by
  have h : x^k < x := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt hx hx' hk
  have h' : x^(2 : ℕ) < x^k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_gt hx hx' (by simpa using hk')
  have he : realSpecialization x (x^k) rowThreeColumn = (1-x^k)*(x-x^k)*(x^2-x^k) := by
    simp only [rowThreeColumn, map_mul, map_sub, map_pow]
    simp [realSpecialization]
  rw [he]
  exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (h.trans hx')) (sub_pos.mpr h))
    (sub_neg.mpr h')

/-- The real-exponent extension fails throughout the earlier draft's open rectangle. -/
theorem real_exponent_obstruction :
    ∃ p : Certificate.Poly,
      realize p = hallForm RationalFunction (macdonaldJ (Nat.Partition.indiscrete 3))
        (schur RationalFunction (Nat.Partition.indiscrete 3).conjugate) ∧
      ∀ x k : ℝ, 0 < x → x < 1 → 1 < k → k < 2 →
        0 < (1-x)^3 ∧ realSpecialization x (x^k) p / (1-x)^3 < 0 := by
  refine ⟨rowThreeColumn, rowThreeColumn_realize, ?_⟩
  intro x k hx hx' hk hk'
  have hp := pow_pos (sub_pos.mpr hx') 3
  exact ⟨hp, div_neg_of_neg_of_pos (rowThreeColumn_negative hx hx' hk hk') hp⟩

end LeanSF.HKOYEPositivity
