module

public import Papers.HKOYEPositivity.QueueTwo
import Mathlib.Tactic.Ring

/-! # Direct checks of exchange, rotation and specializations in two columns -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP MvPolynomial

variable {K : Type*} [Field K] {q t : K}

theorem two_T_terms (q : K) :
    T q 0 (X 0 ^ 2) = X 1 ^ 2 + (1-q) • (X 0 * X 1) ∧
    T q 0 (X 0 * X 1) = q • (X 0 * X 1) := by
  constructor
  · simpa using T_power q 0 2 (by decide)
  · apply T_symmetric
    rw [map_mul, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

theorem two_T_expand (h : Admissible q t) :
    T q 0 (realize (queues q t [2,0])) =
      X 1 ^ 2 + (1-q + q*t*(1-q)/(1-q*t)) • (X 0 * X 1) := by
  rw [(two_polynomials h).1, map_add, map_smul, (two_T_terms q).1, (two_T_terms q).2,
    smul_smul, add_assoc, ← add_smul]
  congr 2
  ring

theorem two_nonzero (h : Admissible q t) : 1 - q*t ≠ 0 := by
  simpa [mul_comm q] using h.2 1 (by decide) 1

theorem two_T (h : Admissible q t) :
    T q 0 (realize (queues q t [2,0])) = realize (queues q t [0,2]) := by
  rw [two_T_expand h, (two_polynomials h).2.2, add_div' _ _ _ (two_nonzero h)]
  congr 3
  ring

theorem two_R (h : Admissible q t) :
    aeval (rotatedVar t 1) (realize (queues q t [0,2])) = realize (queues q t [2,0]) := by
  have e₀ := aeval_rotated_mon t 0 [2]
  have e₁ := aeval_rotated_mon t 1 [1]
  simp only [List.length_cons, List.length_nil] at e₀ e₁
  rw [(two_vectors h).2.2, map_add, map_smul, realize_Z, realize_Z, map_add, map_smul,
    e₀, e₁, pow_zero, one_smul, pow_one, smul_smul,
    (two_vectors h).1, map_add, map_smul, realize_Z, realize_Z, div_mul_eq_mul_div,
    mul_comm (1-q)]
  rfl

theorem two_at_one (h : Admissible 1 t) :
    realize (queues 1 t [2,0]) = X 0 ^ 2 ∧
    realize (queues 1 t [1,1]) = X 0 * X 1 ∧
    realize (queues 1 t [0,2]) = X 1 ^ 2 := by
  simp [queues_one h, realize_Z, mon_two]

theorem two_single_column (h : Admissible q t) :
    realize (queues q t [2]) = X 0 ^ 2 := by
  have he : catalog [2] = [[([1],[[]]),([0],[])]] := rfl
  rw [queues_catalog h, he]
  simp [displayVector, displayWeight, rowProduct, weight, displayCounts, stack, occupied,
    realize_Z, mon_eq_prod, List.toFinsupp_apply]

theorem two_delete (h : Admissible q t) :
    aeval (deletedVar 1) (realize (queues q t [2,0])) = realize (queues q t [2]) ∧
    aeval (deletedVar 1) (realize (queues q t [0,2])) = (0 : MvPolynomial ℕ K) := by
  simp [(two_polynomials h).1, (two_polynomials h).2.2, two_single_column h, deletedVar]

theorem two_raise (h : Admissible q t) :
    realize (queues q t [0,0]) = 1 ∧
    realize (queues q t [1,1]) = X 0 * X 1 * realize (queues q t [0,0]) := by
  simp [queues_zero q t (show [0,0].sum = 0 from rfl), realize_Z, mon_two, (two_polynomials h).2.1]


end LeanSF.HKOYEPositivity.MLQ
