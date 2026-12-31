module

public import Papers.HKOYEPositivity.LowElementary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Five examples from an earlier draft for arbitrary positive integer k

All negative powers are evaluated only after passage to the ordinary
integral Schur polynomials. The field-valued formulas are valid at every
nonzero point other than one, in particular at the indeterminate q.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.LowDegree

open PathExamples SymmetricFunction FiniteGeometric

/-- The weight in the normalizing power can be computed from the listed rows. -/
theorem row_weight_list {n : ℕ} (μ : Nat.Partition n) :
    rowWeight (YoungDiagram.ofPartition μ) =
      ((partitionRows μ).zipIdx.map fun v => (v.2 + 1)*v.1).sum := by
  rw [rowWeight, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range,
    partitionRows, Certificate.rowLens_zipIdx, List.map_map]
  rfl

/-- The five exact powers of q in the normalization. -/
theorem small_weights :
    rowWeight (YoungDiagram.ofPartition part2) = 2 ∧
    rowWeight (YoungDiagram.ofPartition part11) = 3 ∧
    rowWeight (YoungDiagram.ofPartition part3) = 3 ∧
    rowWeight (YoungDiagram.ofPartition part21) = 4 ∧
    rowWeight (YoungDiagram.ofPartition part111) = 6 := by
  simp only [row_weight_list, shape2, shape11, shape3, shape21, shape111]
  decide +kernel

variable {K : Type*} [Field K]

/-- The normalization of the introduction, using the polynomial lift of J. -/
noncomputable def negativeAt {n : ℕ} (μ : Nat.Partition n) (hn : n ≤ 9) (x : K) (k : ℕ) :
    SymmetricFunction K :=
  (x^(k*rowWeight (YoungDiagram.ofPartition μ))/(x-1)^n) • integralAt μ hn x ((x^k)⁻¹)

/-- The quotient formula for the finite q-integer, including length zero. -/
theorem geometric_fraction (x : K) (hx : x ≠ 1) (k : ℕ) :
    qInteger x k = (x^k-1)/(x-1) := by
  apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
  rw [mul_comm, qInteger, mul_geom_sum]

/-- The abbreviated factor x[k-1] also has a formula without natural subtraction. -/
theorem previous_fraction (x : K) (hx : x ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    x * qInteger x (k-1) = (x^k-x)/(x-1) := by
  rw [geometric_fraction _ hx, ← mul_div_assoc, mul_sub, mul_one, ← pow_succ',
    Nat.sub_add_cancel hk]

/-- The row of length two. -/
theorem negative_two (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    negativeAt part2 (by decide) x k =
      qInteger x (2*k) • elementary K 2 +
      (x*qInteger x k*qInteger x (k-1)) • (elementary K 1 ^ 2) := by
  rw [negativeAt, small_weights.1, integral_two, smul_add, smul_smul, smul_smul,
    mul_right_comm x (qInteger x k), previous_fraction _ h1 hk,
    geometric_fraction _ h1, geometric_fraction _ h1, Nat.mul_comm 2 k, pow_mul]
  congr 1 <;> congr 1 <;> field_simp

/-- The column of length two. -/
theorem negative_eleven (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) (k : ℕ) :
    negativeAt part11 (by decide) x k =
      (qInteger x k*qInteger x (2*k)) • elementary K 2 := by
  rw [negativeAt, small_weights.2.1, integral_eleven, smul_smul,
    geometric_fraction _ h1, geometric_fraction _ h1, Nat.mul_comm 2 k, pow_mul, pow_mul]
  congr 1
  field_simp

/-- The hook (2,1), with the lower endpoint k=1. -/
theorem negative_twenty_one (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    negativeAt part21 (by decide) x k =
      (qInteger x k*qInteger x (3*k)) • elementary K 3 +
      (x*(qInteger x k)^2*qInteger x (2*k-1)) • (elementary K 2 * elementary K 1) := by
  rw [negativeAt, small_weights.2.2.2.1, integral_twenty_one, smul_add, smul_smul, smul_smul,
    mul_right_comm x ((qInteger x k)^2), previous_fraction _ h1 (show 1 ≤ 2*k by omega),
    geometric_fraction _ h1, geometric_fraction _ h1, Nat.mul_comm 2 k, Nat.mul_comm 3 k,
    pow_mul, pow_mul, pow_mul]
  congr 1 <;> congr 1 <;> field_simp

/-- The column of length three. -/
theorem negative_column_three (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) (k : ℕ) :
    negativeAt part111 (by decide) x k =
      (qInteger x k*qInteger x (2*k)*qInteger x (3*k)) • elementary K 3 := by
  rw [negativeAt, small_weights.2.2.2.2, integral_column_three, smul_smul,
    geometric_fraction _ h1, geometric_fraction _ h1, geometric_fraction _ h1,
    Nat.mul_comm 2 k, Nat.mul_comm 3 k, pow_mul, pow_mul, pow_mul]
  congr 1
  field_simp

/-- The row of length three, including the exact cubic quotient. -/
theorem negative_three (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    negativeAt part3 (by decide) x k =
      (qInteger x 2*qInteger x (3*k)) • elementary K 3 +
      (x*qInteger x k*qInteger x (k-1)*(1+2*x+2*x^k+x^(k+1))) •
        (elementary K 2 * elementary K 1) +
      ((x^k-1)*(x^k-x)*(x^k-x^2)/(x-1)^3) • (elementary K 1 ^ 3) := by
  rw [negativeAt, small_weights.2.2.1, integral_three, smul_add, smul_add, smul_smul,
    smul_smul, smul_smul, mul_right_comm x (qInteger x k), previous_fraction _ h1 hk,
    show qInteger x 2 = 1+x by simp [qInteger_succ],
    geometric_fraction _ h1, geometric_fraction _ h1,
    Nat.mul_comm 3 k, pow_mul, pow_succ x k]
  congr 1
  · congr 1 <;> congr 1 <;> field_simp
    ring
  · congr 1
    field_simp

end LeanSF.HKOYEPositivity.LowDegree
