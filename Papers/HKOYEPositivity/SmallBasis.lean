module

public import Papers.HKOYEPositivity.HookExamples
public import Papers.HKOYEPositivity.JackExamples
import Mathlib.Tactic.Ring

/-! # The elementary forms of the Schur basis through degree three

All five polynomial identities are established in the stable ring over
an arbitrary commutative coefficient ring using the Jacobi--Trudi matrix.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.LowDegree

open PathExamples SymmetricFunction Finset

variable (R : Type*) [CommRing R]

/-- The initial elementary-complete convolution through all required degrees. -/
theorem small_complete :
    complete R 1 = elementary R 1 ∧
    complete R 2 = elementary R 1 ^ 2 - elementary R 2 ∧
    complete R 3 =
      elementary R 1 ^ 3 - 2 * (elementary R 2 * elementary R 1) + elementary R 3 := by
  have h1 := elementary_complete_convolution_succ R 0
  have h2 := elementary_complete_convolution_succ R 1
  have h3 := elementary_complete_convolution_succ R 2
  rw [show antidiagonal (0+1 : ℕ) = {(0,1),(1,0)} by decide +kernel,
    sum_insert (by decide), sum_singleton] at h1
  rw [show antidiagonal (1+1 : ℕ) = {(0,2),(1,1),(2,0)} by decide +kernel,
    sum_insert (by decide), sum_insert (by decide), sum_singleton] at h2
  rw [show antidiagonal (2+1 : ℕ) = {(0,3),(1,2),(2,1),(3,0)} by decide +kernel,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton] at h3
  have e1 : complete R 1 = elementary R 1 := by
    simpa [sub_eq_add_neg, ← sub_eq_zero] using h1
  have e2 : complete R 2 = elementary R 1 ^ 2 - elementary R 2 := by
    simp [e1] at h2 ⊢
    linear_combination h2
  refine ⟨e1, e2, ?_⟩
  simp [e1, e2, pow_succ] at h3 ⊢
  linear_combination h3

/-- The row Schur coordinate in degree two. -/
theorem s_two : schur R part2 = elementary R 1 ^ 2 - elementary R 2 := by
  rw [show part2 = Nat.Partition.indiscrete 2 from Nat.Partition.ext rfl,
    schur_indiscrete, (small_complete R).2.1]

/-- The column Schur coordinate in degree two. -/
theorem s_eleven : schur R part11 = elementary R 2 := by
  have hx : partitionRows part11 = [1,1] := rows_eq rfl (by decide)
  have hl : partitionLength part11 ≤ 2 := partitionLength_le_degree _
  rw [← det_jacobiTrudiMatrixAt R _ 2 hl, Matrix.det_fin_two]
  simp [jacobiTrudiMatrixAt, row_at, hx, wordRow, completeInt, (small_complete R).1, (small_complete R).2.1]
  ring

/-- The row Schur coordinate in degree three. -/
theorem s_three : schur R part3 =
    elementary R 1 ^ 3 - 2 * (elementary R 2 * elementary R 1) + elementary R 3 := by
  rw [show part3 = Nat.Partition.indiscrete 3 from Nat.Partition.ext rfl,
    schur_indiscrete, (small_complete R).2.2]

/-- The hook Schur coordinate in degree three. -/
theorem s_twenty_one : schur R part21 =
    elementary R 2 * elementary R 1 - elementary R 3 := by
  have hx : partitionRows part21 = [2,1] := rows_eq rfl (by decide)
  have hl : partitionLength part21 ≤ 2 := by
    rw [partitionLength_eq_card]
    decide +kernel
  rw [← det_jacobiTrudiMatrixAt R _ 2 hl, Matrix.det_fin_two]
  simp [jacobiTrudiMatrixAt, row_at, hx, wordRow, completeInt, (small_complete R).1, (small_complete R).2.1, (small_complete R).2.2]
  ring

/-- The column Schur coordinate in degree three. -/
theorem s_column_three : schur R part111 = elementary R 3 := by
  have hx : partitionRows part111 = [1,1,1] := rows_eq rfl (by decide)
  have hl : partitionLength part111 ≤ 3 := partitionLength_le_degree _
  rw [← det_jacobiTrudiMatrixAt R _ 3 hl, Matrix.det_fin_three]
  simp [jacobiTrudiMatrixAt, row_at, hx, wordRow, completeInt, (small_complete R).1, (small_complete R).2.1, (small_complete R).2.2]
  ring

end LeanSF.HKOYEPositivity.LowDegree
