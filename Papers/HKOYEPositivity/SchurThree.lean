module

public import Papers.HKOYEPositivity.SmallDegrees
public import Papers.HKOYEPositivity.BlockExamples
public import Papers.HKOYEPositivity.SortedExamples
public import Papers.HKOYEPositivity.JackExamples
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Complete low-degree Schur coordinates of the integral Macdonald form

We compare all entries, including zero coefficients, to their small factored
integer polynomials. Their realization is the actual Hall pairing.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.LowDegree

open PathExamples Certificate CoefficientField SymmetricFunction

/-- Shape of the partition (2). -/
theorem shape2 : partitionRows part2 = [2] := rows_eq rfl (by decide)

/-- Shape of the partition (1,1). -/
theorem shape11 : partitionRows part11 = [1,1] := rows_eq rfl (by decide)

/-- Shape of the partition (3). -/
theorem shape3 : partitionRows part3 = [3] := rows_eq rfl (by decide)

/-- Shape of the partition (2,1). -/
theorem shape21 : partitionRows part21 = [2,1] := rows_eq rfl (by decide)

/-- Shape of the partition (1,1,1). -/
theorem shape111 : partitionRows part111 = [1,1,1] := rows_eq rfl (by decide)

/-- The (2), (2) entry over the integer polynomial ring. -/
theorem polynomial2_2 : integralSchur part2 part2 = (1-qVar*tVar)*(1-tVar) := by
  rw [integralSchur, shape2]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 2) [2] [2])
    (q := ((binomial 1 1).mul (binomial 0 1))) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.mul_poly, binomial_poly_vars]

/-- The (2), (1,1) entry over the integer polynomial ring. -/
theorem polynomial2_11 : integralSchur part2 part11 = (1-tVar)*(qVar-tVar) := by
  rw [integralSchur, shape2, shape11]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 2) [2] [1,1])
    (q := ((binomial 0 1).mul (qMinusT 1))) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.mul_poly, binomial_poly_vars, qMinusT_poly]

/-- The (1,1), (1,1) entry over the integer polynomial ring. -/
theorem polynomial11_11 : integralSchur part11 part11 = (1-tVar)*(1-tVar^2) := by
  rw [integralSchur, shape11]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 2) [1,1] [1,1])
    (q := ((binomial 0 1).mul (binomial 0 2))) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.mul_poly, binomial_poly_vars]

/-- The (1,1), (2) entry over the integer polynomial ring. -/
theorem polynomial11_2 : integralSchur part11 part2 = 0 := by
  rw [integralSchur, shape11, shape2]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 2) [1,1] [2])
    (q := Expr.atom 0 0 0) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.atom]

/-- The (3), (3) entry over the integer polynomial ring. -/
theorem polynomial3_3 : integralSchur part3 part3 = (1-qVar^2*tVar)*(1-qVar*tVar)*(1-tVar) := by
  rw [integralSchur, shape3]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [3] [3])
    (q := (((binomial 2 1).mul (binomial 1 1)).mul (binomial 0 1))) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.mul_poly, binomial_poly_vars]

/-- The (3), (2,1) entry over the integer polynomial ring. -/
theorem polynomial3_21 : integralSchur part3 part21 = (1+qVar)*(1-qVar*tVar)*(1-tVar)*(qVar-tVar) := by
  rw [integralSchur, shape3, shape21]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [3] [2,1])
    (q := (((((Expr.atom 1 0 0).add (Expr.atom 1 1 0)).mul (binomial 1 1)).mul (binomial 0 1)).mul (qMinusT 1))) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.mul_poly, Expr.add_poly, binomial_poly_vars, qMinusT_poly, atom_one_poly]

/-- The (3), (1,1,1) entry over the integer polynomial ring. -/
theorem polynomial3_111 : integralSchur part3 part111 = (1-tVar)*(qVar-tVar)*(qVar^2-tVar) := by
  rw [integralSchur, shape3, shape111]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [3] [1,1,1])
    (q := (((binomial 0 1).mul (qMinusT 1)).mul (qMinusT 2))) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.mul_poly, binomial_poly_vars, qMinusT_poly]

/-- The (2,1), (2,1) entry over the integer polynomial ring. -/
theorem polynomial21_21 : integralSchur part21 part21 = (1-tVar)^2*(1-qVar*tVar^2) := by
  rw [integralSchur, shape21]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [2,1] [2,1])
    (q := (((binomial 0 1).mul (binomial 0 1)).mul (binomial 1 2))) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.mul_poly, binomial_poly_vars, sq]

/-- The (2,1), (1,1,1) entry over the integer polynomial ring. -/
theorem polynomial21_111 : integralSchur part21 part111 = (1-tVar)*(qVar-tVar)*(1-tVar^2) := by
  rw [integralSchur, shape21, shape111]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [2,1] [1,1,1])
    (q := (((binomial 0 1).mul (qMinusT 1)).mul (binomial 0 2))) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.mul_poly, binomial_poly_vars, qMinusT_poly]

/-- The (1,1,1), (1,1,1) entry over the integer polynomial ring. -/
theorem polynomial111_111 : integralSchur part111 part111 = (1-tVar)*(1-tVar^2)*(1-tVar^3) := by
  rw [integralSchur, shape111]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [1,1,1] [1,1,1])
    (q := (((binomial 0 1).mul (binomial 0 2)).mul (binomial 0 3))) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.mul_poly, binomial_poly_vars]

/-- The (2,1), (3) entry over the integer polynomial ring. -/
theorem polynomial21_3 : integralSchur part21 part3 = 0 := by
  rw [integralSchur, shape21, shape3]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [2,1] [3])
    (q := Expr.atom 0 0 0) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.atom]

/-- The (1,1,1), (2,1) entry over the integer polynomial ring. -/
theorem polynomial111_21 : integralSchur part111 part21 = 0 := by
  rw [integralSchur, shape111, shape21]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [1,1,1] [2,1])
    (q := Expr.atom 0 0 0) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.atom]

/-- The (1,1,1), (3) entry over the integer polynomial ring. -/
theorem polynomial111_3 : integralSchur part111 part3 = 0 := by
  rw [integralSchur, shape111, shape3]
  have h := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [1,1,1] [3])
    (q := Expr.atom 0 0 0) (bits := 32) (stride := 8) (by decide +kernel)
  rw [h]
  simp [Expr.atom]

/-- The two independent variables specialize to the parameters in the coefficient field. -/
theorem realize_qVar : realize qVar = q := by simp [realize, qVar]

/-- The independent outer variable specializes to t. -/
theorem realize_tVar : realize tVar = t := realize_t

/-- Schur coefficient of shape (2) in the integral form for (2). -/
theorem hall2_2 :
    hallForm RationalFunction (macdonaldJ part2) (schur RationalFunction part2) =
      (1-q*t)*(1-t) := by
  rw [← realize_integralSchur (by decide), polynomial2_2]
  simp [realize_qVar, realize_tVar]

/-- Schur coefficient of shape (1,1) in the integral form for (2). -/
theorem hall2_11 :
    hallForm RationalFunction (macdonaldJ part2) (schur RationalFunction part11) =
      (1-t)*(q-t) := by
  rw [← realize_integralSchur (by decide), polynomial2_11]
  simp [realize_qVar, realize_tVar]

/-- Schur coefficient of shape (1,1) in the integral form for (1,1). -/
theorem hall11_11 :
    hallForm RationalFunction (macdonaldJ part11) (schur RationalFunction part11) =
      (1-t)*(1-t^2) := by
  rw [← realize_integralSchur (by decide), polynomial11_11]
  simp [realize_tVar]

/-- Schur coefficient of shape (2) in the integral form for (1,1). -/
theorem hall11_2 :
    hallForm RationalFunction (macdonaldJ part11) (schur RationalFunction part2) =
      0 := by
  rw [← realize_integralSchur (by decide), polynomial11_2]
  exact map_zero _

/-- Schur coefficient of shape (3) in the integral form for (3). -/
theorem hall3_3 :
    hallForm RationalFunction (macdonaldJ part3) (schur RationalFunction part3) =
      (1-q^2*t)*(1-q*t)*(1-t) := by
  rw [← realize_integralSchur (by decide), polynomial3_3]
  simp [realize_qVar, realize_tVar]

/-- Schur coefficient of shape (2,1) in the integral form for (3). -/
theorem hall3_21 :
    hallForm RationalFunction (macdonaldJ part3) (schur RationalFunction part21) =
      (1+q)*(1-q*t)*(1-t)*(q-t) := by
  rw [← realize_integralSchur (by decide), polynomial3_21]
  simp [realize_qVar, realize_tVar]

/-- Schur coefficient of shape (1,1,1) in the integral form for (3). -/
theorem hall3_111 :
    hallForm RationalFunction (macdonaldJ part3) (schur RationalFunction part111) =
      (1-t)*(q-t)*(q^2-t) := by
  rw [← realize_integralSchur (by decide), polynomial3_111]
  simp [realize_qVar, realize_tVar]

/-- Schur coefficient of shape (2,1) in the integral form for (2,1). -/
theorem hall21_21 :
    hallForm RationalFunction (macdonaldJ part21) (schur RationalFunction part21) =
      (1-t)^2*(1-q*t^2) := by
  rw [← realize_integralSchur (by decide), polynomial21_21]
  simp [realize_qVar, realize_tVar]

/-- Schur coefficient of shape (1,1,1) in the integral form for (2,1). -/
theorem hall21_111 :
    hallForm RationalFunction (macdonaldJ part21) (schur RationalFunction part111) =
      (1-t)*(q-t)*(1-t^2) := by
  rw [← realize_integralSchur (by decide), polynomial21_111]
  simp [realize_qVar, realize_tVar]

/-- Schur coefficient of shape (1,1,1) in the integral form for (1,1,1). -/
theorem hall111_111 :
    hallForm RationalFunction (macdonaldJ part111) (schur RationalFunction part111) =
      (1-t)*(1-t^2)*(1-t^3) := by
  rw [← realize_integralSchur (by decide), polynomial111_111]
  simp [realize_tVar]

/-- Schur coefficient of shape (3) in the integral form for (2,1). -/
theorem hall21_3 :
    hallForm RationalFunction (macdonaldJ part21) (schur RationalFunction part3) =
      0 := by
  rw [← realize_integralSchur (by decide), polynomial21_3]
  exact map_zero _

/-- Schur coefficient of shape (2,1) in the integral form for (1,1,1). -/
theorem hall111_21 :
    hallForm RationalFunction (macdonaldJ part111) (schur RationalFunction part21) =
      0 := by
  rw [← realize_integralSchur (by decide), polynomial111_21]
  exact map_zero _

/-- Schur coefficient of shape (3) in the integral form for (1,1,1). -/
theorem hall111_3 :
    hallForm RationalFunction (macdonaldJ part111) (schur RationalFunction part3) =
      0 := by
  rw [← realize_integralSchur (by decide), polynomial111_3]
  exact map_zero _

/-- The six factored coordinates in degree three are all nonzero.
The other three ordered pairs vanish. -/
theorem schur_three_support (μ ν : Nat.Partition 3) :
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ≠ 0 ↔
      μ = part3 ∨ (μ = part21 ∧ ν ≠ part3) ∨ (μ = part111 ∧ ν = part111) := by
  have ht : 1 - t ≠ 0 := by simpa [t] using one_sub_parameter_pow_ne_zero 1 1 (by decide)
  have ht2 : 1 - t^2 ≠ 0 := one_sub_parameter_pow_ne_zero 1 2 (by decide)
  have hqt : q - t ≠ 0 := sub_ne_zero.mpr (by
    intro h
    have he : cellParameterWeight (0,1) = cellParameterWeight (1,0) := by
      simpa [cellParameterWeight] using h
    exact (by decide : (0,1) ≠ ((1,0) : ℕ × ℕ)) (cellParameterWeight_injective he))
  have hqt' : q^2 - t ≠ 0 := sub_ne_zero.mpr (by
    intro h
    have he : cellParameterWeight (0,2) = cellParameterWeight (1,0) := by
      simpa [cellParameterWeight] using h
    exact (by decide : (0,2) ≠ ((1,0) : ℕ × ℕ)) (cellParameterWeight_injective he))
  have hqt'' : 1 - q*t ≠ 0 := sub_ne_zero.mpr (by
    intro h
    have he : cellParameterWeight (0,0) = cellParameterWeight (1,1) := by
      simpa [cellParameterWeight] using h
    exact (by decide : (0,0) ≠ ((1,1) : ℕ × ℕ)) (cellParameterWeight_injective he))
  have hq : 1 + q ≠ 0 := by
    intro h
    have he := eq_neg_of_add_eq_zero_right h
    exact q_pow_ne_one 2 (by decide) (by rw [he]; simp)
  rcases partition_three_cases μ with rfl | rfl | rfl <;>
    rcases partition_three_cases ν with rfl | rfl | rfl
  · rw [macdonaldJ_schur_diagonal]
    exact iff_of_true (macdonaldC_ne_zero _) (by decide +kernel)
  · rw [hall3_21]
    exact iff_of_true (mul_ne_zero (mul_ne_zero (mul_ne_zero hq hqt'') ht) hqt)
      (by decide +kernel)
  · rw [hall3_111]
    exact iff_of_true (mul_ne_zero (mul_ne_zero ht hqt) hqt') (by decide +kernel)
  · rw [hall21_3]
    exact iff_of_false (fun h => h rfl) (by decide +kernel)
  · rw [macdonaldJ_schur_diagonal]
    exact iff_of_true (macdonaldC_ne_zero _) (by decide +kernel)
  · rw [hall21_111]
    exact iff_of_true (mul_ne_zero (mul_ne_zero ht hqt) ht2) (by decide +kernel)
  · rw [hall111_3]
    exact iff_of_false (fun h => h rfl) (by decide +kernel)
  · rw [hall111_21]
    exact iff_of_false (fun h => h rfl) (by decide +kernel)
  · rw [macdonaldJ_schur_diagonal]
    exact iff_of_true (macdonaldC_ne_zero _) (by decide +kernel)

/-- Exact number of nonzero Schur coordinates over all degree-three rows. -/
theorem schur_three_count :
    (Finset.univ.filter (fun p : Nat.Partition 3 × Nat.Partition 3 =>
      hallForm RationalFunction (macdonaldJ p.1) (schur RationalFunction p.2) ≠ 0)).card = 6 := by
  have hu : (Finset.univ : Finset (Nat.Partition 3)) = {part3,part21,part111} := by
    ext μ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact partition_three_cases μ
  simp only [schur_three_support, ← Finset.univ_product_univ, hu]
  decide +kernel

end LeanSF.HKOYEPositivity.LowDegree
