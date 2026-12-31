module

public import Papers.HKOYEPositivity.SchurThree
import Mathlib.Tactic.Ring

/-! # Small block products and two supplementary quotients from an earlier draft

All equalities in degrees one through three retain both variables. The two
quotients are then given by identities in ℤ[q] after clearing (1−q)³.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.LowDegree

open PathExamples Certificate CoefficientField SymmetricFunction FiniteGeometric

/-- The degree-one coefficient and its unique one-box product. -/
theorem single_box (μ ν : Nat.Partition 1) :
    integralSchur μ ν = 1 - tVar ∧
    extendCoeffs (integralSchur μ ν) = (mkBlock 0 1 0).polynomial := by
  have hs (ρ : Nat.Partition 1) : partitionRows ρ = [1] := by
    have h := partitionRows_mem ρ
    rw [show partitionLists 1 = [[1]] by decide +kernel, List.mem_singleton] at h
    exact h
  rw [integralSchur, hs, hs]
  have h := Expr.eq_of_agrees (p := integralEntry (tableByDegree 1) [1] [1])
    (q := binomial 0 1) (bits := 32) (stride := 8) (by decide +kernel)
  have he := Expr.eq_of_agrees (p := integralEntry (tableByDegree 1) [1] [1])
    (q := normalized (mkBlock 0 1 0)) (bits := 32) (stride := 8) (by decide +kernel)
  constructor
  · rw [h, binomial_poly_vars, pow_zero, pow_one, one_mul]
  · rw [he, extend_normalized, show offset (mkBlock 0 1 0) = 0 by decide +kernel]
    simp [monomial]

/-- Exact block product in the entry (2), (2). -/
theorem blocks2_2 :
    extendCoeffs (integralSchur part2 part2) =
      blockProduct [mkBlock 0 2 1] := by
  rw [integralSchur, shape2]
  have he := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 2) [2] [2])
    (q := normalizedProduct [mkBlock 0 2 1])
    (bits := 32) (stride := 8) (by decide +kernel)
  rw [he, extend_product,
    show totalOffset [mkBlock 0 2 1] = 0 by decide +kernel]
  simp [monomial]

/-- Exact block product in the entry (2), (1,1). -/
theorem blocks2_11 :
    extendCoeffs (integralSchur part2 part11) =
      monomial 1 0 * blockProduct [mkBlock 0 1 1] := by
  rw [integralSchur, shape2, shape11]
  have he := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 2) [2] [1,1])
    (q := normalizedProduct [mkBlock 0 1 1])
    (bits := 32) (stride := 8) (by decide +kernel)
  rw [he, extend_product,
    show totalOffset [mkBlock 0 1 1] = 1 by decide +kernel]
  rfl

/-- Exact block product in the entry (1,1), (1,1). -/
theorem blocks11_11 :
    extendCoeffs (integralSchur part11 part11) =
      blockProduct [mkBlock 0 1 0, mkBlock 1 2 0] := by
  rw [integralSchur, shape11]
  have he := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 2) [1,1] [1,1])
    (q := normalizedProduct [mkBlock 0 1 0, mkBlock 1 2 0])
    (bits := 32) (stride := 8) (by decide +kernel)
  rw [he, extend_product,
    show totalOffset [mkBlock 0 1 0, mkBlock 1 2 0] = 0 by decide +kernel]
  simp [monomial]

/-- Exact block product in the entry (3), (3). -/
theorem blocks3_3 :
    extendCoeffs (integralSchur part3 part3) =
      blockProduct [mkBlock 0 3 2] := by
  rw [integralSchur, shape3]
  have he := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [3] [3])
    (q := normalizedProduct [mkBlock 0 3 2])
    (bits := 32) (stride := 8) (by decide +kernel)
  rw [he, extend_product,
    show totalOffset [mkBlock 0 3 2] = 0 by decide +kernel]
  simp [monomial]

/-- Exact block product in the entry (3), (2,1). -/
theorem blocks3_21 :
    extendCoeffs (integralSchur part3 part21) =
      (monomial 1 0 + monomial 2 0) * blockProduct [mkBlock 0 2 2] := by
  rw [integralSchur, shape3, shape21]
  have he := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [3] [2,1])
    (q := ((Expr.atom 1 0 0).add (Expr.atom 1 1 0)).mul (normalizedProduct [mkBlock 0 2 2]))
    (bits := 32) (stride := 8) (by decide +kernel)
  rw [he, Expr.mul_poly, Expr.add_poly, map_mul, map_add, extend_atom, extend_atom, extend_product,
    show totalOffset [mkBlock 0 2 2] = 1 by decide +kernel]
  rw [← mul_assoc, add_mul, mul_assoc, mul_assoc, monomial_mul, monomial_mul]
  simp [scalar]

/-- Exact block product in the entry (3), (1,1,1). -/
theorem blocks3_111 :
    extendCoeffs (integralSchur part3 part111) =
      monomial 3 0 * blockProduct [mkBlock 0 1 2] := by
  rw [integralSchur, shape3, shape111]
  have he := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [3] [1,1,1])
    (q := normalizedProduct [mkBlock 0 1 2])
    (bits := 32) (stride := 8) (by decide +kernel)
  rw [he, extend_product,
    show totalOffset [mkBlock 0 1 2] = 3 by decide +kernel]
  rfl

/-- Exact block product in the entry (2,1), (2,1). -/
theorem blocks21_21 :
    extendCoeffs (integralSchur part21 part21) =
      blockProduct [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0] := by
  rw [integralSchur, shape21]
  have he := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [2,1] [2,1])
    (q := normalizedProduct [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0])
    (bits := 32) (stride := 8) (by decide +kernel)
  rw [he, extend_product,
    show totalOffset [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0] = 0 by decide +kernel]
  simp [monomial]

/-- Exact block product in the entry (2,1), (1,1,1). -/
theorem blocks21_111 :
    extendCoeffs (integralSchur part21 part111) =
      monomial 1 0 * blockProduct [mkBlock 0 1 1, mkBlock 1 2 0] := by
  rw [integralSchur, shape21, shape111]
  have he := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [2,1] [1,1,1])
    (q := normalizedProduct [mkBlock 0 1 1, mkBlock 1 2 0])
    (bits := 32) (stride := 8) (by decide +kernel)
  rw [he, extend_product,
    show totalOffset [mkBlock 0 1 1, mkBlock 1 2 0] = 1 by decide +kernel]
  rfl

/-- Exact block product in the entry (1,1,1), (1,1,1). -/
theorem blocks111_111 :
    extendCoeffs (integralSchur part111 part111) =
      blockProduct [mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0] := by
  rw [integralSchur, shape111]
  have he := Expr.eq_of_agrees
    (p := integralEntry (tableByDegree 3) [1,1,1] [1,1,1])
    (q := normalizedProduct [mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0])
    (bits := 32) (stride := 8) (by decide +kernel)
  rw [he, extend_product,
    show totalOffset [mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0] = 0 by decide +kernel]
  simp [monomial]

/-- A geometric factor in positive orientation, also for zero length. -/
theorem geometric_factor {R : Type*} [CommRing R] (x : R) (d : ℕ) :
    1-x^d = (1-x) * qInteger x d := by
  rw [qInteger, mul_neg_geom_sum]

/-- A binomial with a shifted lower exponent. -/
theorem shifted_factor {R : Type*} [CommRing R] (x : R) {i k : ℕ} (h : i ≤ k) :
    x^i-x^k = x^i * ((1-x)*qInteger x (k-i)) := by
  rw [← geometric_factor, mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le h]

/-- The earlier draft's first degree-three quotient, including k=1. -/
theorem quotient3_21 (k : ℕ) (hk : 1 ≤ k) :
    let X := (Polynomial.X : Polynomial ℤ)
    (integralSchur part3 part21).eval (X^k) =
      (1-X)^3 * ((X+X^2)*qInteger X (k+1)*qInteger X k*qInteger X (k-1)) := by
  dsimp only
  rw [polynomial3_21]
  simp only [qVar, tVar, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have he := shifted_factor (Polynomial.X : Polynomial ℤ) hk
  rw [pow_one] at he
  rw [he, ← pow_succ', geometric_factor, geometric_factor _ k]
  ring

/-- The earlier draft's second degree-three quotient, with the endpoint k=2 allowed. -/
theorem quotient3_111 (k : ℕ) (hk : 2 ≤ k) :
    let X := (Polynomial.X : Polynomial ℤ)
    (integralSchur part3 part111).eval (X^k) =
      (1-X)^3 * (X^3*qInteger X k*qInteger X (k-1)*qInteger X (k-2)) := by
  dsimp only
  rw [polynomial3_111]
  simp only [qVar, tVar, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have he := shifted_factor (Polynomial.X : Polynomial ℤ) (show 1 ≤ k by omega)
  rw [pow_one] at he
  rw [he, shifted_factor _ hk, geometric_factor _ k]
  ring

/-- Both products vanish at t=q because the second factor is present. -/
theorem first_power :
    (integralSchur part3 part21).eval Polynomial.X = 0 ∧
    (integralSchur part3 part111).eval Polynomial.X = 0 := by
  rw [polynomial3_21, polynomial3_111]
  simp [qVar, tVar]

/-- Both displayed products contain 1−q⁻¹t, namely the final and the
middle binomial respectively. -/
theorem shared_negative_factor :
    (1-monomial (-1) 1) ∣ (mkBlock 0 2 2).polynomial ∧
    (1-monomial (-1) 1) ∣ (mkBlock 0 1 2).polynomial := by
  constructor
  · exact Finset.dvd_prod_of_mem (fun i : ℕ => 1 - monomial ((mkBlock 0 2 2).c - i) 1)
      (show 2 ∈ Finset.range (mkBlock 0 2 2).r by decide)
  · exact Finset.dvd_prod_of_mem (fun i : ℕ => 1 - monomial ((mkBlock 0 1 2).c - i) 1)
      (show 1 ∈ Finset.range (mkBlock 0 1 2).r by decide)

end LeanSF.HKOYEPositivity.LowDegree
