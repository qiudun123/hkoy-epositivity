module

public import SymmetricFunctions.MacdonaldPrefixOperator

/-! # Initial factors for the two blocks of a finite alphabet -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K : Type*} [Field K] {N r s m n p : ℕ}

/-- Indicator of the first r variables. -/
def cut (N r : ℕ) : Fin N → ℕ := subsetWeight (finitePrefix N r)

/-- The cut weight decreases along the alphabet. -/
theorem cut_antitone (N r : ℕ) : Antitone (cut N r) := by
  intro i j hij
  have h : i.val ≤ j.val := hij
  simp only [cut, subsetWeight, finitePrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

/-- The first alphabet has weight one. -/
@[simp] theorem cut_left (s : ℕ) (i : Fin r) : cut (r+s) r (Fin.castAdd s i) = 1 := by
  simp [cut, subsetWeight, finitePrefix]

/-- The second alphabet has weight zero. -/
@[simp] theorem cut_right (r : ℕ) (i : Fin s) : cut (r+s) r (Fin.natAdd r i) = 0 := by
  simp [cut, subsetWeight, finitePrefix]

/-- One row of difference factors, with b = 1 giving the denominator. -/
noncomputable def factor (b : K) (i : Fin N) : MvPolynomial (Fin N) K :=
  differenceNumerator Finset.univ X (C b) i

/-- The specialization at one. -/
theorem factor_one (K : Type*) [Field K] (i : Fin N) :
    factor (1 : K) i = differenceDenominator Finset.univ X i := by
  simp [factor, differenceNumerator, differenceDenominator]

/-- Degree bound for a single row of difference factors. -/
theorem factor_degree (w : Fin N → ℕ) (b : K) (i : Fin N) :
    weightedTotalDegree w (factor b i) ≤ weightedTotalDegree w (factor (1 : K) i) := by
  rw [factor_one]
  exact weightedDegree_differenceNumerator_le K w Finset.univ b i

/-- A product over all indices, with the diagonal omitted by a conditional. -/
theorem factor_prod (b : K) (i : Fin N) :
    factor b i = ∏ j : Fin N, if j = i then 1 else (X i - C b * X j) := by
  rw [← Finset.prod_erase (a := i) _ (by simp)]
  unfold factor differenceNumerator
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.mem_erase.mp hj).1]

/-- Initial part of one row of difference factors. -/
theorem lead_factor_prod (w : Fin N → ℕ) (b : K) (i : Fin N) :
    lead w (factor 1 i) (factor b i) = ∏ j : Fin N, if j = i then 1 else
      (if w j ≤ w i then X i else 0) - C b * (if w i ≤ w j then X j else 0) := by
  rw [lead, factor_one, weightedDegree_differenceDenominator, factor, differenceNumerator,
    weightedComponent_prod_of_bounds K w _ _ _
      (fun j _ => weightedTotalDegree_X_sub_C_mul_X_le K w i j b)]
  rw [← Finset.prod_erase (a := i) Finset.univ (by simp)]
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.mem_erase.mp hj).1, map_sub, weightedHomogeneousComponent_C_mul,
    weightedComponent_X, weightedComponent_X]
  simp only [eq_comm (a := w i), eq_comm (a := w j), max_eq_left_iff, max_eq_right_iff]

/-- At a left index each of the s cross factors contributes the left variable. -/
theorem lead_factor_left (b : K) (s : ℕ) (i : Fin r) :
    lead (cut (r+s) r) (factor 1 (Fin.castAdd s i)) (factor b (Fin.castAdd s i)) =
      rename (Fin.castAdd s) (factor b i) * X (Fin.castAdd s i) ^ s := by
  rw [lead_factor_prod, Fin.prod_univ_add, factor_prod]
  have hne (j : Fin s) : Fin.natAdd r j ≠ Fin.castAdd s i := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
    omega
  simp [hne, apply_ite]

/-- At a right index each cross factor contributes a common left monomial
and a scalar b. -/
theorem lead_factor_right (b : K) (r : ℕ) (i : Fin s) :
    lead (cut (r+s) r) (factor 1 (Fin.natAdd r i)) (factor b (Fin.natAdd r i)) =
      C (b^r) * (∏ j : Fin r, -X (Fin.castAdd s j)) * rename (Fin.natAdd r) (factor b i) := by
  rw [lead_factor_prod, Fin.prod_univ_add, factor_prod]
  have hne (j : Fin r) : Fin.castAdd s j ≠ Fin.natAdd r i := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
    omega
  simp [hne, apply_ite]
  left
  simp only [← mul_neg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end LeanSF.FiniteKernel.Prefix
