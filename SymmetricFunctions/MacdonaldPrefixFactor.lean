module

public import SymmetricFunctions.MacdonaldPrefixWeights

/-! # Cross multiplication of split difference weights -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K : Type*} [Field K] {N r s m n p : ℕ}

/-- The single-index weight as a fraction of the common denominator. -/
theorem wt_factor (b : K) (i : Fin N) : wt b i * factor 1 i = den K N * factor b i := by
  rw [wt, factor_one, den, commonDifferenceDenominator_factor _ _ i (Finset.mem_univ _),
    factor, clearedDifferenceWeight]
  ring

/-- This cross multiplication is valid in every initial equation. -/
theorem lead_wt_factor (w : Fin N → ℕ) (b : K) (i : Fin N) :
    lead w (den K N) (wt b i) * lead w (factor 1 i) (factor (1 : K) i) =
      lead w (den K N) (den K N) * lead w (factor 1 i) (factor b i) := by
  have hw : weightedTotalDegree w (wt b i) ≤ weightedTotalDegree w (den K N) :=
    weightedDegree_clearedDifferenceWeight_le K w _ b i (Finset.mem_univ _)
  unfold lead
  rw [← weightedComponent_mul_of_bounds K w _ _ _ _ hw le_rfl,
    ← weightedComponent_mul_of_bounds K w _ _ _ _ le_rfl (factor_degree w b i)]
  exact congrArg _ (wt_factor b i)

/-- The scalar in the initial factor formula passes to the full cleared weight. -/
theorem lead_wt_of_factor (w : Fin N → ℕ) (b c : K) (f : Fin r → Fin N)
    (i : Fin r) (V : MvPolynomial (Fin N) K)
    (h1 : lead w (factor 1 (f i)) (factor (1 : K) (f i)) =
      V * rename f (factor 1 i))
    (h2 : lead w (factor 1 (f i)) (factor b (f i)) =
      C c * V * rename f (factor b i)) :
    lead w (den K N) (wt b (f i)) * rename f (den K r) =
      lead w (den K N) (den K N) * C c * rename f (wt b i) := by
  have hne : factor (1 : K) (f i) ≠ 0 := by
    rw [factor_one]
    exact polynomial_differenceDenominator_ne_zero K Finset.univ _ (Finset.mem_univ _)
  have hh := lead_wt_factor w b (f i)
  rw [h2] at hh
  apply mul_right_cancel₀ (weightedComponent_top_ne_zero K w _ hne)
  change _ * lead w _ _ = _ * lead w _ _
  rw [mul_right_comm, hh, h1]
  have he := congrArg (rename f) (wt_factor b i)
  rw [map_mul, map_mul] at he
  linear_combination -(lead w (den K N) (den K N) * C c * V) * he

/-- The cleared weights in the upper block have the original normalization. -/
theorem lead_wt_left (b : K) (s : ℕ) (i : Fin r) :
    lead (cut (r+s) r) (den K (r+s)) (wt b (Fin.castAdd s i)) *
      rename (Fin.castAdd s) (den K r) =
    lead (cut (r+s) r) (den K (r+s)) (den K (r+s)) * rename (Fin.castAdd s) (wt b i) := by
  simpa only [map_one, mul_one] using
    lead_wt_of_factor (cut (r+s) r) b 1 (Fin.castAdd s) i (X (Fin.castAdd s i) ^ s)
      (by rw [lead_factor_left, mul_comm]) (by rw [lead_factor_left, map_one, one_mul, mul_comm])

/-- In the lower block the r larger variables contribute b to the power r. -/
theorem lead_wt_right (b : K) (r : ℕ) (i : Fin s) :
    lead (cut (r+s) r) (den K (r+s)) (wt b (Fin.natAdd r i)) *
      rename (Fin.natAdd r) (den K s) =
    lead (cut (r+s) r) (den K (r+s)) (den K (r+s)) * C (b^r) * rename (Fin.natAdd r) (wt b i) :=
  lead_wt_of_factor (cut (r+s) r) b (b^r) (Fin.natAdd r) i (∏ j : Fin r, -X (Fin.castAdd s j))
    (by rw [lead_factor_right, one_pow, map_one, one_mul]) (lead_factor_right _ _ _)

end LeanSF.FiniteKernel.Prefix
