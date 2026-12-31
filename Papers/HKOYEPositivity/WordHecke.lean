module

public import Papers.HKOYEPositivity.WordOps

/-! # A monomial with no power at the second site

The exchange action is computed in the polynomial ring and transported
back to the length summand before applying any dual functional.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open Module MvPolynomial MarkedPolynomial Finset

variable {K : Type*} [Field K]

theorem pair_exponents (L R : List ℕ) (a b : ℕ) :
    (L ++ a :: b :: R).toFinsupp =
      Finsupp.single L.length a + Finsupp.single (L.length+1) b +
        (L ++ 0 :: 0 :: R).toFinsupp := by
  ext i
  simp only [List.toFinsupp_apply, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hi : i < L.length
  · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi]
    simp [ne_of_gt hi, show L.length + 1 ≠ i by omega]
  · rw [List.getD_append_right _ _ _ _ (not_lt.mp hi),
      List.getD_append_right _ _ _ _ (not_lt.mp hi)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
    rw [Nat.add_sub_cancel_left]
    match j with
    | 0 => simp
    | 1 => simp
    | j+2 => simp

theorem mon_pair (L R : List ℕ) (a b : ℕ) :
    (mon (L ++ a :: b :: R) : MvPolynomial ℕ K) =
      X L.length ^ a * X (L.length+1) ^ b * mon (L ++ 0 :: 0 :: R) := by
  rw [mon, pair_exponents, X_pow_eq_monomial, X_pow_eq_monomial, mon,
    monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]

theorem adjacent_invariant (L R : List ℕ) :
    MvPolynomial.rename (Equiv.swap L.length (L.length+1))
      (mon (L ++ 0 :: 0 :: R) : MvPolynomial ℕ K) = mon (L ++ 0 :: 0 :: R) := by
  rw [mon, rename_monomial]
  congr 2
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  have he : (Equiv.swap L.length (L.length+1)).symm = Equiv.swap L.length (L.length+1) := rfl
  rw [he]
  by_cases h : i = L.length
  · subst i
    rw [Equiv.swap_apply_left]
    simp
  by_cases h' : i = L.length + 1
  · subst i
    rw [Equiv.swap_apply_right]
    simp
  rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem T_symmetric (q : K) (i : ℕ) (G : MvPolynomial ℕ K)
    (hg : MvPolynomial.rename (Equiv.swap i (i+1)) G = G) : T q i G = q • G := by
  rw [T_apply, hecke_symmetric _ _ _ hg, sub_smul, one_smul]
  abel

theorem T_mul_right (q : K) (i : ℕ) (F G : MvPolynomial ℕ K)
    (hg : MvPolynomial.rename (Equiv.swap i (i+1)) G = G) :
    T q i (F * G) = T q i F * G := by
  rw [T_apply, T_apply, hecke_apply, hecke_apply, map_mul, hg,
    dividedDifference_mul_symmetric _ _ _ hg, add_mul, add_mul, smul_mul_assoc,
    smul_mul_assoc, mul_assoc]

theorem divided_power (i b : ℕ) :
    dividedDifference (Nat.ne_of_lt (Nat.lt_succ_self i)) ((X i : MvPolynomial ℕ K) ^ b) =
      -(∑ k ∈ range b, X i ^ k * X (i+1) ^ (b-1-k)) := by
  apply (differenceQuotient_eq_iff (Nat.ne_of_lt (Nat.lt_succ_self i)) _ _).mpr
  rw [map_pow, rename_X, Equiv.swap_apply_left, mul_neg, ← neg_mul,
    neg_sub, mul_comm, geom_sum₂_mul]

theorem T_power (q : K) (i b : ℕ) (hb : 0 < b) :
    T q i (X i ^ b) = X (i+1) ^ b +
      (1-q) • ∑ k ∈ range (b-1), X i ^ (k+1) * X (i+1) ^ (b-(k+1)) := by
  cases b with
  | zero => exact (Nat.lt_irrefl _ hb).elim
  | succ b =>
    rw [T_apply, hecke_apply, map_pow, rename_X, Equiv.swap_apply_left,
      divided_power, mul_neg, Finset.mul_sum, sum_range_succ]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, Nat.succ_sub_succ_eq_sub,
      ← mul_assoc, ← pow_succ', smul_neg, smul_add, sub_smul, one_smul]
    abel

/-- Equation (21) in the proof of Lemma 3.2. -/
theorem T_monomial (q : K) (L R : List ℕ) (b : ℕ) (hb : 0 < b) :
    T q L.length (mon (L ++ b :: 0 :: R)) = mon (L ++ 0 :: b :: R) +
      (1-q) • ((List.range (b-1)).map
        (fun k => (mon (L ++ (k+1) :: (b-(k+1)) :: R) : MvPolynomial ℕ K))).sum := by
  rw [mon_pair, pow_zero, mul_one, T_mul_right _ _ _ _ (adjacent_invariant _ _),
    T_power _ _ _ hb, add_mul, mon_pair L R 0 b, pow_zero, one_mul, smul_mul_assoc,
    Finset.sum_mul, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  congr 2
  exact Finset.sum_congr rfl fun k _ => (mon_pair _ _ _ _).symm

/-- The polynomial exchange applied within each word-length summand.
At lengths too short for the pair of sites we use the zero map. -/
noncomputable def exchange (q : K) (i : ℕ) : Space K →ₗ[K] Space K :=
  Finsupp.linearCombination K fun w => if i+1 < w.length then
    recover w.length (T q i (mon w)) else 0

theorem exchange_short (q : K) {i : ℕ} {v : Space K}
    (hl : ∀ w ∈ v.support, w.length ≤ i+1) : exchange q i v = 0 := by
  apply on_support v (exchange q i) 0
  intro w hw
  rw [exchange, linear_Z, ite_eq_right (not_lt.mpr (hl w hw))]
  rfl

theorem exchange_long (q : K) {i s : ℕ} {v : Space K} (hs : i+1 < s)
    (hl : ∀ w ∈ v.support, w.length = s) :
    exchange q i v = recover s (T q i (realize v)) := by
  apply on_support v (exchange q i) ((recover s).comp ((T q i).comp realize))
  intro w hw
  rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_Z, exchange, linear_Z,
    hl w hw, ite_eq_left hs]

theorem exchange_zero (q : K) (L R : List ℕ) :
    exchange q L.length (Z (L ++ 0 :: 0 :: R)) = q • Z (L ++ 0 :: 0 :: R) := by
  rw [exchange, linear_Z, ite_eq_left (by simp),
    T_symmetric _ _ _ (adjacent_invariant L R), map_smul, recover_mon rfl]

theorem exchange_pos (q : K) (L R : List ℕ) (b : ℕ) (hb : 0 < b) :
    exchange q L.length (Z (L ++ b :: 0 :: R)) = Z (L ++ 0 :: b :: R) +
      (1-q) • ((List.range (b-1)).map
        (fun k => (Z (L ++ (k+1) :: (b-(k+1)) :: R) : Space K))).sum := by
  rw [exchange, linear_Z, ite_eq_left (by simp), T_monomial q L R b hb, map_add,
    recover_mon (by simp), map_smul, map_list_sum, List.map_map]
  congr 3
  apply List.map_congr_left
  intro k _
  exact recover_mon (by simp)

end LeanSF.HKOYEPositivity.ASEP
