module

public import Papers.HKOYEPositivity.WordDual
import Mathlib.Tactic.Ring

/-! # The occupied sites of a queue row

At a descending pair, a hole on the right contributes the extra
diagonal term 1-q. If both sites are occupied, or both are empty,
the marker monomial commutes with the Hecke operator.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open MvPolynomial

variable {K : Type*} [Field K]

theorem T_mul_X (q : K) (i : ℕ) (f : MvPolynomial ℕ K) :
    T q i (X i * f) = X (i+1) * (T q i f + (1-q) • f) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (MvPolynomial.X_injective.ne
    (show i ≠ i+1 by omega)))
  have h := T_cleared q i f
  rw [T_cleared, map_mul, rename_X, Equiv.swap_apply_left]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_one] at h ⊢
  linear_combination -X (i+1) * h

/-- Indicator exponent of a ball in the new bottom row. -/
def occupied (b : ℕ) : ℕ := if b = 0 then 0 else 1

/-- Product of the variables of occupied sites. -/
noncomputable def rowFactor (b : List ℕ) : MvPolynomial ℕ K := mon (b.map occupied)

theorem rowFactor_product (w : List ℕ) :
    (rowFactor w : MvPolynomial ℕ K) =
      ∏ i ∈ (Finset.range w.length).filter (fun i => w.toFinsupp i ≠ 0), X i := by
  rw [rowFactor, mon, monomial_eq, map_one, one_mul, Finset.prod_filter]
  have hs : (w.map occupied).toFinsupp.support ⊆ Finset.range w.length := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hi)
      (List.toFinsupp_apply_le _ _ (by simp [not_lt.mp hn]))
  rw [Finsupp.prod_of_support_subset _ hs _ (by simp)]
  apply Finset.prod_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [List.toFinsupp_apply_lt _ _ h, List.toFinsupp_apply_lt _ _ (by simp [h]), List.getElem_map]
  by_cases he : w[i] = 0 <;> simp [occupied, he]

theorem rowFactor_pair (L R : List ℕ) (b c : ℕ) :
    (rowFactor (L ++ b :: c :: R) : MvPolynomial ℕ K) =
      X L.length ^ occupied b * X (L.length+1) ^ occupied c * rowFactor (L ++ 0 :: 0 :: R) := by
  simp only [rowFactor, List.map_append, List.map_cons]
  rw [mon_pair (L.map occupied) (R.map occupied), List.length_map]
  rfl

theorem rowFactor_invariant (L R : List ℕ) {b c : ℕ} (he : occupied b = occupied c) :
    MvPolynomial.rename (Equiv.swap L.length (L.length+1))
      (rowFactor (L ++ b :: c :: R) : MvPolynomial ℕ K) = rowFactor (L ++ b :: c :: R) := by
  have hz : MvPolynomial.rename (Equiv.swap L.length (L.length+1))
      (rowFactor (L ++ 0 :: 0 :: R) : MvPolynomial ℕ K) = rowFactor (L ++ 0 :: 0 :: R) := by
    have h := adjacent_invariant (K := K) (L.map occupied) (R.map occupied)
    rw [List.length_map] at h
    simpa only [rowFactor, List.map_append, List.map_cons, show occupied 0 = 0 from rfl] using h
  rw [rowFactor_pair, map_mul, map_mul, map_pow, map_pow, rename_X, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hz, he, mul_comm (X _ ^ _)]

theorem T_rowFactor (q : K) (L R : List ℕ) {b c : ℕ} (he : occupied b = occupied c)
    (f : MvPolynomial ℕ K) :
    T q L.length (rowFactor (L ++ b :: c :: R) * f) =
      rowFactor (L ++ b :: c :: R) * T q L.length f := by
  rw [mul_comm, T_mul_right _ _ _ _ (rowFactor_invariant L R he), mul_comm]

theorem T_rowFactor_descending (q : K) (L R : List ℕ) {b c : ℕ} (hc : c < b)
    (f : MvPolynomial ℕ K) :
    T q L.length (rowFactor (L ++ b :: c :: R) * f) =
      rowFactor (L ++ c :: b :: R) *
        (T q L.length f + (if c = 0 then 1-q else 0) • f) := by
  have hb : occupied b = 1 := ite_eq_right (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hc))
  by_cases h : c = 0
  · subst c
    rw [ite_eq_left rfl, rowFactor_pair L R b 0, rowFactor_pair L R 0 b,
      hb, show occupied 0 = 0 from rfl, pow_one, pow_one, pow_zero, pow_zero, mul_one, one_mul,
      mul_assoc, T_mul_X, T_rowFactor _ _ _ rfl, ← mul_smul_comm, ← mul_add, mul_assoc]
  · have he : occupied b = occupied c := hb.trans (ite_eq_right h).symm
    rw [ite_eq_right h, zero_smul, add_zero, T_rowFactor q L R he, rowFactor_pair L R b c,
      rowFactor_pair L R c b, he]


end LeanSF.HKOYEPositivity.ASEP
