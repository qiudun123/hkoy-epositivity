module

public import Papers.HKOYEPositivity.HookForms
public import Papers.HKOYEPositivity.PositiveThree
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Positive powers of the hook product

A nonpositive difference of exponents forces equality at some cell.
For internal cells one moves left within the same row. In the first
row one first uses the internal cells to bound the width of row two.
Every surviving binomial then gives a shifted ordinary q-integer.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Hook

open CoefficientField FiniteGeometric Finset

/-- The second q-exponent after substituting the positive power. -/
def exponent (D : YoungDiagram) (j k : ℕ) (c : ℕ × ℕ) : ℕ :=
  (powers D j c).2.1 + k * (powers D j c).2.2

/-- If no cell gives a zero factor, the second row fits under k columns. -/
theorem second_row_bound (D : YoungDiagram) (j k : ℕ)
    (h : ∀ c ∈ D.cells, (powers D j c).1 ≠ exponent D j k c) : D.rowLen 1 ≤ k := by
  by_contra! he
  have hc : (1,k) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr he
  exact h _ hc (by simp [exponent,powers])

/-- In the absence of a zero factor every binomial has the positive orientation. -/
theorem positive_orientation (D : YoungDiagram) (j k : ℕ) (hk : 1 ≤ k)
    (h : ∀ c ∈ D.cells, (powers D j c).1 ≠ exponent D j k c)
    (c : ℕ × ℕ) (hc : c ∈ D.cells) :
    (powers D j c).1 < exponent D j k c := by
  rcases c with ⟨r,i⟩
  have hi : i < D.rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp hc
  by_cases hr : r = 0
  · subst r
    have hw := second_row_bound D j k h
    have hh : 0 < D.colLen i := YoungDiagram.mem_iff_lt_colLen.mp hc
    simp only [powers, exponent, ite_true]
    by_cases hs : i < k
    · have hm := Nat.le_mul_of_pos_right k hh
      omega
    have height (a : ℕ) (ha : a < D.rowLen 0) (hak : k ≤ a) : D.colLen a = 1 := by
      have hp := (col_positive D a).mpr ha
      by_contra hne
      have h' : 1 < D.colLen a := by omega
      have h'' := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h')
      omega
    rw [height i hi (by omega), mul_one]
    by_contra! hbad
    have hj : j+k < D.rowLen 0 := by omega
    apply h (0,j+k) (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
    simp only [powers, exponent, ite_true, height _ hj (by omega), mul_one]
    omega
  simp only [powers, exponent, ite_eq_right hr, zero_add]
  by_contra! hbad
  apply h (r,k*r) (YoungDiagram.mem_iff_lt_rowLen.mpr (hbad.trans_lt hi))
  simp [powers,exponent,hr]

/-- The natural polynomial contributed by one surviving cell. -/
noncomputable def cellWitness (D : YoungDiagram) (j k : ℕ) (c : ℕ × ℕ) : Polynomial ℕ :=
  Polynomial.X^(powers D j c).1 *
    qInteger Polynomial.X (exponent D j k c - (powers D j c).1)

/-- A binomial with the right orientation is one shifted geometric factor. -/
theorem cell_positive (D : YoungDiagram) (j k : ℕ) (c : ℕ × ℕ)
    (h : (powers D j c).1 ≤ exponent D j k c) :
    cellFactor (Polynomial.X : Polynomial ℤ) (Polynomial.X ^ k) D j c =
      (1-Polynomial.X)*(cellWitness D j k c).map (Nat.castRingHom ℤ) := by
  rw [cellFactor, ← pow_mul, ← pow_add]
  change (Polynomial.X : Polynomial ℤ)^(powers D j c).1 - Polynomial.X ^ exponent D j k c = _
  rw [LowDegree.shifted_factor _ h, mul_left_comm]
  have hm : (cellWitness D j k c).map (Nat.castRingHom ℤ) =
      Polynomial.X^(powers D j c).1 *
        qInteger Polynomial.X (exponent D j k c - (powers D j c).1) := by
    change Polynomial.mapRingHom (Nat.castRingHom ℤ) _ = _
    simp only [cellWitness, qInteger, map_mul, map_sum, map_pow]
    simp
  rw [hm]

/-- The product has a natural quotient after removing precisely one 1−q per
cell, including the case of a vanished factor. -/
theorem product_positive {n : ℕ} (μ : Nat.Partition n) (j k : ℕ) (hk : 1 ≤ k) :
    ∃ f : Polynomial ℕ, cellProduct (Polynomial.X : Polynomial ℤ)
      (Polynomial.X^k) (YoungDiagram.ofPartition μ) j =
        (1-Polynomial.X)^n * f.map (Nat.castRingHom ℤ) := by
  let D := YoungDiagram.ofPartition μ
  by_cases h : ∀ c ∈ D.cells, (powers D j c).1 ≠ exponent D j k c
  · refine ⟨∏ c ∈ D.cells, cellWitness D j k c, ?_⟩
    have hc : D.cells.card = n := YoungDiagram.card_ofPartition μ
    have he : (1-Polynomial.X : Polynomial ℤ)^n =
        ∏ _c ∈ D.cells, (1-Polynomial.X) := by rw [prod_const,hc]
    rw [cellProduct, he, Polynomial.map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun c hc => cell_positive D j k c (positive_orientation D j k hk h c hc).le
  push Not at h
  obtain ⟨c,hc,he⟩ := h
  refine ⟨0,?_⟩
  rw [cellProduct, Polynomial.map_zero, mul_zero]
  refine prod_eq_zero hc ?_
  rw [cellFactor, ← pow_mul, ← pow_add]
  change (Polynomial.X : Polynomial ℤ)^(powers D j c).1 - Polynomial.X ^ exponent D j k c = _
  rw [he, sub_self]

end LeanSF.HKOYEPositivity.Hook
