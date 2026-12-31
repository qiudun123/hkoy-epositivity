module

public import Papers.HKOYEPositivity.WordLocal
public import Papers.HKOYEPositivity.WordRowFactor
public import Papers.HKOYEPositivity.QueueRow
import Mathlib.Tactic.Ring

/-! # Propagation of exchange across one actual queue row

The finite sum ranges over the upper words of total at most m. The
matrix identity for the row and the extra diagonal term due to an
unoccupied site exactly compensate for one another.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open MvPolynomial

variable {K : Type*} [Field K] {q : K} {m : ℕ} {F : List ℕ → Space K}

/-- Weight of one pair of lower and upper words. -/
noncomputable def layerCoeff (q t : K) (m : ℕ) (w v : List ℕ) : K :=
  MLQ.transfer q t m (w.zip v)

/-- One step of the polynomial recursion on a nonempty lower row. -/
noncomputable def layerPolynomial (q t : K) (m : ℕ) (F : List ℕ → Space K) (w : List ℕ) :
    MvPolynomial ℕ K :=
  rowFactor w * weightedRows m w.length (layerCoeff q t m w) F

theorem layerPolynomial_eq (q t : K) (m : ℕ) (F : List ℕ → Space K) (w : List ℕ) :
    layerPolynomial q t m F w =
      mon (w.map fun x => if x = 0 then 0 else 1) *
        ∑ u ∈ (wordBox m w.length).toFinset, MLQ.transfer q t m (w.zip u) • realize (F u) :=
  rfl

theorem transfer_adjoint (hq : q ≠ 0) (t : K) (L R : List ℕ) {b c : ℕ}
    (hc : c < b) (hb : b ≤ m+1) {w : List ℕ}
    (hw : w ∈ (wordBox m (L ++ b :: c :: R).length).toFinset) :
    layerCoeff q t m (L ++ c :: b :: R) w =
      adjointRow q L.length (layerCoeff q t m (L ++ b :: c :: R)) w +
        (if c = 0 then 1-q else 0) * layerCoeff q t m (L ++ b :: c :: R) w := by
  obtain ⟨hl,hm⟩ := mem_wordBox.mp (List.mem_toFinset.mp hw)
  obtain ⟨U,u,v,V,h,rfl⟩ := split_adjacent (show L.length+1 < w.length by rw [hl]; simp)
  simp only [List.sum_append, List.sum_cons] at hm
  rw [← h, adjointRow_apply]
  simp only [layerCoeff, List.zip_append h.symm, List.zip_cons_cons]
  rw [MLQ.transfer_exchange hq t m _ _ hc hb (by omega) (by omega), ite_mul, zero_mul]

theorem transfer_adjoint_equal (hq : q ≠ 0) (t : K) (L R : List ℕ) (b : ℕ) {w : List ℕ}
    (hw : w ∈ (wordBox m (L ++ b :: b :: R).length).toFinset) :
    adjointRow q L.length (layerCoeff q t m (L ++ b :: b :: R)) w =
      q * layerCoeff q t m (L ++ b :: b :: R) w := by
  obtain ⟨hl,_⟩ := mem_wordBox.mp (List.mem_toFinset.mp hw)
  obtain ⟨U,u,v,V,h,rfl⟩ := split_adjacent (show L.length+1 < w.length by rw [hl]; simp)
  rw [← h, adjointRow_apply]
  simp only [layerCoeff, List.zip_append h.symm, List.zip_cons_cons]
  rw [MLQ.transfer_equal hq t m _ _ b v u]
  split <;> ring

theorem RowExchange.layer_descending (h : RowExchange q m F) (hq : q ≠ 0) (t : K)
    (L R : List ℕ) {b c : ℕ} (hc : c < b) (hb : b ≤ m+1) :
    T q L.length (layerPolynomial q t m F (L ++ b :: c :: R)) =
      layerPolynomial q t m F (L ++ c :: b :: R) := by
  have hi : L.length+1 < (L ++ b :: c :: R).length := by simp
  have hl : (L ++ c :: b :: R).length = (L ++ b :: c :: R).length := by simp
  rw [layerPolynomial, layerPolynomial, T_rowFactor_descending _ _ _ hc, h.transpose hi, hl]
  congr 1
  rw [weightedRows, weightedRows, weightedRows, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w hw => by
    rw [smul_smul, ← add_smul, transfer_adjoint hq t L R hc hb hw]

theorem RowExchange.layer_equal (h : RowExchange q m F) (hq : q ≠ 0) (t : K)
    (L R : List ℕ) (b : ℕ) :
    T q L.length (layerPolynomial q t m F (L ++ b :: b :: R)) =
      q • layerPolynomial q t m F (L ++ b :: b :: R) := by
  have hi : L.length+1 < (L ++ b :: b :: R).length := by simp
  rw [layerPolynomial, T_rowFactor _ _ _ rfl, h.transpose hi, ← mul_smul_comm]
  congr 1
  rw [weightedRows, weightedRows, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w hw => by
    rw [smul_smul, transfer_adjoint_equal hq t L R b hw]

/-- Extend the upper-row exchange through the recursive row formula.
The formula is never used on a row of zero total. -/
theorem RowExchange.extend (h : RowExchange q m F) (hq : q ≠ 0) (t : K)
    {G : List ℕ → Space K}
    (hzero : ∀ w, w.sum = 0 → G w = Z w)
    (hrow : ∀ w, 0 < w.sum → w.sum ≤ m+1 → realize (G w) = layerPolynomial q t m F w) :
    RowExchange q (m+1) G where
  descending := by
    intro L R b c hm hc
    have hz : 0 < (L ++ b :: c :: R).sum := by
      simp only [List.sum_append, List.sum_cons]
      omega
    have he : (L ++ c :: b :: R).sum = (L ++ b :: c :: R).sum := by simp [add_left_comm c b]
    rw [hrow _ hz hm, hrow _ (he.symm ▸ hz) (he.symm ▸ hm)]
    exact h.layer_descending hq t L R hc (by simp only [List.sum_append, List.sum_cons] at hm; omega)
  equal := by
    intro L R b hm
    by_cases hz : (L ++ b :: b :: R).sum = 0
    · have he : b = 0 := by simp only [List.sum_append, List.sum_cons] at hz; omega
      subst b
      rw [hzero _ hz, realize_Z, T_symmetric _ _ _ (adjacent_invariant L R)]
    · rw [hrow _ (Nat.pos_of_ne_zero hz) hm]
      exact h.layer_equal hq t _ _ _

theorem rowExchange_zero (q : K) (F : List ℕ → Space K)
    (hzero : ∀ w, w.sum = 0 → F w = Z w) : RowExchange q 0 F where
  descending := by
    intro L R b c hm hc
    simp only [List.sum_append, List.sum_cons] at hm
    omega
  equal := by
    intro L R b hm
    have he : b = 0 := by simp only [List.sum_append, List.sum_cons] at hm; omega
    subst b
    rw [hzero _ (Nat.eq_zero_of_le_zero hm), realize_Z, T_symmetric _ _ _ (adjacent_invariant L R)]

/-- Iterate through arbitrary truncations, where the truncation m only
needs to describe words of total at most m. -/
theorem rowExchange_rec (hq : q ≠ 0) (t : K) (G : ℕ → List ℕ → Space K)
    (hzero : ∀ m w, w.sum = 0 → G m w = Z w)
    (hrow : ∀ m w, 0 < w.sum → w.sum ≤ m+1 →
      realize (G (m+1) w) = layerPolynomial q t m (G m) w) (m : ℕ) :
    RowExchange q m (G m) := by
  induction m with
  | zero => exact rowExchange_zero q _ (hzero 0)
  | succ m ih => exact ih.extend hq t (hzero _) (hrow m)


end LeanSF.HKOYEPositivity.ASEP
