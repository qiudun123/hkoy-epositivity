module

public import Papers.HKOYEPositivity.QueueAtOne
public import Papers.HKOYEPositivity.QueueEmpty

/-! # Weight-preserving bijection for deletion of an empty column -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

variable {K : Type*} [Field K] {i : ℕ} {b : List ℕ} {D : Display}

/-- Add a zero in every row without changing a single recorded link. -/
def insertColumn (i : ℕ) (D : Display) : Display :=
  D.map fun p => (insertZero i p.1,p.2)

/-- Remove a column, retaining the ordered record of every match. -/
def eraseColumn (i : ℕ) (D : Display) : Display :=
  D.map fun p => (p.1.eraseIdx i,p.2)

theorem stage_length {p : Stage} (hp : p ∈ stages b) : p.1.length = b.length :=
  (mem_stages.mp hp).1.length_eq.trans (List.length_map ..)

theorem erase_insertColumn (hi : i ≤ b.length) (h : D ∈ catalog b) :
    eraseColumn i (insertColumn i D) = D := by
  induction D generalizing b with
  | nil => rfl
  | cons p D ih =>
    obtain ⟨_,hp,hD⟩ := catalog_cons_iff.mp h
    have he : i ≤ p.1.length := hi.trans_eq (stage_length hp).symm
    change ((insertZero i p.1).eraseIdx i,p.2) :: eraseColumn i (insertColumn i D) = p :: D
    rw [erase_insertZero he,ih he hD]

theorem insertColumn_mem (hi : i ≤ b.length) (h : D ∈ catalog b) :
    insertColumn i D ∈ catalog (insertZero i b) := by
  induction D generalizing b with
  | nil => simpa only [insertColumn,List.map_nil,catalog_nil_iff,sum_insertZero_word] using
      catalog_nil_iff.mp h
  | cons p D ih =>
    obtain ⟨hb,hp,hD⟩ := catalog_cons_iff.mp h
    have he : i ≤ p.1.length := hi.trans_eq (stage_length hp).symm
    exact catalog_cons_iff.mpr ⟨by rw [sum_insertZero_word]; exact hb,
      (stage_insertZero_iff hi (stage_length hp) p.2).mpr hp, ih he hD⟩

theorem insertColumn_counts (hi : i ≤ b.length) (h : D ∈ catalog b) :
    displayCounts (insertZero i b) (insertColumn i D) = insertZero i (displayCounts b D) := by
  induction D generalizing b with
  | nil => rfl
  | cons p D ih =>
    obtain ⟨_,hp,hD⟩ := catalog_cons_iff.mp h
    have he : i ≤ p.1.length := hi.trans_eq (stage_length hp).symm
    change stack (insertZero i b) (displayCounts (insertZero i p.1) (insertColumn i D)) = _
    rw [displayCounts, ih he hD, stack_insertZero hi ((displayCounts_length hD).trans
      (stage_length hp))]

theorem insertColumn_weight (q t : K) (i : ℕ) (b : List ℕ) (D : Display) :
    displayWeight q t (insertZero i b) (insertColumn i D) = displayWeight q t b D := by
  induction D generalizing b with
  | nil => rfl
  | cons p D ih =>
    change rowProduct q t ((insertZero i b).sum-1) p.2 *
      displayWeight q t (insertZero i p.1) (insertColumn i D) = _
    rw [displayWeight, sum_insertZero_word, ih]

theorem displayCounts_bottom_zero (h : (displayCounts b D)[i]? = some 0) : b[i]? = some 0 := by
  cases D with
  | nil => exact h
  | cons p D => exact (stack_zero_iff.mp h).1

theorem empty_column_preimage (hi : i ≤ b.length) (h : D ∈ catalog (insertZero i b))
    (hz : (displayCounts (insertZero i b) D)[i]? = some 0) :
    ∃ E ∈ catalog b, insertColumn i E = D := by
  induction D generalizing b with
  | nil =>
    rw [catalog_nil_iff,sum_insertZero_word] at h
    exact ⟨[],catalog_nil_iff.mpr h,rfl⟩
  | cons p D ih =>
    obtain ⟨hb,hp,hD⟩ := catalog_cons_iff.mp h
    rw [sum_insertZero_word] at hb
    rw [displayCounts] at hz
    have hz' := (stack_zero_iff.mp hz).2
    obtain ⟨v,hv,he⟩ := exists_insertZero (displayCounts_bottom_zero hz')
    obtain ⟨u,H⟩ := p
    change u = insertZero i v at he
    subst u
    have hl := stage_length hp
    change (insertZero i v).length = _ at hl
    rw [length_insertZero,length_insertZero] at hl
    obtain ⟨E,hE,rfl⟩ := ih hv hD hz'
    exact ⟨(v,H) :: E,catalog_cons_iff.mpr
      ⟨hb,(stage_insertZero_iff hi (Nat.succ.inj hl) _).mp hp,hE⟩,rfl⟩

theorem empty_column_bijection (hi : i ≤ b.length) :
    Set.BijOn (insertColumn i) {E | E ∈ catalog b}
      {D | D ∈ catalog (insertZero i b) ∧ (displayCounts (insertZero i b) D)[i]? = some 0} := by
  refine ⟨?_,?_,fun _ h => empty_column_preimage hi h.1 h.2⟩
  · intro E hE
    exact ⟨insertColumn_mem hi hE, by
      rw [insertColumn_counts hi hE,get_insertZero (hi.trans_eq (displayCounts_length hE).symm)]⟩
  · intro E hE F hF h
    exact (erase_insertColumn hi hE).symm.trans
      ((congrArg (eraseColumn i) h).trans (erase_insertColumn hi hF))

theorem eraseColumn_weight (q t : K) (hi : i ≤ b.length)
    (h : D ∈ catalog (insertZero i b)) (hz : (displayCounts (insertZero i b) D)[i]? = some 0) :
    eraseColumn i D ∈ catalog b ∧
    displayWeight q t b (eraseColumn i D) = displayWeight q t (insertZero i b) D := by
  obtain ⟨E,hE,rfl⟩ := empty_column_preimage hi h hz
  rw [erase_insertColumn hi hE,insertColumn_weight]
  exact ⟨hE,rfl⟩

/-- An occupied bottom site supplies an actual variable factor. -/
theorem occupied_divides (q t : K) (hi : i < b.length) (hb : b[i] ≠ 0) :
    MvPolynomial.X i ∣ realize (queues q t b) := by
  have hs : 0 < b.sum := (Nat.pos_of_ne_zero hb).trans_le
    (letter_le (le_refl b.sum) _ (List.getElem_mem hi))
  rw [layer_realize _ _ hs, layerPolynomial, rowFactor_product]
  apply dvd_mul_of_dvd_left
  apply Finset.dvd_prod_of_mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
    by rw [List.toFinsupp_apply_lt _ _ hi]; exact hb⟩


end LeanSF.HKOYEPositivity.MLQ
