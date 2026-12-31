module

public import Papers.HKOYEPositivity.QueueVertical

/-! # The unique vertical queue and the full-row bijection

Removing a full bottom row removes one forced stage. It preserves
the matching weight and decreases every column count by one.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

variable {K : Type*} [Field K]

theorem catalog_cons_iff {b : List ℕ} {p : Stage} {D : Display} :
    p :: D ∈ catalog b ↔ 0 < b.sum ∧ p ∈ stages b ∧ D ∈ catalog p.1 := by
  by_cases h : b.sum = 0
  · simp [catalog_zero h, h]
  · simp [catalog_step (Nat.pos_of_ne_zero h), Nat.pos_of_ne_zero h]

theorem catalog_nil_iff {b : List ℕ} : [] ∈ catalog b ↔ b.sum = 0 := by
  by_cases h : b.sum = 0
  · simp [catalog_zero h, h]
  · simp [catalog_step (Nat.pos_of_ne_zero h), h]

theorem displayCounts_length {b : List ℕ} {D : Display} (h : D ∈ catalog b) :
    (displayCounts b D).length = b.length := by
  induction D generalizing b with
  | nil => rfl
  | cons p D ih =>
    obtain ⟨_,hp,hd⟩ := catalog_cons_iff.mp h
    rw [displayCounts, stack_length ((ih hd).trans
      ((mem_stages.mp hp).1.length_eq.trans (List.length_map ..)))]

/-- All rows above b, with no nonvertical choices. -/
def verticalDisplay (b : List ℕ) : Display :=
  if b.sum = 0 then [] else verticalStage b :: verticalDisplay (verticalStage b).1
termination_by b.sum
decreasing_by
  change (b.map Nat.pred).sum < b.sum
  have := pred_sum_le b (Nat.pos_of_ne_zero (by assumption))
  omega

theorem verticalDisplay_mem (b : List ℕ) : verticalDisplay b ∈ catalog b := by
  rw [verticalDisplay]
  split
  · exact catalog_nil_iff.mpr (by assumption)
  · rename_i h
    exact catalog_cons_iff.mpr ⟨Nat.pos_of_ne_zero h,verticalStage_mem b,
      verticalDisplay_mem (b.map Nat.pred)⟩
termination_by b.sum
decreasing_by
  have := pred_sum_le b (Nat.pos_of_ne_zero (by assumption))
  omega

theorem verticalDisplay_counts (b : List ℕ) : displayCounts b (verticalDisplay b) = b := by
  rw [verticalDisplay]
  split
  · rfl
  · rename_i h
    rw [displayCounts, verticalStage, verticalDisplay_counts, stack_pred]
termination_by b.sum
decreasing_by
  have := pred_sum_le b (Nat.pos_of_ne_zero (by assumption))
  omega

theorem verticalDisplay_weight (q t : K) (b : List ℕ) :
    displayWeight q t b (verticalDisplay b) = 1 := by
  rw [verticalDisplay]
  split
  · rfl
  · rename_i h
    rw [displayWeight, verticalStage, rowProduct_nil, one_mul, verticalDisplay_weight]
termination_by b.sum
decreasing_by
  have := pred_sum_le b (Nat.pos_of_ne_zero (by assumption))
  omega

theorem displayWeight_at_one {t : K} {b : List ℕ} {D : Display} (h : D ∈ catalog b) :
    displayWeight 1 t b D ≠ 0 ↔ D = verticalDisplay b := by
  constructor
  · induction D generalizing b with
    | nil => rw [verticalDisplay, ite_eq_left (catalog_nil_iff.mp h)]; simp
    | cons p D ih =>
      intro hn
      rw [displayWeight] at hn
      obtain ⟨hb,hp,hd⟩ := catalog_cons_iff.mp h
      obtain ⟨ha,hv⟩ := mul_ne_zero_iff.mp hn
      rw [verticalDisplay, ite_eq_right hb.ne', ih hd hv, vertical_of_one hb hp ha]
  · intro he
    rw [he, verticalDisplay_weight]
    exact one_ne_zero

theorem display_full_iff {b : List ℕ} (hb : 0 < b.sum)
    (hf : ∀ a ∈ b, 0 < a) (D : Display) :
    D ∈ catalog b ↔ ∃ E ∈ catalog (b.map Nat.pred), D = verticalStage b :: E := by
  constructor
  · intro h
    cases D with
    | nil => exact (hb.ne' (catalog_nil_iff.mp h)).elim
    | cons p D =>
      obtain ⟨_,hp,hd⟩ := catalog_cons_iff.mp h
      obtain rfl := vertical_of_full hp hf
      exact ⟨D,hd,rfl⟩
  · rintro ⟨E,hE,rfl⟩
    exact catalog_cons_iff.mpr ⟨hb,verticalStage_mem b,hE⟩

/-- The inverse is deletion of the first (forced) stage. -/
theorem full_row_bijection {b : List ℕ} (hb : 0 < b.sum) (hf : ∀ a ∈ b, 0 < a) :
    Set.BijOn (verticalStage b :: ·) {E | E ∈ catalog (b.map Nat.pred)} {D | D ∈ catalog b} := by
  refine ⟨fun E h => (display_full_iff hb hf _).mpr ⟨E,h,rfl⟩,
    fun _ _ _ _ h => (List.cons.inj h).2, ?_⟩
  intro D hD
  obtain ⟨E,hE,rfl⟩ := (display_full_iff hb hf _).mp hD
  exact ⟨E,hE,rfl⟩

theorem full_row_weight (q t : K) (b : List ℕ) (E : Display) :
    displayWeight q t b (verticalStage b :: E) = displayWeight q t (b.map Nat.pred) E := by
  rw [displayWeight, verticalStage, rowProduct_nil, one_mul]

theorem full_row_counts {b : List ℕ} (hf : ∀ a ∈ b, 0 < a)
    {E : Display} (hE : E ∈ catalog (b.map Nat.pred)) :
    displayCounts b (verticalStage b :: E) =
      (displayCounts (b.map Nat.pred) E).map Nat.succ := by
  have he : (b.map Nat.pred).map Nat.succ = b := by
    rw [List.map_map]
    exact List.map_congr_left (g := id) (fun a ha => Nat.succ_pred_eq_of_pos (hf a ha))
      |>.trans (List.map_id _)
  rw [displayCounts, verticalStage, ← stack_succ (displayCounts_length hE), he]


end LeanSF.HKOYEPositivity.MLQ
