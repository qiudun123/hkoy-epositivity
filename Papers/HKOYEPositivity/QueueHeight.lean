module

public import Papers.HKOYEPositivity.QueueBijection

/-! # Shape of the ball array encoded by a queue

A display stores transitions, including the last transition to the
empty row. The physical rows stop just before that empty row.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

variable {b : List ℕ} {D : Display}

/-- Physical rows from bottom to top. In row j (zero-based), a positive
entry a denotes a ball of label a+j, and zero denotes an empty site. -/
def displayRows (b : List ℕ) : Display → List (List ℕ)
  | [] => []
  | p :: D => b :: displayRows p.1 D

theorem displayRows_length (b : List ℕ) (D : Display) :
    (displayRows b D).length = D.length := by
  induction D generalizing b with
  | nil => rfl
  | cons p D ih => rw [displayRows,List.length_cons,ih,List.length_cons]

theorem displayRows_width (h : D ∈ catalog b) {v : List ℕ} (hv : v ∈ displayRows b D) :
    v.length = b.length ∧ 0 < v.sum := by
  induction D generalizing b with
  | nil => simp [displayRows] at hv
  | cons p D ih =>
    obtain ⟨hb,hp,hD⟩ := catalog_cons_iff.mp h
    rw [displayRows,List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨rfl,hb⟩
    · obtain ⟨h₁,h₂⟩ := ih hD hv
      exact ⟨h₁.trans (stage_length hp),h₂⟩

theorem displayRows_labels (h : D ∈ catalog b) {j : ℕ} {v : List ℕ}
    (hv : (displayRows b D)[j]? = some v) :
    v.Perm (b.map fun a => a-j) := by
  induction D generalizing b j with
  | nil => simp [displayRows] at hv
  | cons p D ih =>
    rw [displayRows] at hv
    cases j with
    | zero =>
      have he : b = v := Option.some.inj hv
      simp [he]
    | succ j =>
      obtain ⟨_,hp,hD⟩ := catalog_cons_iff.mp h
      have he := (ih hD (j := j) hv).trans ((mem_stages.mp hp).1.map fun a => a-j)
      simpa only [List.map_map, Function.comp_def, Nat.pred_eq_sub_one, Nat.sub_sub,
        Nat.add_comm 1] using he

theorem display_height_le (h : D ∈ catalog b) (n : ℕ) :
    D.length ≤ n ↔ ∀ a ∈ b, a ≤ n := by
  induction D generalizing n b with
  | nil =>
    have hb := catalog_nil_iff.mp h
    exact ⟨fun _ => letter_le (hb.trans_le (Nat.zero_le n)),fun _ => Nat.zero_le _⟩
  | cons p D ih =>
    obtain ⟨hb,hp,hD⟩ := catalog_cons_iff.mp h
    cases n with
    | zero =>
      constructor
      · simp
      · intro he
        have hz : b.sum = 0 := by
          clear hb hp h
          induction b with
          | nil => rfl
          | cons a b ih =>
            rw [List.forall_mem_cons] at he
            rw [List.sum_cons, Nat.eq_zero_of_le_zero he.1, ih he.2, zero_add]
        exact (hb.ne' hz).elim
    | succ n =>
      rw [List.length_cons,Nat.succ_le_succ_iff,ih hD]
      have he := (mem_stages.mp hp).1
      constructor
      · intro hv a ha
        have hx := hv _ (he.mem_iff.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))
        rw [Nat.pred_eq_sub_one] at hx
        omega
      · intro hv a ha
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (he.mem_iff.mp ha)
        specialize hv u hu
        rw [Nat.pred_eq_sub_one]
        omega

theorem display_height (h : D ∈ catalog b) : D.length = b.max?.getD 0 := by
  cases he : b.max? with
  | none =>
    have hb := List.max?_eq_none_iff.mp he
    exact Nat.eq_zero_of_le_zero ((display_height_le h 0).mpr (by simp [hb]))
  | some n =>
    obtain ⟨hn,hn'⟩ := List.max?_eq_some_iff.mp he
    exact Nat.le_antisymm ((display_height_le h n).mpr hn')
      ((display_height_le h D.length).mp le_rfl n hn)

theorem displayCounts_sum (h : D ∈ catalog b) : (displayCounts b D).sum = b.sum := by
  induction D generalizing b with
  | nil => rfl
  | cons p D ih =>
    obtain ⟨_,hp,hD⟩ := catalog_cons_iff.mp h
    rw [displayCounts,stack_sum ((displayCounts_length hD).trans (stage_length hp)),
      ih hD,(mem_stages.mp hp).1.sum_eq,pred_sum]

/-- Count the occupied sites in a fixed physical column. -/
def ballsIn (i : ℕ) (rows : List (List ℕ)) : ℕ :=
  rows.countP fun v => v[i]?.getD 0 != 0

theorem displayCounts_column (h : D ∈ catalog b) {i : ℕ} (hi : i < b.length) :
    (displayCounts b D)[i]? = some (ballsIn i (displayRows b D)) := by
  induction D generalizing b with
  | nil =>
    have hz := letter_le (catalog_nil_iff.mp h).le _ (List.getElem_mem hi)
    change b[i]? = some 0
    rw [List.getElem?_eq_getElem hi,Nat.eq_zero_of_le_zero hz]
  | cons p D ih =>
    obtain ⟨_,hp,hD⟩ := catalog_cons_iff.mp h
    have he : i < p.1.length := hi.trans_eq (stage_length hp).symm
    rw [displayCounts,stack,List.getElem?_zipWith,ih hD he,displayRows]
    by_cases h₀ : b[i] = 0 <;>
      simp [List.getElem?_eq_getElem hi,ballsIn,occupied,h₀,Nat.add_comm]

theorem vertical_rows (b : List ℕ) {v : List ℕ} {j : ℕ}
    (hv : (displayRows b (verticalDisplay b))[j]? = some v) :
    v = b.map fun a => a-j := by
  rw [verticalDisplay] at hv
  split at hv
  · simp [displayRows] at hv
  · rw [displayRows] at hv
    cases j with
    | zero =>
      have he : b = v := Option.some.inj hv
      simp [he]
    | succ j =>
      have he := vertical_rows (b.map Nat.pred) (j := j) hv
      simpa only [List.map_map,Function.comp_def,Nat.pred_eq_sub_one,Nat.sub_sub,
        Nat.add_comm 1] using he
termination_by j


end LeanSF.HKOYEPositivity.MLQ
