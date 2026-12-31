module

public import Papers.HKOYEPositivity.QueueMatchList

/-! # Blank columns leave all link histories unchanged

Deleting inactive sites commutes with the rightmost source search
and the list of available targets. In particular the order of matches,
free counts, skip counts and crossing bits are preserved individually.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

/-- Suppress the sites which do not participate in a strip. -/
def compact (w : Strip) : Strip := w.filter (· != 0)

theorem compact_append (u v : Strip) : compact (u ++ v) = compact u ++ compact v :=
  List.filter_append _ _

theorem compact_cons (a : Fin 4) (w : Strip) :
    compact (a :: w) = if a = 0 then compact w else a :: compact w := by
  by_cases h : a = 0 <;> simp [compact,h]

theorem compact_free (w : Strip) : free (compact w) = free w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [compact_cons, free_cons a w]
    split
    · rename_i h
      rw [h, show free [0] = 0 from rfl, zero_add, ih]
    · rw [free_cons, ih]

theorem compact_source (w : Strip) :
    rightSource (compact w) = (rightSource w).map fun p => (compact p.1, compact p.2) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases h : rightSource w with
    | none =>
      rw [h] at ih
      by_cases ha : a = 0
      · simp [ha,compact_cons,rightSource,h,ih]
      · simp [ha,compact_cons,rightSource,h,ih]
        split <;> rfl
    | some p =>
      obtain ⟨u,v⟩ := p
      rw [h] at ih
      by_cases ha : a = 0 <;> simp [ha,compact_cons,rightSource,h,ih]

theorem compact_targets (w : Strip) :
    targets (compact w) = (targets w).map fun p => (compact p.1, compact p.2) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a = 0
    · subst a
      simpa [compact_cons,targets,Function.comp_def] using ih
    · by_cases ha : a = 2 <;> simp [ha,h,compact_cons,targets,Function.comp_def,ih]
      rfl

theorem compact_choices (u v : Strip) :
    choices (compact u) (compact v) = (choices u v).map fun p => (p.1, compact p.2) := by
  simp only [choices, compact_targets, compact_free, List.map_append, List.map_map,
    Function.comp_def, compact_append]

theorem histories_compact {n : ℕ} {w : Strip} (h : w.length ≤ n) :
    histories n (compact w) = histories n w := by
  induction n generalizing w with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]
    rfl
  | succ n ih =>
    rw [histories, histories, compact_source]
    cases hw : rightSource w with
    | none =>
      have he : 2 ∈ compact w ↔ 2 ∈ w := by simp [compact]
      simp only [Option.map_none, he]
    | some p =>
      obtain ⟨u,v⟩ := p
      simp only [Option.map_some, compact_choices, List.flatMap_map]
      apply List.flatMap_congr
      rintro ⟨e,s⟩ hs
      have hc := choice_length hs
      rw [(rightSource_spec hw).1] at h
      rw [ih (w := s) (by omega)]

theorem histories_stable {n k : ℕ} {w : Strip} (hn : w.length ≤ n) (hk : w.length ≤ k) :
    histories n w = histories k w := by
  induction n generalizing w k with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]
    cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]; rfl
    | succ k =>
      rw [histories, histories]
      cases hw : rightSource w with
      | none => rfl
      | some p =>
        obtain ⟨u,v⟩ := p
        apply List.flatMap_congr
        rintro ⟨e,s⟩ hs
        have hc := choice_length hs
        rw [(rightSource_spec hw).1] at hn hk
        rw [ih (w := s) (k := k) (by omega) (by omega)]

theorem histories_blank (u v : Strip) :
    histories (u ++ 0 :: v).length (u ++ 0 :: v) =
      histories (u ++ v).length (u ++ v) := by
  rw [← histories_compact le_rfl, compact_append, compact_cons, ite_eq_left rfl,
    ← compact_append, histories_compact (by simp), histories_stable (k := (u ++ v).length)
      (by simp) le_rfl]

theorem rowHistories_blank (m : ℕ) (L R : Layer) {r : ℕ} (hr : r ≤ m) :
    rowHistories m (L ++ (0,0) :: R) r = rowHistories m (L ++ R) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hh : code (r+1) (lower m 0) 0 = 0 := by
      simp [code,lower,show ¬ m+2 ≤ r+1 by omega,show m ≠ r by omega]
    have hx := histories_blank (strip m (r+1) L) (strip m (r+1) R)
    simp only [List.length_append,List.length_cons,show ∀ w, (strip m (r+1) w).length = w.length
      from fun w => List.length_map ..] at hx
    rw [rowHistories, rowHistories, strip_append, strip_cons, hh, strip_append,
      List.length_append, List.length_cons, List.length_append, hx, ih (by omega)]

theorem matchList_blank (m : ℕ) (L R : Layer) :
    matchList m (L ++ (0,0) :: R) = matchList m (L ++ R) := by
  have he : (L ++ (0,0) :: R).all (fun p => p.2 < lower m p.1) =
      (L ++ R).all (fun p => p.2 < lower m p.1) := by
    simp [lower]
  rw [matchList, matchList, he, rowHistories_blank _ _ _ le_rfl]


end LeanSF.HKOYEPositivity.MLQ
