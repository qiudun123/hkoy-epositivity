module

public import Papers.HKOYEPositivity.QueueMatching
import Mathlib.Tactic.Ring

/-! # Explicit enumeration of partners of a fixed label

After the forced vertical pairs have been removed, process the remaining
sources from right to left. The list of triples records the number of free
balls, the number skipped, and whether this match crosses the cut.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

abbrev Link := ℕ × ℕ × Bool
abbrev History := List Link

/-- The unique decomposition at the rightmost unmatched upper ball. -/
def rightSource : Strip → Option (Strip × Strip)
  | [] => none
  | a :: w =>
    match rightSource w with
    | some (u,v) => some (a :: u,v)
    | none => if a = 1 then some ([],w) else none

theorem rightSource_none {w : Strip} : rightSource w = none ↔ 1 ∉ w := by
  induction w with
  | nil => simp [rightSource]
  | cons a w ih =>
    rw [rightSource]
    cases h : rightSource w with
    | none => simp [ih.mp h, eq_comm (a := a) (b := 1)]
    | some p =>
      have hh : 1 ∈ w := by by_contra hn; simp [ih.mpr hn] at h
      simp [hh]

theorem rightSource_spec {w u v : Strip} (h : rightSource w = some (u,v)) :
    w = u ++ 1 :: v ∧ 1 ∉ v := by
  induction w generalizing u with
  | nil => simp [rightSource] at h
  | cons a w ih =>
    rw [rightSource] at h
    cases he : rightSource w with
    | none =>
      rw [he] at h
      by_cases ha : a = 1
      · simp [ha] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨by simp [ha], rightSource_none.mp he⟩
      · simp [ha] at h
    | some p =>
      obtain ⟨l,r⟩ := p
      rw [he] at h
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨congrArg (a :: ·) (ih he).1, (ih he).2⟩

/-- The result of one choice, retaining multiplicities. -/
def choices (u v : Strip) : List (Link × Strip) :=
  let f := free u + free v
  (targets v).map (fun p => ((f, free p.1, false), u ++ (p.1 ++ p.2))) ++
  (targets u).map (fun p => ((f, free v + free p.1, true), (p.1 ++ p.2) ++ v))

theorem choice_length {u v w : Strip} {e : Link} (h : (e,w) ∈ choices u v) :
    w.length + 2 = (u ++ 1 :: v).length := by
  simp only [choices, List.mem_append, List.mem_map] at h
  rcases h with ⟨⟨a,b⟩,hp,h⟩ | ⟨⟨a,b⟩,hp,h⟩ <;>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;> rw [mem_targets.mp hp] <;>
    simp only [List.length_append, List.length_cons] <;> omega

/-- List all valid histories. Each choice removes two sites, so the
original strip length is always sufficient fuel. -/
def histories : ℕ → Strip → List History
  | 0, w => if w = [] then [[]] else []
  | n+1, w =>
    match rightSource w with
    | none => if 2 ∈ w then [] else [[]]
    | some (u,v) => (choices u v).flatMap fun p =>
        (histories n p.2).map (p.1 :: ·)

variable {K : Type*} [Field K] {q z : K}

/-- Match weight with z specialized later to t to the label offset. -/
noncomputable def wt (q z : K) (e : Link) : K :=
  (1-q) * q^e.2.1 / (1-z*q^e.1) * (if e.2.2 then z else 1)

noncomputable def weight (q z : K) (L : History) : K := (L.map (wt q z)).prod

theorem choices_sum (q z : K) (f : Strip → K) (u v : Strip) :
    ((choices u v).map fun p => wt q z p.1 * f p.2).sum = pick q z f u v := by
  unfold pick scan
  simp only [choices, List.map_append, List.map_map, List.sum_append, mul_add, times_sum]
  congr 1 <;> apply congrArg List.sum <;> apply List.map_congr_left <;> intro p _ <;>
    simp only [Function.comp_def, wt, Bool.false_eq_true, ↓reduceIte, pow_add] <;> ring

theorem weight_flatMap {α : Type*} (q z : K) (l : List α) (f : α → List History) :
    ((l.flatMap f).map (weight q z)).sum =
      (l.map fun p => ((f p).map (weight q z)).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- The rational trace is the sum of weights of all valid right-to-left histories. -/
theorem histories_sum (hq : q ≠ 0) (h : Regular q z) {n : ℕ} (w : Strip)
    (hw : w.length ≤ n) :
    ((histories n w).map (weight q z)).sum = trace q z w := by
  induction n generalizing w with
  | zero =>
    have h0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    rw [trace_free h [] (by simp)]
    simp [histories, weight]
  | succ n ih =>
    rw [histories]
    cases he : rightSource w with
    | none =>
      rw [trace_free h w (rightSource_none.mp he)]
      by_cases ht : 2 ∈ w <;> simp [ht, weight]
    | some p =>
      obtain ⟨u,v⟩ := p
      obtain ⟨rfl,_⟩ := rightSource_spec he
      rw [trace_pick hq h, ← choices_sum, weight_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨e,l⟩ hp
      have hl := choice_length hp
      have hi := ih l (by omega)
      rw [← hi, times_sum, List.map_map]
      rfl

/-- At q=1 only vertical matches can have nonzero weight. -/
theorem trace_at_one (h : Regular 1 z) (w : Strip) :
    trace 1 z w = if 1 ∈ w ∨ 2 ∈ w then 0 else 1 := by
  by_cases hx : 1 ∈ w
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem hx
    rw [trace_pick one_ne_zero h]
    simp [pick]
  · rw [trace_free h w hx]
    simp [hx]

end LeanSF.HKOYEPositivity.MLQ
