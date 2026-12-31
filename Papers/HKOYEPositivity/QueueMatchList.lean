module

public import Papers.HKOYEPositivity.QueueVector

/-! # Executable choices for all labels in one pair of rows

A record contains the histories at every label, including the empty
histories. Each nonvertical link records the number of free sites, the
number skipped, and the crossing bit. Different targets have different
skip counts on each side of the cut.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

theorem target_ranks (w : Strip) :
    (targets w).Pairwise (fun a b => free a.1 < free b.1) := by
  induction w with
  | nil => simp [targets]
  | cons a w ih =>
    have hm : ((targets w).map (fun p => (a :: p.1,p.2))).Pairwise
        (fun x y => free x.1 < free y.1) := by
      rw [List.pairwise_map]
      exact ih.imp fun {p q} h => by
        rw [free_cons a p.1, free_cons a q.1, Nat.add_lt_add_iff_left]
        exact h
    rw [targets]
    split
    · next he =>
      subst a
      rw [List.singleton_append, List.pairwise_cons]
      refine ⟨?_,hm⟩
      intro x hx
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
      change 0 < free (2 :: p.1)
      rw [free_cons]
      exact Nat.add_pos_left (show 0 < free [2] by decide) _
    · exact hm

theorem choice_links_nodup (u v : Strip) : ((choices u v).map Prod.fst).Nodup := by
  simp only [choices, List.map_append, List.map_map, List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact (target_ranks v).imp fun h he => h.ne (congrArg (fun e : Link => e.2.1) he)
  · rw [List.Nodup, List.pairwise_map]
    exact (target_ranks u).imp fun h he =>
      h.ne (Nat.add_left_cancel (congrArg (fun e : Link => e.2.1) he))
  · intro a ha b hb he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
    exact Bool.false_ne_true (congrArg (fun e : Link => e.2.2) he)

/-- Prefix an injective choice to a list of continuations. -/
theorem nodup_branches {α β : Type*} (l : List α) (f : α → β) (g : α → List (List β))
    (hf : (l.map f).Nodup) (hg : ∀ a ∈ l, (g a).Nodup) :
    (l.flatMap fun a => (g a).map (List.cons (f a))).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a ha => (hg a ha).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
  rw [List.Nodup, List.pairwise_map] at hf
  apply hf.imp
  intro a b h x ha hb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,he⟩ := List.mem_map.mp hb
  exact h (List.cons.inj he).1.symm

theorem histories_nodup (n : ℕ) (w : Strip) : (histories n w).Nodup := by
  induction n generalizing w with
  | zero => rw [histories]; split <;> simp
  | succ n ih =>
    rw [histories]
    cases h : rightSource w with
    | none => simp only; split <;> simp
    | some p =>
      obtain ⟨u,v⟩ := p
      exact nodup_branches (choices u v) Prod.fst (fun p => histories n p.2)
        (choice_links_nodup u v) fun _ _ => ih _

/-- All link histories of one row, ordered from the largest label to the smallest. -/
abbrev Matches := List History

def rowHistories (m : ℕ) (w : Layer) : ℕ → List Matches
  | 0 => [[]]
  | r+1 => (histories w.length (strip m (r+1) w)).flatMap fun h =>
    (rowHistories m w r).map (h :: ·)

theorem rowHistories_nodup (m : ℕ) (w : Layer) (r : ℕ) :
    (rowHistories m w r).Nodup := by
  induction r with
  | zero => simp [rowHistories]
  | succ r ih =>
    exact nodup_branches _ id (fun _ => rowHistories m w r)
      (by rw [List.map_id]; exact histories_nodup _ _) (fun _ _ => ih)

def matchList (m : ℕ) (w : Layer) : List Matches :=
  if w.all (fun p => p.2 < lower m p.1) then rowHistories m w m else []

theorem matchList_nodup (m : ℕ) (w : Layer) : (matchList m w).Nodup := by
  rw [matchList]
  split
  · exact rowHistories_nodup _ _ _
  · exact List.nodup_nil

variable {K : Type*} [Field K] {q t : K}

noncomputable def rowProduct (q t : K) : ℕ → Matches → K
  | 0, _ => 1
  | _+1, [] => 1
  | r+1, h :: H => weight q (t^(r+1)) h * rowProduct q t r H

theorem flatSum {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

theorem rowHistories_sum (h : Admissible q t) (m : ℕ) (w : Layer) (r : ℕ) :
    ((rowHistories m w r).map (rowProduct q t r)).sum =
      ∏ j ∈ levels r, trace q (t^j) (strip m j w) := by
  induction r with
  | zero => simp [rowHistories, rowProduct, levels]
  | succ r ih =>
    have he : levels (r+1) = insert (r+1) (levels r) := by
      ext i
      simp only [levels, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [he, Finset.prod_insert (by simp [levels]), ← ih, ← histories_sum h.1 (h.2 _ (Nat.succ_pos _))
      (n := w.length) _ (by simp [strip]), rowHistories, flatSum, mul_comm, times_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [mul_comm, times_sum, List.map_map]
    rfl

theorem matchList_sum (h : Admissible q t) (m : ℕ) (w : Layer) :
    ((matchList m w).map (rowProduct q t m)).sum = transfer q t m w := by
  classical
  have he : w.all (fun p => p.2 < lower m p.1) = true ↔ Allowed m w := by
    simp [Allowed]
  rw [matchList, transfer]
  simp only [he]
  split
  · exact rowHistories_sum h _ _ _
  · rfl


end LeanSF.HKOYEPositivity.MLQ
