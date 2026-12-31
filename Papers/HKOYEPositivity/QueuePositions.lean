module

public import Papers.HKOYEPositivity.QueueSix

/-! # Semantics of a nonvertical choice in the active strip

Before a choice the unmatched source is the rightmost active one.
The target is a distinct site and the crossing bit records precisely
the direction of its column relative to the source. The number skipped
is strictly less than the number of free sites.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

theorem linkSites_valid {w : Strip} {i j : ℕ} {e : Link} (h : (i,j,e) ∈ linkSites w) :
    0 < i ∧ i ≤ w.length ∧ 0 < j ∧ j ≤ w.length ∧ i ≠ j ∧
      (e.2.2 = true ↔ j < i) ∧ e.1 = free w ∧ e.2.1 < e.1 := by
  rw [linkSites] at h
  cases he : rightSource w with
  | none => simp [he] at h
  | some p =>
    obtain ⟨u,v⟩ := p
    have hw := (rightSource_spec he).1
    simp only [he,List.mem_append,List.mem_map,Prod.mk.injEq] at h
    rcases h with ⟨⟨a,b⟩,hp,rfl,rfl,rfl⟩ | ⟨⟨a,b⟩,hp,rfl,rfl,rfl⟩ <;>
      rw [hw,mem_targets.mp hp] <;>
      simp only [List.length_append,List.length_cons,free_append,free_cons,show free [1] = 0 by rfl,
        show free [2] = 1 by rfl,Bool.false_eq_true,true_iff,false_iff] <;>
      omega

theorem linkSites_unique (w : Strip) :
    ((linkSites w).map fun p => p.2.2).Nodup := by
  cases he : rightSource w with
  | none => simp [linkSites, he]
  | some p =>
    obtain ⟨u,v⟩ := p
    rw [linkSites_choices he]
    exact choice_links_nodup _ _

theorem histories_bounds {n : ℕ} {w : Strip} {H : History} (hh : H ∈ histories n w) :
    ∀ e ∈ H, e.2.1 < e.1 := by
  induction n generalizing w H with
  | zero =>
    rw [histories] at hh
    split at hh
    · obtain rfl := List.mem_singleton.mp hh
      simp
    · simp at hh
  | succ n ih =>
    rw [histories] at hh
    cases he : rightSource w with
    | none =>
      simp only [he] at hh
      split at hh
      · simp at hh
      · obtain rfl := List.mem_singleton.mp hh
        simp
    | some p =>
      obtain ⟨u,v⟩ := p
      simp only [he] at hh
      obtain ⟨⟨e,z⟩,hp,hx⟩ := List.mem_flatMap.mp hh
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hx
      have h : e ∈ (linkSites w).map fun p => p.2.2 := by
        rw [linkSites_choices he]
        exact List.mem_map.mpr ⟨(e,z),hp,rfl⟩
      obtain ⟨⟨i,j,a⟩,ha,h₁⟩ := List.mem_map.mp h
      change a = e at h₁
      subst a
      exact List.forall_mem_cons.mpr ⟨(linkSites_valid ha).2.2.2.2.2.2.2, ih hB⟩


end LeanSF.HKOYEPositivity.MLQ
