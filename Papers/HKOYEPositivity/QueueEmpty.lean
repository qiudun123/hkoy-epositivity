module

public import Papers.HKOYEPositivity.QueueCut
public import Papers.HKOYEPositivity.QueueDelete
public import Papers.HKOYEPositivity.QueueCatalog

/-! # Inserting an empty site in two adjacent rows -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

variable {i : ℕ} {b v : List ℕ}

theorem sum_insertZero_word (i : ℕ) (b : List ℕ) : (insertZero i b).sum = b.sum := by
  rw [insertZero,List.sum_append,List.sum_cons,zero_add,← List.sum_append,List.take_append_drop]

theorem length_insertZero (i : ℕ) (b : List ℕ) : (insertZero i b).length = b.length+1 := by
  simp only [insertZero,List.length_append,List.length_cons,List.length_take,List.length_drop]
  omega

theorem get_insertZero (hi : i ≤ b.length) : (insertZero i b)[i]? = some 0 := by
  obtain ⟨L,R,hl,rfl⟩ := split_cut hi
  rw [insertZero_split _ hl, List.getElem?_append_right hl.le, hl, Nat.sub_self]
  rfl

theorem erase_insertZero (hi : i ≤ b.length) : (insertZero i b).eraseIdx i = b := by
  obtain ⟨L,R,hl,rfl⟩ := split_cut hi
  rw [insertZero_split _ hl,List.eraseIdx_append_of_length_le hl.le,hl,Nat.sub_self]
  rfl

theorem exists_insertZero (h : b[i]? = some 0) :
    ∃ w, i ≤ w.length ∧ b = insertZero i w := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨L,a,R,hl,rfl⟩ := split_word hi
  rw [List.getElem?_append_right hl.le,hl,Nat.sub_self] at h
  have ha : a = 0 := Option.some.inj h
  refine ⟨L ++ R, by simp [hl], ?_⟩
  rw [ha,insertZero_split _ hl]

theorem stack_zero_iff :
    (stack b v)[i]? = some 0 ↔ b[i]? = some 0 ∧ v[i]? = some 0 := by
  rw [stack,List.getElem?_zipWith]
  cases b[i]? <;> cases v[i]? <;> simp [occupied]

theorem stack_insertZero (hi : i ≤ b.length) (hv : v.length = b.length) :
    stack (insertZero i b) (insertZero i v) = insertZero i (stack b v) := by
  obtain ⟨L,R,hl,rfl⟩ := split_cut hi
  obtain ⟨U,V,hu,rfl⟩ := split_cut (hv.symm ▸ hi : i ≤ v.length)
  have he : U.length = L.length := hu.trans hl.symm
  rw [insertZero_split _ hl,insertZero_split _ hu]
  have hs : stack (L ++ R) (U ++ V) = stack L U ++ stack R V := List.zipWith_append he.symm
  rw [hs, insertZero_split _ ((stack_length he).trans hl)]
  exact List.zipWith_append he.symm

theorem stage_insertZero_iff (hi : i ≤ b.length) (hv : v.length = b.length) (H : Matches) :
    (insertZero i v,H) ∈ stages (insertZero i b) ↔ (v,H) ∈ stages b := by
  obtain ⟨L,R,hl,rfl⟩ := split_cut hi
  obtain ⟨U,V,hu,rfl⟩ := split_cut (hv.symm ▸ hi : i ≤ v.length)
  have he : U.length = L.length := hu.trans hl.symm
  simp only [mem_stages, List.sum_append, List.sum_cons, zero_add, insertZero_split _ hl, insertZero_split _ hu,
    List.zip_append he.symm, List.zip_cons_cons, matchList_blank, List.map_append, List.map_cons,
    show Nat.pred 0 = 0 from rfl]
  apply and_congr_left'
  exact ⟨fun h => (List.perm_middle.symm.trans (h.trans List.perm_middle)).cons_inv,
    fun h => List.perm_middle.trans ((h.cons 0).trans List.perm_middle.symm)⟩


end LeanSF.HKOYEPositivity.MLQ
