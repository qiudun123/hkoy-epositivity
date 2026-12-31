module

public import Papers.HKOYEPositivity.QueueHomogeneous

/-! # Delete a column by setting its variable to zero -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

variable {K : Type*} [Field K] {q t : K}

theorem delete_installRow (L R : List ℕ) (b : ℕ) {f : Space K}
    (hf : ∀ w ∈ f.support, w.length = (L ++ b :: R).length) :
    ASEP.delete L.length (installRow (L ++ b :: R) f) =
      if b = 0 then installRow (L ++ R) (ASEP.delete L.length f) else 0 := by
  have hr : ASEP.delete L.length (installRow (L ++ b :: R) f) =
      (if b = 0 then (installRow (L ++ R)).comp (ASEP.delete L.length) else
        (0 : Space K →ₗ[K] Space K)) f := by
    apply on_support f ((ASEP.delete L.length).comp (installRow (L ++ b :: R)))
    intro w hw
    have hl := hf w hw
    obtain ⟨U,a,V,hu,rfl⟩ := split_word (i := L.length) (w := w) (by simp [hl])
    have he : stack (L ++ b :: R) (U ++ a :: V) =
        stack L U ++ (occupied b + a) :: stack R V := List.zipWith_append hu.symm
    have hh : stack (L ++ R) (U ++ V) = stack L U ++ stack R V := List.zipWith_append hu.symm
    have h1 := delete_Z (K := K) (stack L U) (stack R V) (occupied b + a)
    rw [stack_length hu] at h1
    rw [LinearMap.comp_apply, installRow_Z, he, h1]
    by_cases hb : b = 0
    · subst b
      rw [ite_eq_left rfl, LinearMap.comp_apply, ← hu, delete_Z]
      by_cases ha : a = 0 <;> simp [occupied,ha,installRow_Z,hh]
    · simp [occupied,hb]
  rw [hr]
  split <;> rfl

/-- Insert the missing zero into a shorter word. -/
def insertZero (i : ℕ) (w : List ℕ) := w.take i ++ 0 :: w.drop i

theorem insertZero_split {U : List ℕ} (V : List ℕ) {i : ℕ} (he : U.length = i) :
    insertZero i (U ++ V) = U ++ 0 :: V := by
  rw [insertZero, ← he, List.take_left, List.drop_left]

theorem split_cut {i : ℕ} {w : List ℕ} (hw : i ≤ w.length) :
    ∃ U V, U.length = i ∧ w = U ++ V :=
  ⟨_,_, by rw [List.length_take, min_eq_left hw], (List.take_append_drop i w).symm⟩

theorem sum_insertZero {M : Type*} [AddCommMonoid M] (m i j : ℕ)
    (f g : List ℕ → M)
    (h : ∀ U a V, U.length = i → V.length = j → (U ++ a :: V).sum ≤ m →
      f (U ++ a :: V) = if a = 0 then g (U ++ V) else 0) :
    ∑ w ∈ (wordBox m (i + (j+1))).toFinset, f w =
      ∑ w ∈ (wordBox m (i+j)).toFinset, g w := by
  symm
  apply Finset.sum_of_injOn (insertZero i)
  · intro v hv w hw he
    have hv' := (mem_wordBox.mp (List.mem_toFinset.mp hv)).1
    have hw' := (mem_wordBox.mp (List.mem_toFinset.mp hw)).1
    obtain ⟨U,V,hu,rfl⟩ := split_cut (i := i) (w := v) (by omega)
    obtain ⟨A,B,ha,rfl⟩ := split_cut (i := i) (w := w) (by omega)
    rw [insertZero_split _ hu, insertZero_split _ ha, concat_eq (hu.trans ha.symm)] at he
    rw [he.1, (List.cons.inj he.2).2]
  · intro w hw
    obtain ⟨hl,hs⟩ := mem_wordBox.mp (List.mem_toFinset.mp hw)
    obtain ⟨U,V,hu,rfl⟩ := split_cut (i := i) (w := w) (by omega)
    rw [insertZero_split _ hu]
    apply List.mem_toFinset.mpr
    apply mem_wordBox.mpr
    simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons] at hl hs ⊢
    omega
  · intro w hw hn
    obtain ⟨hl,hs⟩ := mem_wordBox.mp (List.mem_toFinset.mp hw)
    obtain ⟨U,a,V,hu,rfl⟩ := split_word (i := i) (w := w) (by omega)
    have hv : V.length = j := by simp only [List.length_append, List.length_cons] at hl; omega
    rw [h U a V hu hv hs]
    split
    · rename_i ha
      subst a
      apply False.elim
      apply hn
      refine ⟨U ++ V, List.mem_toFinset.mpr (mem_wordBox.mpr ?_), insertZero_split _ hu⟩
      simpa [hu,hv] using hs
    · rfl
  · intro w hw
    obtain ⟨hl,hs⟩ := mem_wordBox.mp (List.mem_toFinset.mp hw)
    obtain ⟨U,V,hu,rfl⟩ := split_cut (i := i) (w := w) (by omega)
    have hv : V.length = j := by simp only [List.length_append] at hl; omega
    rw [insertZero_split _ hu, h U 0 V hu hv (by simpa using hs), ite_eq_left rfl]

theorem queues_delete_step (q t : K) {L R : List ℕ} {b : ℕ}
    (hb : 0 < (L ++ b :: R).sum)
    (ih : ∀ U V : List ℕ, ∀ a : ℕ, (U ++ a :: V).sum < (L ++ b :: R).sum →
      ASEP.delete U.length (queues q t (U ++ a :: V)) =
        if a = 0 then queues q t (U ++ V) else 0) :
    ASEP.delete L.length (queues q t (L ++ b :: R)) =
      if b = 0 then queues q t (L ++ R) else 0 := by
  rw [queues_step q t hb, step, map_sum]
  by_cases hz : b = 0
  · subst b
    have he : (L ++ 0 :: R).sum = (L ++ R).sum := by simp
    rw [ite_eq_left rfl, queues_step q t (he ▸ hb), step, ← he,
      List.length_append, List.length_cons, List.length_append]
    apply sum_insertZero
    intro U a V hu hv hs
    have hf : ∀ w ∈ (queues q t (U ++ a :: V)).support,
        w.length = (L ++ 0 :: R).length := by
      intro w hw
      rw [(queues_homogeneous q t _ w hw).1]
      simp [hu,hv]
    have hi := ih U V a (by omega)
    rw [hu] at hi
    rw [map_smul, delete_installRow _ _ _ hf, ite_eq_left rfl, hi]
    by_cases ha : a = 0
    · subst a
      rw [ite_eq_left rfl, ite_eq_left rfl, List.zip_append hu.symm, List.zip_cons_cons,
        transfer_blank, List.zip_append hu.symm]
    · rw [ite_eq_right ha, ite_eq_right ha, map_zero, smul_zero]
  · rw [ite_eq_right hz]
    apply Finset.sum_eq_zero
    intro v hv
    have he := (mem_wordBox.mp (List.mem_toFinset.mp hv)).1
    rw [map_smul, delete_installRow L R b (fun w hw =>
      (queues_homogeneous q t _ w hw).1.trans he), ite_eq_right hz, smul_zero]

theorem queues_delete (q t : K) (L R : List ℕ) (b : ℕ) :
    ASEP.delete L.length (queues q t (L ++ b :: R)) =
      if b = 0 then queues q t (L ++ R) else 0 := by
  by_cases h : (L ++ b :: R).sum = 0
  · have he : b = 0 := by simp only [List.sum_append, List.sum_cons] at h; omega
    subst b
    rw [queues_zero q t h, delete_Z, queues_zero q t (by simpa using h : (L ++ R).sum = 0)]
  exact queues_delete_step _ _ (Nat.pos_of_ne_zero h) fun U V a _ => queues_delete q t U V a
termination_by (L ++ b :: R).sum
decreasing_by assumption

end LeanSF.HKOYEPositivity.MLQ
