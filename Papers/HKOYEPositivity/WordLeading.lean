module

public import Papers.HKOYEPositivity.WordDual
public import Papers.HKOYEPositivity.WordBlocks

/-! # Normalization along a rearrangement orbit

The deletion and raising equations alone imply that among monomials
with the same rearrangement type exactly the indexed one has nonzero
coefficient, and this coefficient is one.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

variable {K : Type*} [Field K] {q t : K} {A : WordBasis K}

theorem Z_apply (w v : List ℕ) : (Z w : Space K) v = if w = v then 1 else 0 :=
  Finsupp.single_apply

theorem delete_apply (p : Space K) (L R : List ℕ) :
    delete L.length p (L ++ R) = p (L ++ 0 :: R) := by
  apply on_support p ((Finsupp.lapply (L ++ R)).comp (delete L.length))
    (Finsupp.lapply (L ++ 0 :: R))
  intro w _
  rw [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lapply_apply, Z_apply]
  by_cases hs : w.length ≤ L.length
  · have hne : w ≠ L ++ 0 :: R := by
      intro h
      simp only [h, List.length_append, List.length_cons] at hs
      omega
    rw [delete_short hs, ite_eq_right hne, Finsupp.zero_apply]
  obtain ⟨U,a,V,hu,rfl⟩ := split_word (lt_of_not_ge hs)
  rw [← hu, delete_Z]
  cases a with
  | zero => simp only [ite_true, Z_apply, concat_eq hu, List.cons.injEq, true_and]
  | succ a => simp [concat_eq hu]

theorem raise_apply (p : Space K) (w : List ℕ) :
    ASEP.raise p (w.map Nat.succ) = p w := by
  apply on_support p ((Finsupp.lapply (w.map Nat.succ)).comp ASEP.raise)
    (Finsupp.lapply w)
  intro v _
  rw [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lapply_apply, raise_Z]
  simp only [Z_apply, (List.map_injective_iff.mpr Nat.succ_injective).eq_iff]

theorem succ_pred_word {w : List ℕ} (hw : 0 ∉ w) :
    (w.map Nat.pred).map Nat.succ = w := by
  rw [List.map_map]
  calc
    _ = w.map id := List.map_congr_left fun x hx =>
      Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero fun h => hw (h ▸ hx))
    _ = w := List.map_id w

theorem sum_succ_word (w : List ℕ) : (w.map Nat.succ).sum = w.sum + w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons]
    omega

theorem Laws.orbit_leading (ha : Laws q t A) {u v : List ℕ} (hp : u.Perm v) :
    A u v = if u = v then 1 else 0 := by
  by_cases hn : v = []
  · subst v
    have hu := hp.length_eq
    rw [List.length_nil] at hu
    rw [List.length_eq_zero_iff.mp hu, ha.empty, Z_apply]
  by_cases hv : 0 ∈ v
  · obtain ⟨L,R,rfl⟩ := List.append_of_mem hv
    have hs : L.length < u.length := by rw [hp.length_eq]; simp
    obtain ⟨U,b,V,hl,rfl⟩ := split_word hs
    rw [← delete_apply, ← hl, ha.delete U V b]
    cases b with
    | succ b => simp [concat_eq hl]
    | zero =>
      have he : (U ++ V).Perm (L ++ R) :=
        List.Perm.cons_inv ((List.perm_middle (a := 0) (l₁ := U) (l₂ := V)).symm.trans
          (hp.trans List.perm_middle))
      simp only [ite_true, ha.orbit_leading he, concat_eq hl, List.cons.injEq, true_and]
  · have hu := succ_pred_word (fun h => hv (hp.mem_iff.mp h))
    have hs := succ_pred_word hv
    have hi := ha.orbit_leading (hp.map Nat.pred)
    have he : (u.map Nat.pred = v.map Nat.pred) ↔ u = v :=
      ⟨fun h => hu.symm.trans ((congrArg (List.map Nat.succ) h).trans hs), fun h => h ▸ rfl⟩
    rw [← raise_apply, ha.raise, hu, hs] at hi
    simpa only [he] using hi
termination_by v.sum + v.length
decreasing_by
  · subst_vars
    simp
  · have h := sum_succ_word (v.map Nat.pred)
    rw [hs, List.length_map] at h
    rw [List.length_map]
    have hz := List.length_pos_iff.mpr hn
    omega

/-- The vectors for each orbit are monic after summing, without
any extra normalization hypothesis on the basis. -/
theorem Laws.orbit_sum_leading (ha : Laws q t A) {n s : ℕ} {μ : Nat.Partition n}
    {v : List ℕ} (hv : v ∈ orbitWords s μ) :
    (∑ u ∈ (orbitWords s μ).toFinset, A u) v = 1 := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem v (List.mem_toFinset.mpr hv)]
  · rw [ha.orbit_leading (List.Perm.refl v), ite_eq_left rfl]
  · intro u hu hne
    have hp := (mem_orbitWords_perm.mp (List.mem_toFinset.mp hu)).2.trans
      (mem_orbitWords_perm.mp hv).2.symm
    rw [ha.orbit_leading hp, ite_eq_right hne]


end LeanSF.HKOYEPositivity.ASEP
