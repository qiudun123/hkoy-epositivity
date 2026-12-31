module

public import Papers.HKOYEPositivity.WordLeading

/-! # Unit determinant from the row deletion and raising laws

Give each letter a place value in base B, where B is strictly larger
than the length of the words. A single zero then contributes more than
an entire positive word. Removing common zeros or subtracting one from
positive words proves a unit triangular support assertion, with no
coefficient specialization.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

/-- Smaller letters have larger place values. -/
def rowRank (B N : ℕ) (w : List ℕ) : ℕ := (w.map fun a => B^(N-a)).sum

theorem rowRank_zero (B N : ℕ) (L R : List ℕ) :
    rowRank B N (L ++ 0 :: R) = rowRank B N (L ++ R) + B^N := by
  simp [rowRank, add_comm, add_left_comm]

theorem rowRank_succ (B N : ℕ) (w : List ℕ) :
    rowRank B (N+1) (w.map Nat.succ) = rowRank B N w := by
  simp [rowRank, List.map_map, Function.comp_def]

theorem rowRank_pos_lt {B : ℕ} (N : ℕ) {v : List ℕ} (hB : v.length < B) (hv : 0 ∉ v) :
    rowRank B (N+1) v < B^(N+1) := by
  have hp : 0 < B := Nat.zero_lt_of_lt hB
  have h : rowRank B (N+1) v ≤ v.length * B^N := by
    have hs : ∀ x ∈ (v.map fun a => B^(N+1-a)), x ≤ B^N := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have ha' : a ≠ 0 := fun e => hv (e ▸ ha)
      exact Nat.pow_le_pow_right hp (by omega)
    simpa only [rowRank, List.length_map, smul_eq_mul] using List.sum_le_length_nsmul _ _ hs
  rw [pow_succ']
  exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right hB (pow_pos hp N))

theorem rowRank_notMem {B N : ℕ} {u v : List ℕ}
    (hB : v.length < B) (hv : 0 ∉ v) (hr : rowRank B (N+1) u ≤ rowRank B (N+1) v) :
    0 ∉ u := by
  intro hu
  obtain ⟨L,R,rfl⟩ := List.append_of_mem hu
  rw [rowRank_zero] at hr
  exact (not_le.mpr (rowRank_pos_lt N hB hv)) ((Nat.le_add_left _ _).trans hr)

variable {K : Type*} [Field K] {F : List ℕ → Space K}

/-- The empty row and the two elementary changes of the shape. -/
structure RowNormalization (F : List ℕ → Space K) : Prop where
  homogeneous : Homogeneous F
  empty : F [] = Z []
  delete : ∀ (L R : List ℕ) (b : ℕ), ASEP.delete L.length (F (L ++ b :: R)) =
    if b = 0 then F (L ++ R) else 0
  raise : ∀ w, ASEP.raise (F w) = F (w.map Nat.succ)

theorem RowNormalization.unitriangular (h : RowNormalization F) {B N : ℕ} {u v : List ℕ}
    (hl : u.length = v.length) (hB : v.length < B) (hN : v.sum ≤ N)
    (hr : rowRank B N u ≤ rowRank B N v) :
    F u v = if u = v then 1 else 0 := by
  by_cases hn : v = []
  · subst v
    rw [List.length_nil] at hl
    rw [List.length_eq_zero_iff.mp hl, h.empty, Z_apply]
  by_cases hv : 0 ∈ v
  · obtain ⟨L,R,rfl⟩ := List.append_of_mem hv
    obtain ⟨U,b,V,hU,rfl⟩ := split_word (show L.length < u.length by rw [hl]; simp)
    rw [← delete_apply, ← hU, h.delete U V b]
    cases b with
    | succ b => simp [concat_eq hU]
    | zero =>
      rw [rowRank_zero, rowRank_zero, Nat.add_le_add_iff_right] at hr
      have hl' : (U ++ V).length = (L ++ R).length := by simpa [← add_assoc] using hl
      have hB' : (L ++ R).length < B := by simp only [List.length_append, List.length_cons] at *; omega
      have hN' : (L ++ R).sum ≤ N := by simpa using hN
      simp only [ite_true, h.unitriangular hl' hB' hN' hr, concat_eq hU, List.cons.injEq, true_and]
  · have hv' := succ_pred_word hv
    have hlv := List.length_pos_iff.mpr hn
    have hsv := sum_succ_word (v.map Nat.pred)
    rw [hv', List.length_map] at hsv
    cases N with
    | zero => omega
    | succ N =>
      have hu' := succ_pred_word (rowRank_notMem hB hv hr)
      have hN' : (v.map Nat.pred).sum ≤ N := by omega
      have hr' : rowRank B N (u.map Nat.pred) ≤ rowRank B N (v.map Nat.pred) := by
        rw [← rowRank_succ, ← rowRank_succ B N (v.map Nat.pred), hu', hv']
        exact hr
      have hl' : (u.map Nat.pred).length = (v.map Nat.pred).length := by simpa
      have hB' : (v.map Nat.pred).length < B := by simpa
      have hi := h.unitriangular hl' hB' hN' hr'
      have he : u.map Nat.pred = v.map Nat.pred ↔ u = v :=
        ⟨fun h' => hu'.symm.trans ((congrArg (List.map Nat.succ) h').trans hv'), fun e => e ▸ rfl⟩
      rw [← raise_apply, h.raise, hu', hv'] at hi
      simpa only [he] using hi
termination_by v.sum + v.length
decreasing_by
  · subst_vars
    simp
  · rw [hv', List.length_map] at hsv
    rw [List.length_map]
    omega

theorem RowNormalization.diagonal (h : RowNormalization F) (w : List ℕ) :
    F w w = 1 := by
  rw [h.unitriangular rfl (Nat.lt_succ_self w.length) (le_refl w.sum) le_rfl, ite_eq_left rfl]

theorem RowNormalization.rank_lt (h : RowNormalization F) {n s : ℕ} (i j : Index n s)
    (he : blockMatrix F n s j i ≠ 0) (hne : j ≠ i) :
    rowRank (s+1) n j.val < rowRank (s+1) n i.val := by
  by_contra! hr
  obtain ⟨hl,hs⟩ := mem_block.mp j.property
  have hi := (mem_block.mp i.property).1
  apply he
  change F i.val j.val = 0
  exact (h.unitriangular (hi.trans hl.symm) (show j.val.length < s+1 by omega) hs.le hr).trans
    (ite_eq_right (fun e => hne (Subtype.ext e.symm)))

/-- Every homogeneous transition matrix has determinant exactly one,
also for the empty alphabet or an empty block. -/
theorem RowNormalization.det (h : RowNormalization F) (n s : ℕ) :
    (blockMatrix F n s).det = 1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · have hd (i : Index n s) : blockMatrix F n s i i = 1 := h.diagonal i.val
    simp [hd]
  · intro σ _ hσ
    suffices hz : ∏ i, blockMatrix F n s (σ i) i = 0 by rw [hz, smul_zero]
    by_contra hn
    let f := fun i : Index n s => rowRank (s+1) n i.val
    have hm (i : Index n s) (hi : i ∈ Finset.univ) : f (σ i) ≤ f i := by
      by_cases hfix : σ i = i
      · rw [hfix]
      exact (h.rank_lt i (σ i) ((Finset.prod_ne_zero_iff.mp hn) i hi) hfix).le
    have hf := (Finset.sum_eq_sum_iff_of_le hm).mp (Equiv.sum_comp σ f)
    apply hσ
    apply Equiv.ext
    intro i
    change σ i = i
    by_contra hne
    exact (h.rank_lt i (σ i) ((Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ _)) hne).ne
      (hf i (Finset.mem_univ _))

noncomputable def RowNormalization.basis (h : RowNormalization F) : WordBasis K :=
  wordBasis F h.homogeneous (fun n s => by rw [h.det]; exact one_ne_zero)

theorem RowNormalization.basis_apply (h : RowNormalization F) (w : List ℕ) :
    h.basis w = F w := wordBasis_apply _ _ _ _

/-- Construct the polynomial basis from the actual row equations alone. -/
theorem RowNormalization.laws (h : RowNormalization F) {q t : K}
    (hc : ∀ (a : ℕ) (L : List ℕ), ASEP.cycle t (F (a :: L)) = t ^ a • F (L ++ [a]))
    (hd : ∀ (L R : List ℕ) (a b : ℕ), b < a →
      T q L.length (realize (F (L ++ a :: b :: R))) = realize (F (L ++ b :: a :: R)))
    (he : ∀ (L R : List ℕ) (a : ℕ),
      T q L.length (realize (F (L ++ a :: a :: R))) = q • realize (F (L ++ a :: a :: R))) :
    Laws q t h.basis where
  homogeneous := by simp only [h.basis_apply]; exact h.homogeneous
  empty := by rw [h.basis_apply, h.empty]
  delete := by simp only [h.basis_apply, h.delete, implies_true]
  raise := by simp only [h.basis_apply, h.raise, implies_true]
  cycle := by simp only [h.basis_apply]; exact hc
  descending := by simp only [h.basis_apply]; exact hd
  equal := by simp only [h.basis_apply]; exact he


end LeanSF.HKOYEPositivity.ASEP
