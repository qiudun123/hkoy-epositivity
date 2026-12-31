module

public import Papers.HKOYEPositivity.QueueConservation

/-! # Empty columns, forced vertical matches and specialization at q=1 -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

variable {K : Type*} [Field K] {q t : K} {m r b u : ℕ}

theorem vertical_letter (hm : r ≤ m) (hr : 0 < r) :
    code r (lower m b) b.pred ≠ 1 ∧ code r (lower m b) b.pred ≠ 2 := by
  have he : lower m b = r+1 ↔ b.pred = r := by
    rw [Nat.pred_eq_sub_one]
    unfold lower
    split <;> omega
  unfold code
  simp only [Nat.pred_eq_sub_one] at he ⊢
  by_cases h : b-1 = r <;> by_cases hl : lower m b ≤ r <;> norm_num [hl, he, h]

theorem transfer_vertical (h : Admissible q t) (m : ℕ) (l : List ℕ) :
    transfer q t m (l.zip (l.map Nat.pred)) = 1 := by
  classical
  have hw : Allowed m (l.zip (l.map Nat.pred)) := by
    induction l with
    | nil => simp [Allowed]
    | cons a l ih =>
      rw [List.map_cons, List.zip_cons_cons, Allowed, List.forall_mem_cons]
      refine ⟨?_,ih⟩
      change a.pred < lower m a
      rw [Nat.pred_eq_sub_one]
      unfold lower
      split <;> omega
  rw [transfer, ite_eq_left hw]
  apply Finset.prod_eq_one
  intro r hr
  obtain ⟨hr, hm⟩ := Finset.mem_Icc.mp hr
  have hh : 1 ∉ strip m r (l.zip (l.map Nat.pred)) ∧
      2 ∉ strip m r (l.zip (l.map Nat.pred)) := by
    clear hw
    induction l with
    | nil => simp [strip]
    | cons a l ih =>
      have ha := vertical_letter (b := a) hm hr
      simp only [List.map_cons, List.zip_cons_cons, strip_cons, List.mem_cons, not_or]
      exact ⟨⟨Ne.symm ha.1,ih.1⟩,Ne.symm ha.2,ih.2⟩
  rw [trace_free (h.2 r hr) _ hh.1, ite_eq_right hh.2]

theorem pair_at_one (h : Admissible 1 t) {w : Layer} (hw : transfer 1 t m w ≠ 0)
    (hp : (b,u) ∈ w) (hb : b ≤ m+1) (hu : u ≤ m) : u = b.pred := by
  have he : u < lower m b := allowed_of_transfer hw _ hp
  have hf : ∀ r : ℕ, 0 < r → r ≤ m →
      code r (lower m b) u ≠ 1 ∧ code r (lower m b) u ≠ 2 := by
    intro r hr hm
    have hn := strip_ne_zero hw hr hm
    rw [trace_at_one (h.2 r hr)] at hn
    have hm' : code r (lower m b) u ∈ strip m r w :=
      List.mem_map.mpr ⟨(b,u),hp,rfl⟩
    constructor
    · intro heq
      rw [heq] at hm'
      exact hn (ite_eq_left (Or.inl hm'))
    · intro heq
      rw [heq] at hm'
      exact hn (ite_eq_left (Or.inr hm'))
  rw [Nat.pred_eq_sub_one]
  by_contra hn
  by_cases hx : u = 0
  · have ha := (hf (b-1) (by omega) (by omega)).2
    rw [lower, ite_eq_right (by omega : b ≠ 0)] at ha
    exact ha (by simp [code, show ¬ b ≤ b-1 by omega, show b-1+1 = b by omega, hn])
  · have ha := (hf u (by omega) hu).1
    have hy : lower m b ≠ u+1 := by unfold lower; split <;> omega
    exact ha (by simp [code, not_le.mpr he, hy])

theorem transfer_at_one (h : Admissible 1 t) {l v : List ℕ} (hl : ∀ a ∈ l, a ≤ m+1)
    (hv : ∀ a ∈ v, a ≤ m) (hlen : l.length = v.length) :
    transfer 1 t m (l.zip v) = if v = l.map Nat.pred then 1 else 0 := by
  split
  · rename_i he
    rw [he, transfer_vertical h]
  · rename_i he
    by_contra hn
    apply he
    apply List.ext_getElem
    · simp [hlen]
    intro i hi hi'
    rw [List.getElem_map]
    apply pair_at_one h hn _ (hl _ (List.getElem_mem _)) (hv _ (List.getElem_mem _))
    rw [← List.getElem_zip (h := by simp [hlen,hi])]
    exact List.getElem_mem _

theorem transfer_blank (q t : K) (m : ℕ) (L R : Layer) :
    transfer q t m (L ++ (0,0) :: R) = transfer q t m (L ++ R) := by
  classical
  have he : Allowed m (L ++ (0,0) :: R) ↔ Allowed m (L ++ R) := by
    simp only [Allowed, List.forall_mem_append, List.forall_mem_cons]
    simp [lower]
  simp only [transfer, he]
  split
  · apply Finset.prod_congr rfl
    intro r hr
    obtain ⟨hr,hm⟩ := Finset.mem_Icc.mp hr
    have hh : code r (lower m 0) 0 = 0 := by
      simp [code, lower, show ¬ m+2 ≤ r by omega, show m+2 ≠ r+1 by omega,
        show 0 ≠ r by omega]
    rw [strip_append, strip_cons, hh, trace_blank, strip_append]
  · rfl

theorem forced_row {l v : List ℕ} (hl : ∀ a ∈ l, 0 < a) (hlen : l.length = v.length)
    (hw : Allowed m (l.zip v)) :
    v.sum ≤ (l.map Nat.pred).sum ∧
      (v.sum = (l.map Nat.pred).sum → v = l.map Nat.pred) := by
  induction l generalizing v with
  | nil => simp [List.eq_nil_of_length_eq_zero hlen.symm]
  | cons b l ih =>
    cases v with
    | nil => simp at hlen
    | cons a v =>
      rw [List.forall_mem_cons] at hl
      rw [List.zip_cons_cons, Allowed, List.forall_mem_cons] at hw
      have he : a < lower m b := hw.1
      rw [lower, ite_eq_right hl.1.ne'] at he
      have hi := ih hl.2 (by simpa using hlen) hw.2
      rw [List.sum_cons, List.map_cons, List.sum_cons, Nat.pred_eq_sub_one]
      constructor
      · omega
      intro h
      rw [hi.2 (by omega), show a = b-1 by omega]

theorem transfer_full (h : Admissible q t) {l v : List ℕ} (hp : ∀ a ∈ l, 0 < a)
    (hl : ∀ a ∈ l, a ≤ m+1) (hv : ∀ a ∈ v, a ≤ m) (hlen : l.length = v.length) :
    transfer q t m (l.zip v) = if v = l.map Nat.pred then 1 else 0 := by
  split
  · rename_i he
    rw [he, transfer_vertical h]
  · rename_i he
    by_contra hn
    exact he ((forced_row hp hlen (allowed_of_transfer hn)).2
      (transfer_perm hl hv hlen hn).sum_eq)

end LeanSF.HKOYEPositivity.MLQ
