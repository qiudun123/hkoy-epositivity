module

public import Papers.HKOYEPositivity.QueueDisplays
public import Papers.HKOYEPositivity.QueueHomogeneous

/-! # Forced stages in complete queue records

The vertical record has no free matches. It is the only stage of
a full row, and the only one of nonzero weight at q = 1 for any row.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

variable {K : Type*} [Field K]

theorem matchList_allowed {m : ℕ} {w : Layer} {H : Matches} (h : H ∈ matchList m w) :
    Allowed m w := by
  rw [matchList] at h
  split at h
  · rename_i hw
    simpa [Allowed] using hw
  · exact (List.not_mem_nil h).elim

theorem histories_vertical {n : ℕ} {w : Strip} (hl : w.length ≤ n)
    (h₁ : 1 ∉ w) (h₂ : 2 ∉ w) : histories n w = [[]] := by
  cases n with
  | zero =>
    rw [histories, ite_eq_left (List.eq_nil_of_length_eq_zero (by omega))]
  | succ n => rw [histories, rightSource_none.mpr h₁]; exact ite_eq_right h₂

theorem rowHistories_vertical (b : List ℕ) (m : ℕ) {r : ℕ} (hr : r ≤ m) :
    rowHistories m (b.zip (b.map Nat.pred)) r = [List.replicate r []] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hh : 1 ∉ strip m (r+1) (b.zip (b.map Nat.pred)) ∧
        2 ∉ strip m (r+1) (b.zip (b.map Nat.pred)) := by
      clear ih
      induction b with
      | nil => simp [strip]
      | cons a b ih =>
        have ha := vertical_letter (b := a) hr (Nat.succ_pos _)
        simp only [List.map_cons, List.zip_cons_cons, strip_cons, List.mem_cons, not_or]
        exact ⟨⟨Ne.symm ha.1,ih.1⟩,Ne.symm ha.2,ih.2⟩
    rw [rowHistories, histories_vertical (by simp [strip]) hh.1 hh.2, ih (by omega),
      List.replicate_succ]
    rfl

theorem matchList_vertical (b : List ℕ) (m : ℕ) :
    matchList m (b.zip (b.map Nat.pred)) = [List.replicate m []] := by
  have hw : (b.zip (b.map Nat.pred)).all (fun p => p.2 < lower m p.1) = true := by
    induction b with
    | nil => rfl
    | cons a b ih =>
      have h : a.pred < lower m a := by
        rw [Nat.pred_eq_sub_one]
        unfold lower
        split <;> omega
      simp [ih]
      exact h
  rw [matchList, ite_eq_left hw, rowHistories_vertical b m le_rfl]

/-- The only candidate stage with all matches vertical. -/
def verticalStage (b : List ℕ) : Stage := (b.map Nat.pred, List.replicate (b.sum-1) [])

theorem verticalStage_mem (b : List ℕ) : verticalStage b ∈ stages b := by
  apply mem_stages.mpr
  simp [verticalStage, matchList_vertical]

theorem vertical_of_pred {b : List ℕ} {p : Stage} (hp : p ∈ stages b)
    (he : p.1 = b.map Nat.pred) : p = verticalStage b := by
  obtain ⟨v,H⟩ := p
  have hh := (mem_stages.mp hp).2
  change v = _ at he
  subst v
  change H ∈ matchList _ (b.zip (b.map Nat.pred)) at hh
  rw [matchList_vertical, List.mem_singleton] at hh
  subst H
  rfl

theorem vertical_of_full {b : List ℕ} {p : Stage} (hp : p ∈ stages b)
    (hb : ∀ a ∈ b, 0 < a) : p = verticalStage b := by
  obtain ⟨hv,hh⟩ := mem_stages.mp hp
  exact vertical_of_pred hp
    ((forced_row hb (hv.length_eq.trans (List.length_map ..)).symm (matchList_allowed hh)).2
      hv.sum_eq)

theorem rowProduct_nil (q t : K) (m : ℕ) :
    rowProduct q t m (List.replicate m []) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, rowProduct, weight, ih]

theorem weight_at_one {z : K} {h : History} (hn : weight 1 z h ≠ 0) : h = [] := by
  cases h with
  | nil => rfl
  | cons e h => simp [weight, wt] at hn

theorem empty_in_histories {w : Strip} {n : ℕ} (he : [] ∈ histories n w) :
    1 ∉ w ∧ 2 ∉ w := by
  cases n with
  | zero =>
    rw [histories] at he
    split at he
    · rename_i h
      simp [h]
    · simp at he
  | succ n =>
    rw [histories] at he
    cases hw : rightSource w with
    | none =>
      refine ⟨rightSource_none.mp hw, ?_⟩
      intro hh
      simp [hw, hh] at he
    | some p => simp [hw] at he

theorem rowProduct_free {m r j : ℕ} {w : Layer} {H : Matches} {t : K}
    (hh : H ∈ rowHistories m w r) (hn : rowProduct 1 t r H ≠ 0) (hj : 0 < j) (hj' : j ≤ r) :
    1 ∉ strip m j w ∧ 2 ∉ strip m j w := by
  induction r generalizing H with
  | zero => omega
  | succ r ih =>
    rw [rowHistories] at hh
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hh
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
    rw [rowProduct] at hn
    obtain ⟨ha',hB'⟩ := mul_ne_zero_iff.mp hn
    by_cases he : j = r+1
    · subst j
      rw [weight_at_one ha'] at ha
      exact empty_in_histories ha
    · exact ih hB hB' (by omega)

theorem vertical_of_one {b : List ℕ} {p : Stage} {t : K} (hb : 0 < b.sum)
    (hp : p ∈ stages b) (hn : rowProduct 1 t (b.sum-1) p.2 ≠ 0) : p = verticalStage b := by
  obtain ⟨hv,hh⟩ := mem_stages.mp hp
  have hw := matchList_allowed hh
  have hv' := hv.sum_eq.trans_le (pred_sum_le b hb)
  rw [matchList] at hh
  split at hh
  case isFalse => simp at hh
  apply vertical_of_pred hp
  apply List.ext_getElem hv.length_eq
  intro i hi hi'
  have hi'' : i < b.length := by simpa using hi'
  rw [List.getElem_map]
  have hp' : (b[i],p.1[i]) ∈ b.zip p.1 := by
    rw [← List.getElem_zip (h := by simp [hi,hi''])]
    exact List.getElem_mem _
  have hu : p.1[i] < lower (b.sum-1) b[i] := hw _ hp'
  have hf (j : ℕ) (hj : 0 < j) (hm : j ≤ b.sum-1) :
      code j (lower (b.sum-1) b[i]) p.1[i] ≠ 1 ∧
        code j (lower (b.sum-1) b[i]) p.1[i] ≠ 2 := by
    have he := rowProduct_free hh hn hj hm
    have hx : code j (lower (b.sum-1) b[i]) p.1[i] ∈ strip (b.sum-1) j (b.zip p.1) :=
      List.mem_map.mpr ⟨_,hp',rfl⟩
    exact ⟨fun e => he.1 (e ▸ hx), fun e => he.2 (e ▸ hx)⟩
  have h₁ := letter_le (le_refl b.sum) _ (List.getElem_mem hi'')
  have h₂ := letter_le hv' _ (List.getElem_mem hi)
  rw [Nat.pred_eq_sub_one]
  by_contra he
  by_cases hx : p.1[i] = 0
  · have ha := (hf (b[i]-1) (by omega) (by omega)).2
    rw [lower, ite_eq_right (by omega : b[i] ≠ 0)] at ha
    exact ha (by simp [code, show ¬ b[i] ≤ b[i]-1 by omega, show b[i]-1+1 = b[i] by omega, he])
  · have ha := (hf p.1[i] (by omega) h₂).1
    have hy : lower (b.sum-1) b[i] ≠ p.1[i]+1 := by unfold lower; split <;> omega
    exact ha (by simp [code, not_le.mpr hu, hy])


end LeanSF.HKOYEPositivity.MLQ
