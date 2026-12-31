module

public import Papers.HKOYEPositivity.QueueVector
public import Papers.HKOYEPositivity.WordRowTransfer

/-! # Homogeneity and exchange for the multiline queue polynomials -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

variable {K : Type*} [Field K] {q t : K}

theorem installRow_support {b w : List ℕ} {f : Space K}
    (hw : w ∈ (installRow b f).support) :
    ∃ v ∈ f.support, w = stack b v := by
  rw [Finsupp.mem_support_iff] at hw
  have he : installRow b f = ∑ v ∈ f.support, f v • Z (stack b v) := by
    conv => lhs; rw [← monomial_sum f]
    simp only [map_sum, map_smul, installRow_Z]
  rw [he, Finsupp.finsetSum_apply] at hw
  obtain ⟨v,hv,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  refine ⟨v,hv,?_⟩
  by_contra hn
  exact hx (by simp [Z,Ne.symm hn])

theorem queues_homogeneous (q t : K) : Homogeneous (queues q t) := by
  intro b
  induction b using WellFounded.induction (measure (fun w : List ℕ => w.sum)).wf with
  | h b ih =>
    intro w hw
    by_cases hb : b.sum = 0
    · rw [queues_zero _ _ hb, Finsupp.mem_support_iff] at hw
      by_cases h : b = w
      · simp [h]
      · exact (hw (by simp [Z,h])).elim
    rw [queues_step q t (Nat.pos_of_ne_zero hb), step, Finsupp.mem_support_iff,
      Finsupp.finsetSum_apply] at hw
    obtain ⟨v,hv,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    obtain ⟨hl,hs⟩ := mem_wordBox.mp (List.mem_toFinset.mp hv)
    rw [Finsupp.smul_apply, smul_eq_mul] at hn
    obtain ⟨htr,hm⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨a,ha,rfl⟩ := installRow_support (Finsupp.mem_support_iff.mpr hm)
    have ht := transfer_perm (letter_le (by omega)) (letter_le hs) hl.symm htr
    obtain ⟨he,he'⟩ := ih v (by change v.sum < b.sum; omega) a ha
    exact ⟨stack_length (he.trans hl), by rw [stack_sum (he.trans hl), he', ht.sum_eq, pred_sum]⟩

theorem layer_realize (q t : K) {b : List ℕ} (hb : 0 < b.sum) :
    realize (queues q t b) = layerPolynomial q t (b.sum-1) (queues q t) b := by
  rw [queues_step q t hb, step, map_sum, layerPolynomial, weightedRows, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hl := (mem_wordBox.mp (List.mem_toFinset.mp hv)).1
  rw [map_smul, realize_installRow (fun w hw => ((queues_homogeneous q t v w hw).1.trans hl)),
    mul_smul_comm]
  rfl

theorem queues_exchange (hq : q ≠ 0) (t : K) (n : ℕ) :
    RowExchange q n (queues q t) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · intro L R b c hn hc
      have hz : 0 < (L ++ b :: c :: R).sum := by
        simp only [List.sum_append,List.sum_cons]
        omega
      have he : (L ++ c :: b :: R).sum = (L ++ b :: c :: R).sum := by simp [add_left_comm c b]
      rw [layer_realize q t hz, layer_realize q t (he.symm ▸ hz), he]
      apply (ih _ (by omega)).layer_descending hq t L R hc
      simp only [List.sum_append,List.sum_cons]
      omega
    · intro L R b hn
      by_cases hz : (L ++ b :: b :: R).sum = 0
      · have he : b = 0 := by simp only [List.sum_append, List.sum_cons] at hz; omega
        subst b
        rw [queues_zero q t hz, realize_Z, T_symmetric _ _ _ (adjacent_invariant L R)]
      rw [layer_realize q t (Nat.pos_of_ne_zero hz)]
      exact (ih _ (by omega)).layer_equal hq t _ _ _

theorem stack_succ {b w : List ℕ} (h : w.length = b.length) :
    stack (b.map Nat.succ) w = w.map Nat.succ := by
  induction b generalizing w with
  | nil => simp at h; simp [h,stack]
  | cons a b ih =>
    cases w with
    | nil => simp at h
    | cons x w =>
      change (occupied (a+1) + x) :: stack (b.map Nat.succ) w = _
      rw [ih (by simpa using h)]
      simp [occupied,add_comm]

theorem queues_raise (h : Admissible q t) (b : List ℕ) :
    raise (queues q t b) = queues q t (b.map Nat.succ) := by
  by_cases hn : b = []
  · subst b
    rw [List.map_nil, queues_zero _ _ rfl, raise_Z, List.map_nil]
  have he : 0 < (b.map Nat.succ).sum := by
    cases b with
    | nil => contradiction
    | cons a b => simp
  have hx : ∀ v : List ℕ, v.length = (b.map Nat.succ).length →
      v.sum ≤ (b.map Nat.succ).sum-1 →
      transfer q t ((b.map Nat.succ).sum-1) ((b.map Nat.succ).zip v) =
        if v = (b.map Nat.succ).map Nat.pred then 1 else 0 := by
    intro v hl hs
    apply transfer_full h _ (letter_le (by omega)) (letter_le hs) hl.symm
    simp
  rw [queues_forced q t he hx, List.map_map, show Nat.pred ∘ Nat.succ = id from rfl, List.map_id]
  apply on_support
  intro w hw
  rw [raise_Z, installRow_Z, stack_succ (queues_homogeneous q t b w hw).1]

end LeanSF.HKOYEPositivity.MLQ
