module

public import Papers.HKOYEPositivity.QueueRow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Conservation and rotation in a queue row -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

variable {K : Type*} [Field K] {q t : K} {m r b u : ℕ}

/-- All denominators in the matching formula, including q=1. -/
def Admissible (q t : K) : Prop := q ≠ 0 ∧ ∀ r : ℕ, 0 < r → Regular q (t^r)

theorem code_flux (hr : 0 < r) (hm : r ≤ m) (hu : u < lower m b) :
    changeAt (code r (lower m b) u) =
      (if u = r then 1 else 0) - (if b-1 = r then 1 else 0) := by
  have he : lower m b = r+1 ↔ b-1 = r := by unfold lower; split <;> omega
  by_cases hx : u = r
  · have ha : ¬ lower m b ≤ r := by omega
    by_cases hy : b-1 = r <;> norm_num [code, ha, he, hx, hy, changeAt]
  by_cases hy : b-1 = r
  · have ha : ¬ lower m b ≤ r := by omega
    norm_num [code, ha, he, hx, hy, changeAt]
  by_cases ha : lower m b ≤ r <;> norm_num [code, ha, he, hx, hy, changeAt]

/-- Conservation at a label records the multiplicities of the two adjacent rows. -/
theorem strip_flux {w : Layer} (hw : Allowed m w) (hr : 0 < r) (hm : r ≤ m) :
    flux (strip m r w) =
      ((w.map Prod.snd).count r : ℤ) - (w.map fun p => p.1 - 1).count r := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨b,u⟩ := p
    rw [Allowed, List.forall_mem_cons] at hw
    rw [strip_cons, flux_cons, code_flux hr hm hw.1, ih hw.2, List.map_cons,
      List.map_cons, List.count_cons, List.count_cons]
    by_cases hu : u = r <;> by_cases hb : b-1 = r <;> simp [hu, hb] <;> omega

theorem allowed_of_transfer {w : Layer} (h : transfer q t m w ≠ 0) : Allowed m w := by
  classical
  by_contra hn
  exact h (by rw [transfer, ite_eq_right hn])

theorem strip_ne_zero {w : Layer} (h : transfer q t m w ≠ 0)
    (hr : 0 < r) (hm : r ≤ m) : trace q (t^r) (strip m r w) ≠ 0 := by
  classical
  have hw := allowed_of_transfer h
  rw [transfer, ite_eq_left hw] at h
  exact (Finset.prod_ne_zero_iff.mp h) r (Finset.mem_Icc.mpr ⟨hr,hm⟩)

theorem strip_balanced {w : Layer} (h : transfer q t m w ≠ 0)
    (hr : 0 < r) (hm : r ≤ m) :
    (w.map Prod.snd).count r = (w.map fun p => p.1 - 1).count r := by
  have he := strip_ne_zero h hr hm
  have hc : flux (strip m r w) = 0 := by
    by_contra hn
    exact he (by rw [trace, ite_eq_right hn])
  rw [strip_flux (allowed_of_transfer h) hr hm] at hc
  omega

theorem by_counts (l : List ℕ) (hl : ∀ a ∈ l, a ≤ m) (f : ℕ → ℕ) :
    ∑ r ∈ Finset.range (m+1), l.count r * f r = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at hl
    simp only [List.count_cons, beq_iff_eq, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_of_le hl.1,
      ↓reduceIte, ih hl.2, List.map_cons, List.sum_cons, add_comm]

theorem perm_of_balanced {l v : List ℕ} (hl : ∀ a ∈ l, a ≤ m)
    (hv : ∀ a ∈ v, a ≤ m) (hlen : l.length = v.length)
    (he : ∀ a : ℕ, 0 < a → a ≤ m → l.count a = v.count a) : l.Perm v := by
  have hx : ∀ a : ℕ, 0 < a → l.count a = v.count a := by
    intro a ha
    by_cases h : a ≤ m
    · exact he a ha h
    · exact (List.count_eq_zero_of_not_mem (fun h' => h (hl _ h'))).trans
        (List.count_eq_zero_of_not_mem (fun h' => h (hv _ h'))).symm
  rw [List.perm_iff_count]
  intro a
  cases a with
  | succ a => exact hx _ (Nat.succ_pos _)
  | zero =>
    have sumCount := fun (w : List ℕ) (hw : ∀ a ∈ w, a ≤ m) =>
      by_counts w hw (fun _ => 1)
    have h1 := sumCount l hl
    have h2 := sumCount v hv
    simp only [mul_one, Finset.sum_range_succ', List.map_const', List.sum_replicate,
      smul_eq_mul] at h1 h2
    have h3 : ∑ i ∈ Finset.range m, l.count (i+1) = ∑ i ∈ Finset.range m, v.count (i+1) :=
      Finset.sum_congr rfl fun _ _ => hx _ (Nat.succ_pos _)
    omega

theorem transfer_perm {l v : List ℕ} (hl : ∀ a ∈ l, a ≤ m+1) (hv : ∀ a ∈ v, a ≤ m)
    (hlen : l.length = v.length) (h : transfer q t m (l.zip v) ≠ 0) :
    v.Perm (l.map Nat.pred) := by
  apply perm_of_balanced hv
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have := hl b hb
    change b - 1 ≤ m
    omega
  · simp [hlen]
  intro r hr hm
  have he := strip_balanced h hr hm
  have hd : (l.zip v).map (fun p => p.1 - 1) = l.map Nat.pred := by
    rw [show (fun p : ℕ × ℕ => p.1 - 1) = Nat.pred ∘ Prod.fst from rfl,
      ← List.map_map, List.map_fst_zip hlen.le]
  rw [List.map_snd_zip hlen.ge, hd] at he
  exact he

theorem rotate_level (h : Admissible q t) (w : Strip) (hr : 0 < r) (hm : r ≤ m)
    (hu : u < lower m b) :
    (if u = r then t^r else 1) * trace q (t^r) (code r (lower m b) u :: w) =
      (if b-1 = r then t^r else 1) * trace q (t^r) (w ++ [code r (lower m b) u]) := by
  have he : lower m b = r+1 ↔ b-1 = r := by unfold lower; split <;> omega
  have h0 : trace q (t^r) (0 :: w) = trace q (t^r) (w ++ [0]) :=
    (trace_blank q (t^r) [] w).trans (by simpa using (trace_blank q (t^r) w []).symm)
  by_cases ha : lower m b ≤ r
  · simp [code, ha, show u ≠ r by omega, show b-1 ≠ r by omega, trace_skip h.1]
  by_cases hy : b-1 = r
  · by_cases hx : u = r
    · simp [code, ha, he, hy, hx, h0]
    · simp [code, ha, he, hy, hx, trace_target h.1 (h.2 r hr)]
  by_cases hx : u = r
  · simp [code, ha, he, hy, hx, trace_source h.1 (h.2 r hr)]
  · simp [code, ha, he, hy, hx, h0]

theorem level_factor (t : K) (hu : u ≤ m) :
    ∏ r ∈ levels m, (if u = r then t^r else 1) = t^u := by
  rw [Finset.prod_ite_eq]
  by_cases h : u = 0
  · simp [levels, h]
  · rw [ite_eq_left (show u ∈ levels m from Finset.mem_Icc.mpr ⟨by omega, hu⟩)]

/-- The excess exponent at the cut is the label difference between the rows. -/
theorem transfer_rotate (h : Admissible q t) (w : Layer) (hb : b ≤ m+1) (hu : u ≤ m) :
    t^u * transfer q t m ((b,u) :: w) = t^(b-1) * transfer q t m (w ++ [(b,u)]) := by
  classical
  have he : Allowed m ((b,u) :: w) ↔ Allowed m (w ++ [(b,u)]) := by
    simp only [Allowed, List.forall_mem_cons, List.forall_mem_append, List.mem_singleton,
      forall_eq, and_comm]
  simp only [transfer, ← he]
  split
  · rename_i ha
    have hx := ha (b,u) (by simp)
    rw [← level_factor t hu, ← level_factor t (show b-1 ≤ m by omega),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    obtain ⟨hr,hm⟩ := Finset.mem_Icc.mp hr
    rw [strip_append]
    exact rotate_level h (strip m r w) hr hm hx
  · rw [mul_zero, mul_zero]

end LeanSF.HKOYEPositivity.MLQ
