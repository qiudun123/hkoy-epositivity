module

public import Papers.HKOYEPositivity.QueueBoundary
public import Papers.HKOYEPositivity.WordRowFactor
public import Papers.HKOYEPositivity.WordBlocks

/-! # Building the queue polynomial one row at a time

The word of column counts is kept in the ordinary monomial basis.
A row with positive total consumes at least one ball.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

variable {K : Type*} [Field K] {q t : K} {m : ℕ}

/-- Count the balls in the new bottom row in addition to all previous balls. -/
def stack (b w : List ℕ) : List ℕ :=
  List.zipWith (fun x y => occupied x + y) b w

theorem stack_length {b w : List ℕ} (he : w.length = b.length) :
    (stack b w).length = b.length := by simp [stack,he]

theorem stack_sum {b w : List ℕ} (he : w.length = b.length) :
    (stack b w).sum = (b.map occupied).sum + w.sum := by
  induction b generalizing w with
  | nil => simp at he; simp [stack,he]
  | cons a b ih =>
    cases w with
    | nil => simp at he
    | cons x w =>
      change (occupied a + x) + (stack b w).sum = _
      rw [ih (by simpa using he), List.map_cons, List.sum_cons, List.sum_cons]
      omega

theorem stack_pred (b : List ℕ) : stack b (b.map Nat.pred) = b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    change (occupied a + a.pred) :: stack b (b.map Nat.pred) = _
    rw [ih]
    cases a <;> simp [occupied,add_comm]

theorem pred_sum (b : List ℕ) : (b.map occupied).sum + (b.map Nat.pred).sum = b.sum :=
  (stack_sum (b := b) (w := b.map Nat.pred) (List.length_map ..)).symm.trans
    (congrArg List.sum (stack_pred _))

theorem pred_sum_le (b : List ℕ) (hb : 0 < b.sum) : (b.map Nat.pred).sum ≤ b.sum - 1 := by
  have h : 0 < (b.map occupied).sum := by
    induction b with
    | nil => simp at hb
    | cons a b ih =>
      cases a with
      | zero => simpa [occupied] using ih (by simpa using hb)
      | succ a => simp [occupied]
  have := pred_sum b
  omega

/-- Multiplication by the new row monomial, preserving the word length. -/
noncomputable def installRow (b : List ℕ) : Space K →ₗ[K] Space K :=
  Finsupp.linearCombination K fun w => Z (stack b w)

theorem installRow_Z (b w : List ℕ) : installRow b (Z w : Space K) = Z (stack b w) :=
  linear_Z _ _

theorem mon_stack {b w : List ℕ} (hw : w.length = b.length) :
    (mon (stack b w) : MvPolynomial ℕ K) = rowFactor b * mon w := by
  have he : (stack b w).toFinsupp = (b.map occupied).toFinsupp + w.toFinsupp := by
    ext i
    rw [Finsupp.add_apply]
    by_cases h : i < b.length
    · rw [List.toFinsupp_apply_lt _ _ (by rwa [stack_length hw]),
        List.toFinsupp_apply_lt _ _ (by rwa [List.length_map]),
        List.toFinsupp_apply_lt _ _ (by omega), List.getElem_map]
      unfold stack
      rw [List.getElem_zipWith]
    · rw [List.toFinsupp_apply_le _ _ (by rw [stack_length hw]; omega),
        List.toFinsupp_apply_le _ _ (by rw [List.length_map]; omega),
        List.toFinsupp_apply_le _ _ (by omega), zero_add]
  rw [rowFactor, mon, mon, mon, MvPolynomial.monomial_mul_monomial, he, one_mul]

theorem realize_installRow {b : List ℕ} {f : Space K}
    (hf : ∀ w ∈ f.support, w.length = b.length) :
    realize (installRow b f) = rowFactor b * realize f := by
  apply on_support f (realize.comp (installRow b))
    ((LinearMap.mulLeft K (rowFactor b)).comp realize)
  intro w hw
  simp only [LinearMap.comp_apply, installRow_Z, realize_Z, LinearMap.mulLeft_apply,
    mon_stack (hf w hw)]

/-- The step for a nonempty set of balls in the bottom row. -/
noncomputable def step (q t : K) (b : List ℕ) (F : List ℕ → Space K) : Space K :=
  ∑ v ∈ (wordBox (b.sum-1) b.length).toFinset,
    transfer q t (b.sum-1) (b.zip v) • installRow b (F v)

/-- Auxiliary recursion bounded by the total number of balls. -/
noncomputable def build (q t : K) : ℕ → List ℕ → Space K
  | 0, b => Z b
  | n+1, b => if b.sum = 0 then Z b else step q t b (build q t n)

/-- Multiline queue polynomial in monomial coordinates. -/
noncomputable def queues (q t : K) (b : List ℕ) : Space K := build q t b.sum b

theorem build_stable (q t : K) {n k : ℕ} {b : List ℕ} (hn : b.sum ≤ n) (hk : b.sum ≤ k) :
    build q t n b = build q t k b := by
  induction n generalizing k b with
  | zero =>
    cases k <;> simp [build, show b.sum = 0 by omega]
  | succ n ih =>
    cases k with
    | zero => simp [build, show b.sum = 0 by omega]
    | succ k =>
      rw [build, build]
      split
      · rfl
      unfold step
      apply Finset.sum_congr rfl
      intro v hv
      have hv' := (mem_wordBox.mp (List.mem_toFinset.mp hv)).2
      rw [ih (b := v) (k := k) (by omega) (by omega)]

theorem queues_zero (q t : K) {b : List ℕ} (hb : b.sum = 0) : queues q t b = Z b := by
  rw [queues, hb, build]

theorem queues_step (q t : K) {b : List ℕ} (hb : 0 < b.sum) :
    queues q t b = step q t b (queues q t) := by
  rw [queues, ← build_stable (n := b.sum+1) q t (Nat.le_succ _) le_rfl, build,
    ite_eq_right hb.ne']
  unfold step
  apply Finset.sum_congr rfl
  intro v hv
  have hv' := (mem_wordBox.mp (List.mem_toFinset.mp hv)).2
  rw [queues, build_stable q t (b := v) (n := b.sum) (k := v.sum) (by omega) le_rfl]

theorem queues_forced (q t : K) {b : List ℕ} (hb : 0 < b.sum)
    (h : ∀ v : List ℕ, v.length = b.length → v.sum ≤ b.sum-1 →
      transfer q t (b.sum-1) (b.zip v) = if v = b.map Nat.pred then 1 else 0) :
    queues q t b = installRow b (queues q t (b.map Nat.pred)) := by
  rw [queues_step q t hb, step, Finset.sum_eq_single_of_mem (b.map Nat.pred)
    (List.mem_toFinset.mpr (mem_wordBox.mpr ⟨List.length_map .., pred_sum_le b hb⟩))]
  · rw [h _ (List.length_map ..) (pred_sum_le b hb), ite_eq_left rfl, one_smul]
  · intro v hv hne
    obtain ⟨hl,hs⟩ := mem_wordBox.mp (List.mem_toFinset.mp hv)
    rw [h _ hl hs, ite_eq_right hne, zero_smul]

theorem letter_le {b : List ℕ} {n : ℕ} (h : b.sum ≤ n) : ∀ x ∈ b, x ≤ n := by
  intro x hx
  exact (List.single_le_sum (fun a _ => Nat.zero_le a) x hx).trans h

theorem queues_one (h : Admissible 1 t) (b : List ℕ) : queues 1 t b = Z b := by
  by_cases hb : b.sum = 0
  · exact queues_zero _ _ hb
  have he := Nat.pos_of_ne_zero hb
  rw [queues_forced 1 t he, queues_one h (b.map Nat.pred), installRow_Z, stack_pred]
  intro v hl hs
  exact transfer_at_one h (letter_le (by omega)) (letter_le hs) hl.symm
termination_by b.sum
decreasing_by have := pred_sum_le b he; omega

end LeanSF.HKOYEPositivity.MLQ
