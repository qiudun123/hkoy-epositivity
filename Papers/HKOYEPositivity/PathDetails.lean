module

public import Papers.HKOYEPositivity.Cyclic

/-! # Height blocks and adjacent steps in a common row

The column used by a step is in the interval of columns having exactly
the selected residual height. The formulas below give the two cases in
the common-row argument of Lemma 4.2, including all multiplicities.
Column numbers in the statements involving diagram lengths start at zero.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

theorem residual_positive_iff (D : YoungDiagram) (m j : ℕ) :
    m < D.colLen j ↔ j < D.rowLen m := by
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]

namespace Exit

variable {e f : Exit}

/-- Total number of columns at the chosen height, including positive tops. -/
def equalHeight (e : Exit) : ℕ := (e.src.map Prod.snd).count e.h

theorem height_end (he : e.Valid) :
    taller e.src e.h + e.equalHeight = taller e.src (e.h-1) := by
  have hp := height_pos he
  have h := count_succ_taller (e.src.map Prod.snd) (e.h-1)
  rw [Nat.sub_add_cancel hp] at h
  simp only [List.countP_map, Function.comp_def] at h
  rw [Nat.add_comm]
  exact h

theorem height_counts (he : e.Valid) :
    1 ≤ e.multiplicity ∧ e.multiplicity ≤ e.equalHeight ∧
    e.src.length - e.low = taller e.src e.h := by
  have h := height_end he
  have h' := zeroCount_le_taller (W := e.src) (height_pos he)
  have hb := taller_add_low e.src e.h
  have hp := e.multiplicity_pos
  change taller e.src e.h + e.multiplicity ≤ _ at h'
  change taller e.src e.h + e.low = _ at hb
  omega

theorem height_intervals {D : YoungDiagram} (he : e.Valid) (p : Profile D e.row e.src)
    (j : ℕ) :
    (D.colLen j - e.row > e.h ↔ j < e.src.length - e.low) ∧
    (D.colLen j - e.row = e.h ↔ e.src.length - e.low ≤ j ∧
      j < e.src.length - e.low + e.equalHeight) := by
  rw [(height_counts he).2.2, height_end he, p, p, ← residual_positive_iff,
    ← residual_positive_iff]
  have hb := residual_positive_iff D (e.row + e.h) j
  have := height_pos he
  omega

/-- For each height remove the moving zero, and add a new one only if
the step exchanges with a target of this height. -/
theorem zero_update (he : e.Valid) (j : ℕ) :
    e.dest.count (0,j) + (if j = e.h then 1 else 0) =
    e.src.count (0,j) + (if e.x = e.target.1 ∧ j = e.target.2 then 1 else 0) := by
  have hx := he.2.2.2.1
  have hb := he.2.2.2.2.1
  have h₁ : e.target ≠ (0,j) := by
    intro ht
    rw [ht] at hb
    simp only at hb
    omega
  have h₂ : (e.x, e.h) ≠ (0,j) := by simp [hx.ne']
  rw [dest,src]
  split <;> simp only [List.count_append, List.count_cons, beq_iff_eq, ite_eq_right h₁,
    ite_eq_right h₂] <;> simp only [Prod.mk.injEq, true_and] <;> split_ifs <;> omega

theorem next_height (he : e.Valid) (hd : f.src = e.dest) :
    e.h ≤ f.h := by
  rcases other_zero he (hd ▸ f.moving_mem : (0, f.h) ∈ e.dest) with h | h
  · exact he.2.1 _ h rfl
  · exact h.le

theorem next_length (hd : f.src = e.dest) : f.src.length = e.src.length := by
  simpa only [hd,List.length_map] using e.preserves_bottom.length_eq

/-- At least two minimal zeros leave one at the same minimum. -/
theorem next_repeated (he : e.Valid) (hf : f.Valid) (hd : f.src = e.dest)
    (hr : 2 ≤ e.multiplicity) :
    f.h = e.h ∧ f.multiplicity + 1 = e.multiplicity ∧ f.low = e.low ∧
    f.src.length - f.arm = e.src.length - e.low + e.multiplicity - 1 := by
  have hm := dest_multiplicity he
  have hmem : (0,e.h) ∈ f.src := by
    rw [hd, ← List.count_pos_iff]
    omega
  have hh := le_antisymm (hf.2.1 _ hmem rfl) (next_height he hd)
  have heq : f.multiplicity + 1 = e.multiplicity := by
    rw [multiplicity,hd,hh]
    exact hm
  have h₁ := (height_counts he).2.2
  have h₂ := (height_counts hf).2.2
  have hl := next_length hd
  have h₃ : taller f.src f.h = taller e.src e.h := by rw [hh,hd,preserves_taller]
  have h₄ : f.low = e.low := by
    have hb := taller_add_low e.src e.h
    have hc := taller_add_low f.src f.h
    change taller e.src e.h + e.low = _ at hb
    change taller f.src f.h + f.low = _ at hc
    omega
  rw [column_eq hf]
  omega

/-- A unique minimal zero forces a higher minimum at the next step. -/
theorem next_single (he : e.Valid) (hf : f.Valid) (hd : f.src = e.dest)
    (hr : e.multiplicity = 1) :
    e.h < f.h ∧ f.multiplicity ≤ f.equalHeight ∧ e.low + f.equalHeight ≤ f.low ∧
    f.src.length - f.arm ≤ e.src.length - e.low := by
  have h := next_height he hd
  have hlt : e.h < f.h := by
    by_contra! hn
    have hm := dest_multiplicity he
    have hc := f.multiplicity_pos
    rw [multiplicity,hd,le_antisymm hn h] at hc
    omega
  have hu : taller f.src (f.h - 1) ≤ taller f.src e.h := by
    apply List.countP_mono_left
    intro w _ hw
    simp only [decide_eq_true_eq] at hw ⊢
    omega
  have ht : taller f.src e.h = taller e.src e.h := by rw [hd,preserves_taller]
  have hb := taller_add_low e.src e.h
  have hc := taller_add_low f.src f.h
  change taller e.src e.h + e.low = _ at hb
  change taller f.src f.h + f.low = _ at hc
  have hl := next_length hd
  have heq := height_end hf
  have hbound := (height_counts hf).2.1
  rw [column_eq hf]
  omega

end Exit

theorem no_lower_with_zeros {W : Columns} (h : canLower W) : (0,0) ∉ W := by
  rw [← canLower_strip h]
  exact stripZeros_no_zero W

/-- Moving the last letter to the front preserves both word constraints.
Each nonempty rotated word has a unique presentation as a head and a tail. -/
theorem rotation_words (w : List ℕ) (n s : ℕ) :
    (w.length = s+1 ∧ w.sum = n) ↔
    ∃ a L, w = a :: L ∧ (L ++ [a]).length = s+1 ∧ (L ++ [a]).sum = n := by
  cases w <;> simp [Nat.add_comm]

namespace CoeffRules

variable {K : Type*} [Field K] {q t : K} {C : Columns → K}

/-- The array just after passing the final target, before any last rotation. -/
def lastPass (L R : Columns) (h : ℕ) : Columns :=
  if L = [] then R ++ [(0,h)] else L ++ (0,h) :: R

theorem lastPass_left {L R : Columns} (h : ℕ) (hp : L ≠ []) :
    lastPass L R h = L ++ (0,h) :: R := ite_eq_right hp

theorem lastPass_first (c : CoeffRules q t C) (R : Columns) (h : ℕ)
    (hb : Balanced ((0,h) :: R)) :
    C (lastPass [] R h) = t ^ h * C ((0,h) :: R) := by
  apply c.rotate_zero
  simp only [Balanced, topWeight, bottomWeight, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons, List.map_nil, List.sum_nil] at hb ⊢
  omega

/-- The intermediate formula before the two positions of the mover
are combined. A first-position mover has no winding yet. -/
theorem before_closing (c : CoeffRules q t C) (m : ℕ) {L R : Columns} {h : ℕ}
    (hm : moving L h R) (hb : Balanced (L ++ (0,h) :: R)) :
    C (L ++ (0,h) :: R) =
      (q-1) * ((allExits m (L ++ (0,h) :: R)).map (contribution q t C)).sum +
      q ^ crossings h (L ++ (0,h) :: R) *
        t ^ (if L = [] then 0 else h) * C (lastPass L R h) := by
  by_cases hl : L = []
  · subst L
    have he := c.segment h [] R [] (by simpa only [List.append_nil] using hb)
    rw [exit_sum q t C m hm]
    simp only [segmentSum, slots, List.map_nil, List.sum_nil, mul_zero, add_zero, List.nil_append,
      ite_true, pow_zero, mul_one, lastPass, crossings, List.countP_cons, decide_eq_true_eq,
      not_lt_zero, false_and, ite_false]
    simpa only [List.nil_append, List.append_nil, segmentSum, crossings, add_comm] using he
  · rw [ite_eq_right hl, lastPass_left h hl]
    exact c.circuit m hm hb

end CoeffRules

end LeanSF.HKOYEPositivity
