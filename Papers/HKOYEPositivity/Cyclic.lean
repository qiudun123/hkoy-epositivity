module

public import Papers.HKOYEPositivity.PathCount
import Mathlib.Tactic.Ring

/-! # The cyclic coefficient recurrence

Move the minimum zero column across the right segment, rotate exactly
once, and then cross the left segment.  The empty left segment accounts
for a moving column which began in position one.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

/-- The initial value and four local identities in Lemma 3.2.  Rotation
is stated before division so the top and bottom roles are explicit. -/
structure CoeffRules {K : Type*} [Field K] (q t : K) (C : Columns → K) : Prop where
  empty : C [] = 1
  erase : ∀ L R : Columns, Balanced (L ++ (0,0) :: R) →
    C (L ++ (0,0) :: R) = C (L ++ R)
  obstruction : ∀ W, Balanced W → ∀ x, 0 < x → (x,0) ∈ W → C W = 0
  lower : ∀ W, Balanced W → W ≠ [] → (∀ w ∈ W, 0 < w.1 ∧ 0 < w.2) →
    C W = C (lowerColumns W)
  rotate : ∀ (L : Columns) (a h : ℕ), Balanced (L ++ [(a,h)]) →
    t ^ a * C (L ++ [(a,h)]) = t ^ h * C ((a,h) :: L)
  swapZero : ∀ (L R : Columns) (h B : ℕ), Balanced (L ++ (0,h) :: (0,B) :: R) →
    C (L ++ (0,h) :: (0,B) :: R) = C (L ++ (0,B) :: (0,h) :: R)
  swapPos : ∀ (L R : Columns) (h b B : ℕ), 0 < b →
    Balanced (L ++ (0,h) :: (b,B) :: R) →
    C (L ++ (0,h) :: (b,B) :: R) =
      q ^ (if B ≤ h then 1 else 0 : ℕ) * C (L ++ (b,B) :: (0,h) :: R) +
      (q-1) * (if h < B then C (L ++ (b,h) :: (0,B) :: R) else 0) +
      (q-1) * ((List.range (b-1)).map
        (fun k => C (L ++ (k+1,h) :: (b-(k+1),B) :: R))).sum

/-- A balanced reduced array cannot have just one column. -/
theorem Reduced.length_bound {W : Columns} (hr : Reduced W) (hb : Balanced W) :
    2 ≤ W.length := by
  obtain ⟨hl, k, hk⟩ := hr
  have hp : 0 < k := hl _ hk
  match W with
  | [] => simp at hk
  | [w] =>
    simp only [List.mem_singleton] at hk
    subst w
    simp [Balanced, topWeight, bottomWeight] at hb
    omega
  | _ :: _ :: _ => simp

namespace CoeffRules

variable {K : Type*} [Field K] {q t : K} {C : Columns → K}

theorem simplifies (c : CoeffRules q t C) (a b : ℕ × Columns)
    (s : Simplifies a b) (ha : Balanced a.2) : C a.2 = C b.2 := by
  rcases s with ⟨_, L, R, hl, hr⟩ | ⟨_, ne, hp, hl⟩
  · rw [hl, hr]
    exact c.erase L R (hl ▸ ha)
  · rw [hl]
    exact c.lower _ ha ne hp

theorem reduction_eq (c : CoeffRules q t C) {W : Columns} (h : Balanced W) :
    C W = C (reduction W) :=
  Reduces.coeff_eq C c.simplifies (normalForm_spec 0 W).1 h

theorem success (c : CoeffRules q t C) {W : Columns} (h : Balanced W)
    (he : reduction W = []) : C W = 1 := by
  rw [c.reduction_eq h, he, c.empty]

theorem failure (c : CoeffRules q t C) {W : Columns} (h : Balanced W)
    {x : ℕ} (hx : 0 < x) (hz : (x,0) ∈ reduction W) : C W = 0 := by
  rw [c.reduction_eq h, c.obstruction _ h.reduction x hx hz]

/-- Sum of all split and exchange terms, in the order used by letters. -/
def letterSum (C : Columns → K) (L R : Columns) (h : ℕ) (v : ℕ × ℕ) : K :=
  ((List.range (if h < v.2 then v.1 else v.1 - 1)).map fun k =>
    C (L ++ (k+1,h) :: (v.1 - (k+1),v.2) :: R)).sum

theorem letterSum_pos (C : Columns → K) (L R : Columns) (h b B : ℕ) (hb : 0 < b) :
    letterSum C L R h (b,B) =
      (if h < B then C (L ++ (b,h) :: (0,B) :: R) else 0) +
      ((List.range (b-1)).map (fun k => C (L ++ (k+1,h) :: (b-(k+1),B) :: R))).sum := by
  unfold letterSum
  simp only
  split
  · cases b with
    | zero => exact (Nat.lt_irrefl _ hb).elim
    | succ b => simp [List.range_succ, add_comm]
  · rw [zero_add]

/-- Number of columns in a segment contributing a factor q when crossed. -/
def crossings (h : ℕ) (W : Columns) : ℕ :=
  W.countP fun w => 0 < w.1 ∧ w.2 ≤ h

theorem crossings_cons (h : ℕ) (v : ℕ × ℕ) (R : Columns) :
    crossings h (v :: R) = crossings h [v] + crossings h R := by
  simpa only [crossings, List.cons_append, List.nil_append] using List.countP_append
    (p := fun w : ℕ × ℕ => 0 < w.1 ∧ w.2 ≤ h) (l₁ := [v]) (l₂ := R)

/-- One adjacent move, including equality of the two heights and a
zero target. This is Lemma 3.2(d), with equation (19) for positive b. -/
theorem neighbour (c : CoeffRules q t C) (L R : Columns) (h : ℕ) (v : ℕ × ℕ)
    (hb : Balanced (L ++ (0,h) :: v :: R)) :
    C (L ++ (0,h) :: v :: R) = q ^ crossings h [v] * C (L ++ v :: (0,h) :: R) +
      (q-1) * letterSum C L R h v := by
  rcases v with ⟨b,B⟩
  by_cases hz : b = 0
  · subst b
    simpa [crossings, letterSum] using c.swapZero L R h B hb
  · have hp := Nat.pos_of_ne_zero hz
    rw [c.swapPos L R h b B hp hb, letterSum_pos C L R h b B hp, mul_add, ← add_assoc]
    simp [crossings, hp]

/-- Sum of exits taken inside one segment, with all letters at a single
target sharing the same crossing weight. -/
def segmentSum (q : K) (C : Columns → K) (h : ℕ) (A B Z : Columns) : K :=
  ((slots B).map fun p => q ^ crossings h p.1 *
    letterSum C (A ++ p.1) (p.2.2 ++ Z) h p.2.1).sum

theorem segmentSum_cons (q : K) (C : Columns → K) (h : ℕ)
    (A B Z : Columns) (v : ℕ × ℕ) :
    segmentSum q C h A (v :: B) Z = letterSum C A (B ++ Z) h v +
      q ^ crossings h [v] * segmentSum q C h (A ++ [v]) B Z := by
  simp only [segmentSum, slots, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_def, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
    ← List.sum_map_mul_left]
  have he : crossings h [] = 0 := rfl
  simp only [he, pow_zero, one_mul]
  congr 2
  apply List.map_congr_left
  intro p _
  rw [crossings_cons h v p.1, pow_add, mul_assoc]

theorem segment (c : CoeffRules q t C) (h : ℕ) (A B Z : Columns)
    (hb : Balanced (A ++ (0,h) :: (B ++ Z))) :
    C (A ++ (0,h) :: (B ++ Z)) =
      q ^ crossings h B * C ((A ++ B) ++ (0,h) :: Z) +
      (q-1) * segmentSum q C h A B Z := by
  induction B generalizing A with
  | nil => simp [segmentSum, slots, crossings]
  | cons v B ih =>
    rw [List.cons_append] at hb ⊢
    have hb' : Balanced ((A ++ [v]) ++ (0,h) :: (B ++ Z)) := by
      simp only [Balanced, topWeight, bottomWeight, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons, List.map_nil, List.sum_nil] at hb ⊢
      omega
    have ht := ih (A ++ [v]) hb'
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ht
    rw [c.neighbour _ _ _ _ hb, ht, segmentSum_cons, crossings_cons h v B, pow_add,
      List.append_assoc, List.cons_append]
    ring


/-- The term of the exit sum, with the common factor omitted. -/
def contribution (q t : K) (C : Columns → K) (e : Exit) : K :=
  q ^ e.beta * t ^ (e.epsilon * e.h) * C e.dest

theorem right_segment (q t : K) (C : Columns → K) (m h : ℕ) (L R : Columns) :
    (((slots R).flatMap (rightLetters m h L)).map (contribution q t C)).sum =
      segmentSum q C h L R [] := by
  rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map, segmentSum]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨A,v,B⟩ _
  simp only [Function.comp_def, rightLetters, letters, List.map_map, contribution,
    Exit.beta, Exit.skipped, Exit.epsilon, Exit.dest, Bool.false_eq_true, ite_false,
    zero_mul, pow_zero, mul_one, crossings, letterSum, List.append_nil, ← List.sum_map_mul_left]

theorem left_segment (q t : K) (C : Columns → K) (m h : ℕ) (L R : Columns) :
    (((slots L).flatMap (leftLetters m h R)).map (contribution q t C)).sum =
      q ^ crossings h R * t ^ h * segmentSum q C h [] L R := by
  rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map, segmentSum,
    ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨A,v,B⟩ _
  simp only [Function.comp_def, leftLetters, letters, List.map_map, contribution,
    Exit.beta, Exit.skipped, Exit.epsilon, Exit.dest, ite_true, one_mul, crossings, letterSum,
    List.nil_append, List.countP_append, pow_add, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  ring

theorem exit_sum (q t : K) (C : Columns → K) (m : ℕ) {L R : Columns} {h : ℕ}
    (hm : moving L h R) :
    ((allExits m (L ++ (0,h) :: R)).map (contribution q t C)).sum =
      segmentSum q C h L R [] + q ^ crossings h R * t ^ h * segmentSum q C h [] L R := by
  rw [((allExits_at_moving m hm).map _).sum_eq, List.map_append, List.sum_append,
    right_segment, left_segment]

theorem rotate_zero (c : CoeffRules q t C) (L : Columns) (h : ℕ)
    (hb : Balanced (L ++ [(0,h)])) :
    C (L ++ [(0,h)]) = t ^ h * C ((0,h) :: L) := by
  simpa using c.rotate L 0 h hb

/-- The return term of the circuit includes one rotation, even if the
left segment is empty.  This formula does not require division. -/
theorem circuit (c : CoeffRules q t C) (m : ℕ) {L R : Columns} {h : ℕ}
    (hm : moving L h R) (hb : Balanced (L ++ (0,h) :: R)) :
    C (L ++ (0,h) :: R) =
      (q-1) * ((allExits m (L ++ (0,h) :: R)).map (contribution q t C)).sum +
      q ^ crossings h (L ++ (0,h) :: R) * t ^ h * C (L ++ (0,h) :: R) := by
  have hb₁ : Balanced ((L ++ R) ++ [(0,h)]) := by
    simp only [Balanced, topWeight, bottomWeight, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, List.map_nil, List.sum_nil] at hb ⊢
    omega
  have hb₂ : Balanced ([] ++ (0,h) :: (L ++ R)) := by
    simp only [Balanced, topWeight, bottomWeight, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, List.map_nil, List.sum_nil] at hb ⊢
    omega
  have h₁ := c.segment h L R [] (by simpa only [List.append_nil] using hb)
  have h₂ := c.segment h [] L R hb₂
  simp only [List.append_nil] at h₁
  simp only [List.nil_append] at h₂
  rw [c.rotate_zero _ _ hb₁, h₂] at h₁
  have hcross : crossings h (L ++ (0,h) :: R) = crossings h L + crossings h R := by
    simp [crossings, List.countP_append]
  rw [exit_sum q t C m hm, hcross, pow_add]
  exact h₁.trans (by ring)

theorem arm_height {L R : Columns} {h m : ℕ} {e : Exit}
    (hm : moving L h R) (he : e ∈ allExits m (L ++ (0,h) :: R)) :
    e.arm = crossings h (L ++ (0,h) :: R) ∧ e.h = h := by
  obtain ⟨_, hs, hv⟩ := mem_allExits.mp he
  obtain ⟨hh, _, _⟩ := moving_unique ((e.valid_iff.mp hv).1) hm (e.src_eq.symm.trans hs)
  refine ⟨?_, hh⟩
  rw [Exit.arm_count hv, hs, hh]
  rfl

/-- Proposition 3.6 with its common factor outside the sum. -/
theorem factored (c : CoeffRules q t C)
    (hn : ∀ d h : ℕ, 0 < h → 1 - q ^ d * t ^ h ≠ 0)
    (m : ℕ) {L R : Columns} {h : ℕ} (hm : moving L h R)
    (hb : Balanced (L ++ (0,h) :: R)) :
    C (L ++ (0,h) :: R) =
      (q-1) / (1 - q ^ crossings h (L ++ (0,h) :: R) * t ^ h) *
      ((allExits m (L ++ (0,h) :: R)).map (contribution q t C)).sum := by
  have hp : 0 < h := ((moving_iff _ _ _).mp hm).1 (0,h) (by simp)
  rw [div_mul_eq_mul_div, eq_div_iff (hn _ _ hp), mul_comm, sub_mul, one_mul]
  exact sub_eq_iff_eq_add.mpr (c.circuit m hm hb)

/-- Proposition 3.6 with each coefficient attached to its step. -/
theorem cyclic (c : CoeffRules q t C)
    (hn : ∀ d h : ℕ, 0 < h → 1 - q ^ d * t ^ h ≠ 0)
    (m : ℕ) (W : Columns) (hb : Balanced W) (hr : Reduced W) :
    C W = ((allExits m W).map (fun e => stepWeight q t e * C e.dest)).sum := by
  obtain ⟨L,h,R,rfl,hm⟩ := hr.exists_moving
  rw [c.factored hn m hm hb, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨hd, hh⟩ := arm_height hm he
  dsimp only [contribution, stepWeight]
  rw [hd, hh, div_mul_eq_mul_div, div_mul_eq_mul_div]
  ring

theorem no_steps (c : CoeffRules q t C)
    (hn : ∀ d h : ℕ, 0 < h → 1 - q ^ d * t ^ h ≠ 0)
    (m : ℕ) (W : Columns) (hb : Balanced W) (hr : Reduced W)
    (he : allExits m W = []) : C W = 0 := by
  rw [c.cyclic hn m W hb hr, he, List.map_nil, List.sum_nil]

/-- The coefficient identities in Lemma 3.2 suffice for path expansion,
without an additional recurrence hypothesis. -/
theorem expansion (c : CoeffRules q t C)
    (hn : ∀ d h : ℕ, 0 < h → 1 - q ^ d * t ^ h ≠ 0)
    (D : YoungDiagram) (γ : ℕ → ℕ) (h : Balanced (initialColumns D γ)) :
    C (initialColumns D γ) = ((diagramPaths D γ).map (pathWeight (stepWeight q t))).sum :=
  coeff_path_expansion q t C c.simplifies c.empty c.obstruction (c.cyclic hn) D γ h

/-- The boundary move combines parts (c) and (d) of Lemma 3.2. -/
theorem boundary (c : CoeffRules q t C) (v : ℕ × ℕ) (R : Columns) (h : ℕ)
    (hb : Balanced ((v :: R) ++ [(0,h)])) :
    C ((v :: R) ++ [(0,h)]) =
      t ^ h * (q ^ crossings h [v] * C (v :: (0,h) :: R) +
        (q-1) * letterSum C [] R h v) := by
  have ha : Balanced ([] ++ (0,h) :: v :: R) := by
    simp only [Balanced, topWeight, bottomWeight, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, List.map_nil, List.sum_nil] at hb ⊢
    omega
  rw [c.rotate_zero _ _ hb]
  exact congrArg (t ^ h * ·) (c.neighbour [] R h v ha)

/-- Crossing count d as D minus r, including the empty exit sum. -/
theorem crossings_eq {L R : Columns} {h : ℕ} (hm : moving L h R) :
    crossings h (L ++ (0,h) :: R) =
      (L ++ (0,h) :: R).countP (fun w => w.2 ≤ h) -
      (L ++ (0,h) :: R).count (0,h) := by
  rw [low_count_split ((moving_iff _ _ _).mp hm).2.1, Nat.add_sub_cancel_left]
  rfl

/-- Rotation with the exponent in the form of Lemma 3.2(c). -/
theorem rotate_zpow (c : CoeffRules q t C) (ht : t ≠ 0) (L : Columns) (a h : ℕ)
    (hb : Balanced (L ++ [(a,h)])) :
    C (L ++ [(a,h)]) = t ^ ((h : ℤ) - (a : ℤ)) * C ((a,h) :: L) := by
  rw [zpow_sub₀ ht, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero a ht), mul_comm]
  exact c.rotate L a h hb

/-- Sum the one-word expansions while retaining the word in each path label. -/
theorem orbit_expansion {α : Type*} (c : CoeffRules q t C)
    (hn : ∀ d h : ℕ, 0 < h → 1 - q ^ d * t ^ h ≠ 0)
    (D : YoungDiagram) (toRow : α → ℕ → ℕ) (orbit : List α)
    (hb : ∀ a ∈ orbit, Balanced (initialColumns D (toRow a))) :
    (orbit.map (fun a => C (initialColumns D (toRow a)))).sum =
      ((orbitPaths D toRow orbit).map (fun p => pathWeight (stepWeight q t) p.2)).sum :=
  sum_orbitPaths _ _ _ _ _ fun a ha => c.expansion hn D (toRow a) (hb a ha)

end CoeffRules

end LeanSF.HKOYEPositivity
