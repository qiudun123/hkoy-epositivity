module

public import Papers.HKOYEPositivity.QueueTrace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Matching one source to an available ball

Deleting a target is represented by its two sides before deletion. Equal
residual words from distinct targets remain separate summands. The second
scan wraps once, contributing the power of t in the queue formula.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

abbrev Strip := List (Fin 4)

/-- The free lower balls consist of targets and balls awaiting a smaller label. -/
def free (w : Strip) : ℕ := w.count 2 + w.count 3

theorem free_append (u v : Strip) : free (u ++ v) = free u + free v := by
  simp only [free, List.count_append]
  omega

theorem free_cons (a : Fin 4) (w : Strip) :
    free (a :: w) = free [a] + free w := by
  exact free_append [a] w

/-- All choices of a ball of the prescribed label in left-to-right order. -/
def targets : Strip → List (Strip × Strip)
  | [] => []
  | a :: w => (if a = 2 then [([],w)] else []) ++
    (targets w).map (fun p => (a :: p.1, p.2))

theorem mem_targets {u v w : Strip} : (u,v) ∈ targets w ↔ w = u ++ 2 :: v := by
  induction w generalizing u with
  | nil => simp [targets]
  | cons a w ih =>
    cases u <;> by_cases ha : a = 2 <;> simp [targets, ha, ih, and_comm]
    exact eq_comm

theorem targets_nodup (w : Strip) : (targets w).Nodup := by
  induction w with
  | nil => simp [targets]
  | cons a w ih =>
    have h := ih.map (show Function.Injective (fun p : Strip × Strip => (a :: p.1, p.2)) by
      rintro ⟨u,v⟩ ⟨r,s⟩
      simp)
    by_cases ha : a = 2
    · subst a
      simp [targets, h]
    · simp [targets, ha, h]

variable {K : Type*} [Field K] {q z : K}

/-- All targets encountered before the end of a linear scan. -/
noncomputable def scan (q : K) (f : Strip → K) (w : Strip) : K :=
  ((targets w).map fun p => q ^ free p.1 * f (p.1 ++ p.2)).sum

theorem times_sum {α : Type*} (x : K) (l : List α) (f : α → K) :
    x * (l.map f).sum = (l.map fun a => x * f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

theorem scan_cons (q : K) (f : Strip → K) (a : Fin 4) (w : Strip) :
    scan q f (a :: w) = (if a = 2 then f w else 0) +
      q ^ free [a] * scan q (fun l => f (a :: l)) w := by
  simp only [scan, targets, List.map_append, List.sum_append, List.map_map]
  congr 1
  · split <;> simp [free]
  · rw [times_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_def, List.cons_append, free_cons a p.1, pow_add, mul_assoc]

theorem trace_move (hq : q ≠ 0) (z : K) (u v : Strip) (a : Fin 4) :
    trace q z (u ++ 1 :: a :: v) =
      (1-q)*(if a = 2 then trace q z (u ++ v) else 0) +
      q ^ free [a] * trace q z (u ++ a :: 1 :: v) := by
  rcases (show ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by decide) a with rfl|rfl|rfl|rfl
  · have h := trace_blank q z (u ++ [1]) v
    simp only [List.append_assoc, List.singleton_append] at h
    rw [h, trace_blank]
    norm_num [free]
  · norm_num [free]
  · rw [trace_xy hq]
    norm_num [free, add_comm]
  · rw [trace_xh]
    norm_num [free]

theorem trace_scan (hq : q ≠ 0) (z : K) (u v r : Strip) :
    trace q z (u ++ 1 :: (v ++ r)) =
      (1-q) * scan q (fun l => trace q z (u ++ (l ++ r))) v +
      q ^ free v * trace q z (u ++ (v ++ 1 :: r)) := by
  induction v generalizing u with
  | nil => simp [scan, targets, free]
  | cons a v ih =>
    rw [List.cons_append, trace_move hq, scan_cons, free_cons a v, pow_add]
    have hi := ih (u ++ [a])
    simp only [List.append_assoc, List.singleton_append] at hi
    rw [hi]
    simp only [List.cons_append]
    ring

/-- Sum over all possible partners of the marked source, before or after wrapping. -/
noncomputable def pick (q z : K) (f : Strip → K) (u v : Strip) : K :=
  (1-q) / (1-z*q^(free u + free v)) *
    (scan q (fun l => f (u ++ l)) v + z * q^free v * scan q (fun l => f (l ++ v)) u)

/-- The trace satisfies exactly the queue matching recursion for any marked source. -/
theorem trace_pick (hq : q ≠ 0) (h : Regular q z) (u v : Strip) :
    trace q z (u ++ 1 :: v) = pick q z (trace q z) u v := by
  have a := trace_scan hq z u v []
  simp only [List.append_nil, ← List.append_assoc, trace_source hq h] at a
  have b := trace_scan hq z [] u v
  simp only [List.nil_append] at b
  rw [b] at a
  have hn := h (free u + free v)
  unfold pick
  rw [div_mul_eq_mul_div, eq_div_iff hn, pow_add]
  linear_combination a

theorem flux_count (w : Strip) : flux w = (w.count 1 : ℤ) - w.count 2 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [flux_cons, ih]
    rcases (show ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by decide) a with rfl|rfl|rfl|rfl <;>
      norm_num [changeAt, List.count_cons] <;> omega

open Polynomial

theorem act_free (q : K) (w : Strip) (hx : 1 ∉ w) (hy : 2 ∉ w) :
    act q w 1 = X ^ w.count 3 := by
  induction w with
  | nil => exact (pow_zero _).symm
  | cons a w ih =>
    simp only [List.mem_cons, not_or] at hx hy
    rw [act_cons, ih hx.2 hy.2]
    rcases (show ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by decide) a with rfl|rfl|rfl|rfl
    · rw [letter_blank, List.count_cons_of_ne (by decide : (0 : Fin 4) ≠ 3)]
    · exact (hx.1 rfl).elim
    · exact (hy.1 rfl).elim
    · rw [letter_skip, List.count_cons_self, pow_succ']

theorem trace_free (h : Regular q z) (w : Strip) (hx : 1 ∉ w) :
    trace q z w = if 2 ∈ w then 0 else 1 := by
  have hx' : w.count 1 = 0 := List.count_eq_zero_of_not_mem hx
  rw [trace, flux_count, hx']
  by_cases hy : 2 ∈ w
  · have hp := List.count_pos_iff.mpr hy
    rw [ite_eq_right (by omega), ite_eq_left hy]
  · have hp := List.count_eq_zero_of_not_mem hy
    rw [ite_eq_left (by omega), ite_eq_right hy, act_free q w hx hy]
    have e : (X ^ (w.count 3) : K[X]) = monomial (w.count 3) 1 := by
      rw [← C_mul_X_pow_eq_monomial, map_one, one_mul]
    rw [e, geometric_monomial, one_mul, mul_inv_cancel₀ (h _)]

end LeanSF.HKOYEPositivity.MLQ
