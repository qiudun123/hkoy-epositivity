module

public import Papers.HKOYEPositivity.QueueOscillator
import Mathlib.Tactic.Ring

/-! # Twisted cyclicity and local relations for one queue label

The weight is normalized by the geometric sum of the unused balls.
A rotation of a source and a rotation of a target have opposite twists.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open Polynomial

variable {K : Type*} [Field K] {q z : K}

/-- A balanced word has as many nonvertical sources as targets. -/
noncomputable def trace (q z : K) (w : List (Fin 4)) : K :=
  if flux w = 0 then (1 - z*q^(w.count 3)) * geometric q z (act q w 1) else 0

theorem trace_blank (q z : K) (u v : List (Fin 4)) :
    trace q z (u ++ 0 :: v) = trace q z (u ++ v) := by
  simp only [trace, flux_append, flux_cons, act_append, act_cons, letter_blank,
    List.count_append, List.count_cons, changeAt]
  norm_num

theorem trace_source (hq : q ≠ 0) (h : Regular q z) (w : List (Fin 4)) :
    trace q z (w ++ [1]) = z * trace q z (1 :: w) := by
  have he : flux (w ++ [1]) = 1 + flux w := by
    rw [flux_append, add_comm]; rfl
  have he' : flux (1 :: w) = 1 + flux w := rfl
  simp only [trace, he, he', act_append, act_cons, letter_source, List.count_append]
  have h1 : act q [] 1 = 1 := rfl
  rw [h1, scale_one, show ([1] : List (Fin 4)).count 3 = 0 from rfl, add_zero,
    List.count_cons_of_ne (by decide : (1 : Fin 4) ≠ 3)]
  split
  · rename_i hw
    have hz := act_boundary hq w 0 (by omega)
    rw [pow_zero] at hz
    rw [geometric_cut h (act q w 1), hz, zero_add]
    ring_nf
  · rw [mul_zero]

theorem trace_target (hq : q ≠ 0) (h : Regular q z) (w : List (Fin 4)) :
    trace q z (2 :: w) = z * trace q z (w ++ [2]) := by
  have he : flux (w ++ [2]) = -1 + flux w := by
    rw [flux_append, add_comm]; rfl
  have he' : flux (2 :: w) = -1 + flux w := rfl
  simp only [trace, he, he', act_append, act_cons, letter_target, List.count_append]
  have h1 : act q [] 1 = 1 := rfl
  rw [h1, scale_one, show ([2] : List (Fin 4)).count 3 = 0 from rfl, add_zero,
    List.count_cons_of_ne (by decide : (2 : Fin 4) ≠ 3)]
  split
  · rename_i hw
    have hb := act_X hq w 1
    rw [mul_one, show flux w = 1 by omega, zpow_one] at hb
    rw [geometric_cut h ((1-X)*_), eval_mul, eval_sub, eval_one, eval_X, sub_self, zero_mul,
      zero_add, scale_mul, map_sub, scale_one, scale_X, scale_scale q q⁻¹ (inv_mul_cancel₀ hq),
      mul_one, map_sub, hb, sub_mul, one_mul]
    ring_nf
  · rw [mul_zero]

theorem trace_skip (hq : q ≠ 0) (z : K) (w : List (Fin 4)) :
    trace q z (3 :: w) = trace q z (w ++ [3]) := by
  have he : flux (w ++ [3]) = flux w := by rw [flux_append]; exact add_zero _
  have he' : flux (3 :: w) = flux w := zero_add _
  simp only [trace, he, he', act_append, act_cons, letter_skip, List.count_append]
  rw [List.count_cons_self, show ([3] : List (Fin 4)).count 3 = 1 from rfl]
  split
  · rename_i hw
    change _ = _ * geometric q z (act q w (X * 1))
    rw [act_X hq, hw, zpow_zero, map_one C, one_mul]
  · rfl


/-- Substituting a local polynomial operator into a fixed context. -/
noncomputable def cut (q z : K) (u v : List (Fin 4)) (d : ℤ) (n : ℕ) : K[X] →ₗ[K] K :=
  if flux u + (d + flux v) = 0 then
    (1-z*q^(u.count 3 + (n + v.count 3))) • (geometric q z).comp (act q u)
  else 0

theorem trace_cut (q z : K) (u w v : List (Fin 4)) :
    trace q z (u ++ (w ++ v)) =
      cut q z u v (flux w) (w.count 3) (act q w (act q v 1)) := by
  simp only [trace, cut, flux_append, List.count_append, act_append]
  split <;> rfl

theorem letter_xy (hq : q ≠ 0) (f : K[X]) :
    letter q 1 (letter q 2 f) =
      q • letter q 2 (letter q 1 f) + (1-q) • f := by
  rw [letter_source, letter_target, letter_target, letter_source, scale_mul,
    map_sub, scale_one, scale_X, scale_scale q q⁻¹ (inv_mul_cancel₀ hq),
    scale_scale q⁻¹ q (mul_inv_cancel₀ hq), smul_eq_C_mul, smul_eq_C_mul, map_sub,
    map_one C]
  ring

theorem letter_xh (q : K) (f : K[X]) :
    letter q 1 (letter q 3 f) = q • letter q 3 (letter q 1 f) := by
  rw [letter_source, letter_skip, letter_skip, letter_source, scale_mul, scale_X,
    smul_eq_C_mul, mul_assoc]

theorem letter_hy (hq : q ≠ 0) (f : K[X]) :
    letter q 3 (letter q 2 f) = q • letter q 2 (letter q 3 f) := by
  rw [letter_skip, letter_target, letter_target, letter_skip, scale_mul, scale_X,
    smul_eq_C_mul, mul_left_comm (C q), ← mul_assoc (C q), ← mul_assoc (C q),
    ← map_mul C, mul_inv_cancel₀ hq, map_one C]
  ring

/-- A source may pass a still-free ball, or match it with numerator 1−q. -/
theorem trace_xy (hq : q ≠ 0) (z : K) (u v : List (Fin 4)) :
    trace q z (u ++ 1 :: 2 :: v) =
      q * trace q z (u ++ 2 :: 1 :: v) + (1-q) * trace q z (u ++ v) := by
  rw [show 1 :: 2 :: v = [1,2] ++ v from rfl, show 2 :: 1 :: v = [2,1] ++ v from rfl,
    trace_cut, trace_cut, show flux [1,2] = 0 by decide, show flux [2,1] = 0 by decide]
  change cut q z u v 0 0 (letter q 1 (letter q 2 (act q v 1))) =
    q * cut q z u v 0 0 (letter q 2 (letter q 1 (act q v 1))) + _
  rw [letter_xy hq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact congrArg (fun a => _ + (1-q)*a) (trace_cut q z u [] v).symm

theorem trace_xh (q z : K) (u v : List (Fin 4)) :
    trace q z (u ++ 1 :: 3 :: v) = q * trace q z (u ++ 3 :: 1 :: v) := by
  rw [show 1 :: 3 :: v = [1,3] ++ v from rfl, show 3 :: 1 :: v = [3,1] ++ v from rfl,
    trace_cut, trace_cut]
  change cut q z u v 1 1 (letter q 1 (letter q 3 (act q v 1))) =
    q * cut q z u v 1 1 (letter q 3 (letter q 1 (act q v 1)))
  rw [letter_xh, map_smul, smul_eq_mul]

theorem trace_hy (hq : q ≠ 0) (z : K) (u v : List (Fin 4)) :
    trace q z (u ++ 3 :: 2 :: v) = q * trace q z (u ++ 2 :: 3 :: v) := by
  rw [show 3 :: 2 :: v = [3,2] ++ v from rfl, show 2 :: 3 :: v = [2,3] ++ v from rfl,
    trace_cut, trace_cut]
  change cut q z u v (-1) 1 (letter q 3 (letter q 2 (act q v 1))) =
    q * cut q z u v (-1) 1 (letter q 2 (letter q 3 (act q v 1)))
  rw [letter_hy hq, map_smul, smul_eq_mul]

end LeanSF.HKOYEPositivity.MLQ
