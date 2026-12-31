module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A finite polynomial calculation for a single label of a multiline queue

A monomial X^d records d skipped balls. The four letters 0, 1, 2, 3
represent an irrelevant column, a source, a target and a ball left free
for smaller labels. The variable of the polynomial records the number
of strands through a cut. No infinite sum or analytic specialization occurs.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open Polynomial

variable {K : Type*} [Field K]

/-- Multiply the polynomial variable by a. -/
noncomputable def scale (a : K) : K[X] →ₗ[K] K[X] where
  toFun f := f.comp (C a * X)
  map_add' := by intros; rw [add_comp]
  map_smul' := by intros; rw [RingHom.id_apply, smul_eq_C_mul, smul_eq_C_mul, mul_comp, C_comp]

theorem scale_eval (a b : K) (f : K[X]) : eval b (scale a f) = eval (a*b) f := by
  change eval b (f.comp _) = _
  rw [eval_comp, eval_mul, eval_C, eval_X]

theorem scale_mul (a : K) (f g : K[X]) : scale a (f*g) = scale a f * scale a g :=
  mul_comp _ _ _

theorem scale_C (a b : K) : scale a (C b) = C b := C_comp

theorem scale_X (a : K) : scale a X = C a * X := X_comp

theorem scale_one (a : K) : scale a 1 = 1 := one_comp

theorem scale_scale (a b : K) (hab : b*a = 1) (f : K[X]) :
    scale a (scale b f) = f := by
  change (f.comp _).comp _ = _
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, hab, map_one,
    one_mul, comp_X]

/-- A geometric functional with the wrap parameter z. -/
noncomputable def geometric (q z : K) : K[X] →ₗ[K] K :=
  lsum fun n => LinearMap.mulRight K ((1-z*q^n)⁻¹)

theorem geometric_monomial (q z : K) (n : ℕ) (a : K) :
    geometric q z (monomial n a) = a * (1-z*q^n)⁻¹ := by
  rw [geometric, lsum_apply, sum_monomial_index]
  · rfl
  · exact map_zero _

/-- The only denominators needed by a single label. -/
def Regular (q z : K) : Prop := ∀ n : ℕ, 1 - z * q^n ≠ 0

theorem geometric_cut {q z : K} (h : Regular q z) (f : K[X]) :
    geometric q z f = eval 1 f + z * geometric q z (scale q f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, map_add, eval_add, hf, hg]
    ring
  | monomial n a =>
    have hs : scale q (monomial n a) = monomial n (a*q^n) := by
      change (monomial n a).comp _ = _
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_comp,
        C_comp, pow_comp, X_comp, mul_pow, map_mul, map_pow, mul_assoc]
    rw [hs, geometric_monomial, geometric_monomial, eval_monomial, one_pow, mul_one]
    have hn := h n
    field_simp
    ring

/-- Single column operators in the order blank, source, target, skip. -/
noncomputable def letter (q : K) (a : Fin 4) : K[X] →ₗ[K] K[X] :=
  if a = 1 then scale q
  else if a = 2 then (LinearMap.mulLeft K (1-X)).comp (scale q⁻¹)
  else if a = 3 then LinearMap.mulLeft K X
  else LinearMap.id

theorem letter_source (q : K) (f : K[X]) : letter q 1 f = scale q f := rfl
theorem letter_target (q : K) (f : K[X]) : letter q 2 f = (1-X) * scale q⁻¹ f := rfl
theorem letter_skip (q : K) (f : K[X]) : letter q 3 f = X * f := rfl
theorem letter_blank (q : K) (f : K[X]) : letter q 0 f = f := rfl

/-- Read columns from left to right. -/
noncomputable def act (q : K) (w : List (Fin 4)) : K[X] →ₗ[K] K[X] :=
  w.foldr (fun a L => (letter q a).comp L) LinearMap.id

theorem act_cons (q : K) (a : Fin 4) (w : List (Fin 4)) (f : K[X]) :
    act q (a :: w) f = letter q a (act q w f) := rfl

theorem act_append (q : K) (u w : List (Fin 4)) (f : K[X]) :
    act q (u ++ w) f = act q u (act q w f) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, act_cons, act_cons, ih]

/-- Incoming strands at the right end minus incoming strands at the left. -/
def changeAt (a : Fin 4) : ℤ := if a = 1 then 1 else if a = 2 then -1 else 0

def flux (w : List (Fin 4)) : ℤ := (w.map changeAt).sum

theorem flux_append (u w : List (Fin 4)) : flux (u ++ w) = flux u + flux w := by
  simp only [flux, List.map_append, List.sum_append]

theorem flux_cons (a : Fin 4) (w : List (Fin 4)) :
    flux (a :: w) = changeAt a + flux w := by simp only [flux, List.map_cons, List.sum_cons]

theorem act_X {q : K} (hq : q ≠ 0) (w : List (Fin 4)) (f : K[X]) :
    act q w (X * f) = C (q ^ flux w) * X * act q w f := by
  induction w with
  | nil => simp [flux, act]
  | cons a w ih =>
    rw [act_cons, act_cons, flux_cons, zpow_add₀ hq, map_mul C, ih]
    rcases (show ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by decide) a with rfl|rfl|rfl|rfl <;> simp only [letter_source, letter_target,
      letter_skip, letter_blank, scale_mul, scale_C, scale_X]
    all_goals norm_num [changeAt]
    all_goals ring_nf
    exact Or.inl True.intro

theorem act_boundary {q : K} (hq : q ≠ 0) (w : List (Fin 4)) (n : ℕ)
    (hn : (n : ℤ) + flux w < 0) : eval (q^n) (act q w 1) = 0 := by
  induction w generalizing n with
  | nil => simp [flux] at hn; omega
  | cons a w ih =>
    rw [flux_cons] at hn
    rw [act_cons]
    rcases (show ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by decide) a with rfl|rfl|rfl|rfl
    · exact ih n (by change (n : ℤ) + (0 + flux w) < 0 at hn; omega)
    · rw [letter_source, scale_eval, ← pow_succ']
      exact ih (n+1) (by change (n : ℤ) + (1 + flux w) < 0 at hn; omega)
    · rw [letter_target, eval_mul, eval_sub, eval_one, eval_X, scale_eval]
      cases n with
      | zero => rw [pow_zero, sub_self, zero_mul]
      | succ n =>
        rw [pow_succ', inv_mul_cancel_left₀ hq, ih n, mul_zero]
        change ((n+1 : ℕ) : ℤ) + (-1 + flux w) < 0 at hn
        omega
    · rw [letter_skip, eval_mul, ih n, mul_zero]
      change (n : ℤ) + (0 + flux w) < 0 at hn
      omega

end LeanSF.HKOYEPositivity.MLQ
