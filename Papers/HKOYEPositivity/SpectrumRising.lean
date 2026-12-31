module

public import Papers.HKOYEPositivity.SpectrumDigits
public import Papers.HKOYEPositivity.SpectrumEvaluation
import Mathlib.Tactic.Ring

/-! # The finite comparison for each decoded elementary coordinate

Reversing the t-columns implements the negative power substitution.
An independent bound on the value at two ensures that the parallel
comparisons never overflow their reserved space. The proof also treats
an empty code, missing final columns and odd spans.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

open Finset LowDegree

variable {n k : ℕ}

/-- Check the five packed comparisons after testing the dimensions. -/
def checkRising (n : ℕ) (s : Shape) (zs : Code) : Bool :=
  (decide (8*width s+8 ≤ 512) && decide (zs.length ≤ height s + 1) &&
    decide (5*height s + width s + 32 ≤ 511) && decide (height s ≤ 100)) &&
    [1,2,3,4,5].all fun k =>
      let x := (horner 512 (width s) (512*k) zs.reverse).toNat *
        (1 <<< (512*k*(height s+1-zs.length))) / (radix-1)^n
      rising x (span s k)

/-- Sums over the list of hook exponents are diagram sums. -/
theorem sum_hooks (μ : Nat.Partition n) (f : ℕ × ℕ → ℕ) :
    let D := YoungDiagram.ofPartition μ
    ((hookExponents (partitionRows μ)).map f).sum =
      ∑ u ∈ D.cells, f (cellArm D u, cellHeight D u) := by
  let D := YoungDiagram.ofPartition μ
  have h : partitionRows μ = D.rowLens := rfl
  have hf : ∀ u ∈ D.cells, u.1 ∈ range (D.colLen 0) := by
    intro u hu
    exact mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
      (D.up_left_mem (le_refl _) (Nat.zero_le _) hu))
  change _ = ∑ u ∈ D.cells, f (cellArm D u, cellHeight D u)
  rw [hookExponents, h, rowLens_zipIdx, List.map_flatMap, List.flatMap,
    List.sum_flatten, List.map_map, List.map_map, ← sum_fiberwise_of_maps_to hf,
    ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.map_map, rowLens_count]
  change _ = ∑ c ∈ D.row i, f (cellArm D c, cellHeight D c)
  rw [YoungDiagram.row_eq_prod, sum_product, sum_singleton,
    ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rfl

theorem height_rows (μ : Nat.Partition n) :
    height (partitionRows μ) = rowWeight (YoungDiagram.ofPartition μ) :=
  (sum_hooks μ Prod.snd).trans (sum_cellHeight _)

theorem span_rows (μ : Nat.Partition n) (k : ℕ) :
    span (partitionRows μ) k = reciprocitySpan μ k :=
  sum_hooks μ (fun v => k*v.2 + v.1 - 1)

theorem column_eval {A : Type} [CommRing A] (x y : A) (w z : ℕ) :
    atParameters x y (column w z) =
      ∑ i ∈ range w, (signedByte w z i : A) * x^i := by
  simp [column, atParameters, Polynomial.eval₂_monomial]

theorem series_cons {A : Type} [CommRing A] (x y : A) (w z : ℕ) (zs : Code) :
    atParameters x y (series w (z::zs)) =
      atParameters x y (column w z) + y * atParameters x y (series w zs) := by
  rw [series, map_add, map_mul, show atParameters x y Polynomial.X = y by simp [atParameters]]

theorem series_snoc {A : Type} [CommRing A] (x y : A) (w z : ℕ) (zs : Code) :
    atParameters x y (series w (zs ++ [z])) =
      atParameters x y (series w zs) + y^zs.length * atParameters x y (column w z) := by
  induction zs with
  | nil => rw [List.nil_append, series_cons]; simp [series]
  | cons z' zs ih =>
    rw [List.cons_append, series_cons, series_cons, ih, List.length_cons, pow_succ]
    ring

/-- Reversal exchanges the order of powers of t. -/
theorem series_reverse (x y : ℚ) (hy : y ≠ 0) (w : ℕ) (zs : Code) :
    y^zs.length * atParameters x y⁻¹ (series w zs) =
      y * atParameters x y (series w zs.reverse) := by
  induction zs with
  | nil => simp [series]
  | cons z zs ih =>
    rw [series_cons, List.reverse_cons, series_snoc, List.length_reverse,
      List.length_cons, pow_succ, mul_add, mul_assoc _ y (y⁻¹ * _), mul_inv_cancel_left₀ hy,
      ih, column_eval, column_eval]
    ring

/-- Restore omitted final columns and account for the one-based row weight. -/
theorem series_clear (x : ℚ) (hx : x ≠ 0) (w k d : ℕ) (zs : Code)
    (hl : zs.length ≤ d + 1) :
    x^(k*d) * atParameters x (x^k)⁻¹ (series w zs) =
      atParameters x (x^k) (series w zs.reverse) * x^(k*(d+1-zs.length)) := by
  let y := x^k
  have hy : y ≠ 0 := pow_ne_zero k hx
  rw [pow_mul, pow_mul]
  apply mul_left_cancel₀ hy
  rw [← mul_assoc, ← pow_succ', show d+1 = d+1-zs.length+zs.length from
    (Nat.sub_add_cancel hl).symm, pow_add, mul_assoc, series_reverse x y hy]
  rw [Nat.sub_add_cancel hl]
  ac_rfl

theorem eval_nat_cast (x : ℕ) (p : Polynomial ℕ) :
    ((p.eval x : ℕ) : ℚ) = naturalAt (x : ℚ) p := by
  have h : (Nat.castRingHom ℚ).comp (Polynomial.evalRingHom x) = naturalAt (x : ℚ) := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [naturalAt_X]
  exact DFunLike.congr_fun h p

theorem atParameters_cast (x k : ℕ) (p : Poly) :
    ((atParameters (x : ℤ) ((x : ℤ)^k) p : ℤ) : ℚ) =
      atParameters (x : ℚ) ((x : ℚ)^k) p := by
  have h : (Int.castRingHom ℚ).comp (atParameters (x : ℤ) ((x : ℤ)^k)) =
      atParameters (x : ℚ) ((x : ℚ)^k) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact Subsingleton.elim _ _
      · simp [atParameters]
    · simp [atParameters]
  exact DFunLike.congr_fun h p

/-- The reversed integer evaluation recovers the normalized polynomial
multiplied by the exact denominator. -/
theorem eval_reversed (μ ν : Nat.Partition n) (hk : 1 ≤ k) (zs : Code)
    (he : series (width (partitionRows μ)) zs = elementaryPolynomial μ ν)
    (hl : zs.length ≤ height (partitionRows μ) + 1) (x : ℕ) (hx : 1 < x) :
    let s := partitionRows μ
    atParameters (x : ℤ) ((x : ℤ)^k) (series (width s) zs.reverse) *
      (x : ℤ)^(k*(height s+1-zs.length)) =
        (((x-1)^n * (positiveElementary μ ν hk).eval x : ℕ) : ℤ) := by
  dsimp only
  have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, atParameters_cast, Int.cast_pow, Int.cast_natCast,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hx.le, Nat.cast_one,
    eval_nat_cast, ← series_clear _ hx' _ _ _ _ hl, he, height_rows, elementary_cleared _ hx']

/-- Taking the positive part of the integer evaluation is exact. The
cleared polynomial is nonnegative and the restoring power is positive. -/
theorem eval_reversed_nat (μ ν : Nat.Partition n) (hk : 1 ≤ k) (zs : Code)
    (he : series (width (partitionRows μ)) zs = elementaryPolynomial μ ν)
    (hl : zs.length ≤ height (partitionRows μ) + 1) (x : ℕ) (hx : 1 < x) :
    let s := partitionRows μ
    (atParameters (x : ℤ) ((x : ℤ)^k) (series (width s) zs.reverse)).toNat *
      x^(k*(height s+1-zs.length)) = (x-1)^n * (positiveElementary μ ν hk).eval x := by
  have h := eval_reversed μ ν hk zs he hl x hx
  dsimp only at h ⊢
  have hx' : (0 : ℤ) < x := by omega
  have hc := nonneg_of_mul_nonneg_left (h.symm ▸ Int.natCast_nonneg _)
    (pow_pos hx' (k*(height (partitionRows μ)+1-zs.length)))
  have ht := congrArg Int.toNat h
  rw [Int.toNat_mul hc (pow_pos hx' _).le, Int.toNat_pow_of_nonneg hx'.le] at ht
  simpa only [Int.toNat_natCast] using ht

/-- Evaluate at the smaller point for a bound, without using the packed digits. -/
theorem column_two_le (y : ℤ) (w z : ℕ) :
    atParameters (2 : ℤ) y (column w z) ≤ (w : ℤ) * (128 * 2^w) := by
  rw [column_eval]
  calc
    _ ≤ ∑ _i ∈ range w, (128 : ℤ) * 2^w := by
      refine sum_le_sum fun i hi => ?_
      have hb := signedByte_abs w z i
      exact mul_le_mul (show signedByte w z i ≤ 128 by omega)
        (pow_le_pow_right₀ (by decide) (mem_range.mp hi).le)
        (by positivity) (by decide)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem series_two_le (k w : ℕ) (zs : Code) :
    atParameters (2 : ℤ) ((2 : ℤ)^k) (series w zs) ≤
      (zs.length : ℤ) * ((2 : ℤ)^k)^zs.length * (w * (128 * 2^w)) := by
  induction zs with
  | nil => simp [series]
  | cons z zs ih =>
    rw [series_cons, List.length_cons, Nat.cast_succ]
    have h := column_two_le ((2 : ℤ)^k) w z
    have hp : (1 : ℤ) ≤ ((2 : ℤ)^k)^(zs.length+1) :=
      one_le_pow₀ (one_le_pow₀ (by decide))
    have ha := h.trans (le_mul_of_one_le_left (by positivity) hp)
    refine (add_le_add ha (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq ?_
    rw [pow_succ]
    ring

theorem series_two_nat (k w : ℕ) (zs : Code) :
    (atParameters (2 : ℤ) ((2 : ℤ)^k) (series w zs)).toNat ≤
      zs.length * ((2 : ℕ)^k)^zs.length * (w * (128 * 2^w)) := by
  apply Int.toNat_le.mpr
  push_cast
  exact series_two_le k w zs

theorem pow_le_bit {f e i : ℕ} (hf : f = 2^e) (hi : i ≤ e) : 2^i ≤ f := by
  rw [hf]
  exact Nat.pow_le_pow_right (by decide) hi

/-- The dimension checks provide enough data bits even with the crude
uniform estimate that bounds every signed byte by 128. -/
theorem budget_lt_flag {w h l k : ℕ} (hw : 8*w+8 ≤ 512) (hl : l ≤ h+1)
    (hb : 5*h+w+32 ≤ 511) (hh : h ≤ 100) (hk : k ≤ 5) :
    l * ((2 : ℕ)^k)^l * (w * (128 * 2^w)) * 2^(k*(h+1-l)) < flag := by
  have hc : l * w * 128 < 2^27 := by
    have h₁ : l ≤ 101 := by omega
    have h₂ : w ≤ 63 := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)).trans_lt (by decide)
  have he : k*l + k*(h+1-l) = k*(h+1) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hl]
  have hd := Nat.mul_le_mul_right (h+1) hk
  calc
    _ = l * w * 128 * 2^(k*(h+1)+w) := by
      rw [← he, pow_add, pow_add, ← pow_mul]
      ac_rfl
    _ < 2^27 * 2^(k*(h+1)+w) := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ ≤ flag := by
      rw [← pow_add]
      have he' : 27 + (k*(h+1)+w) ≤ 511 := by omega
      exact pow_le_bit flag_eq he'

theorem eval_two_lt_flag (μ ν : Nat.Partition n) (hk : 1 ≤ k) (hk' : k ≤ 5)
    (zs : Code) (he : series (width (partitionRows μ)) zs = elementaryPolynomial μ ν)
    (hw : 8*width (partitionRows μ)+8 ≤ 512) (hl : zs.length ≤ height (partitionRows μ)+1)
    (hb : 5*height (partitionRows μ)+width (partitionRows μ)+32 ≤ 511)
    (hh : height (partitionRows μ) ≤ 100) :
    (positiveElementary μ ν hk).eval 2 < flag := by
  have h := eval_reversed_nat μ ν hk zs he hl 2 (by decide)
  dsimp only at h
  rw [show (2:ℕ)-1 = 1 from rfl, one_pow, one_mul, Nat.cast_ofNat] at h
  have hs := series_two_nat k (width (partitionRows μ)) zs.reverse
  rw [List.length_reverse] at hs
  rw [← h]
  exact (Nat.mul_le_mul_right _ hs).trans_lt (budget_lt_flag hw hl hb hh hk')

theorem atBits_eval (r b k : ℕ) (hr : r = 2^b) :
    atParameters (r : ℤ) ((r : ℤ)^k) = atBits b (b*k) := by
  rw [hr]
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [atParameters, atBits]
  · simp [atParameters, atBits, pow_mul]

theorem shift_nested {r b : ℕ} (hr : r = 2^b) (k m : ℕ) :
    1 <<< (b*k*m) = r^(k*m) := by
  rw [Nat.mul_assoc, shift_power hr]

/-- The computed quotient is exact in the natural numbers. -/
theorem eval_radix (μ ν : Nat.Partition n) (hk : 1 ≤ k) (zs : Code)
    (he : series (width (partitionRows μ)) zs = elementaryPolynomial μ ν)
    (hw : 8*width (partitionRows μ)+8 ≤ 512) (hl : zs.length ≤ height (partitionRows μ)+1) :
    let s := partitionRows μ
    (horner 512 (width s) (512*k) zs.reverse).toNat *
        (1 <<< (512*k*(height s+1-zs.length))) / (radix-1)^n =
      (positiveElementary μ ν hk).eval radix := by
  dsimp only
  have hr : 1 < radix := by decide
  rw [← atBits_horner _ _ _ _ hw, ← atBits_eval _ _ k radix_eq,
    shift_nested radix_eq, eval_reversed_nat μ ν hk zs he hl radix hr,
    Nat.mul_div_cancel_left _ (pow_pos (Nat.sub_pos_of_lt hr) _)]

/-- The Boolean test, applied to the true integral polynomial, proves
unimodality at every exponent in the prescribed range. -/
theorem checkRising_sound (μ ν : Nat.Partition n) (hk : 1 ≤ k) (hk' : k ≤ 5)
    (zs : Code) (he : series (width (partitionRows μ)) zs = elementaryPolynomial μ ν)
    (hc : checkRising n (partitionRows μ) zs = true) : Unimodal (positiveElementary μ ν hk) := by
  simp only [checkRising, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hw, hl⟩, hb⟩, hh⟩, ha⟩ := hc
  refine unimodal_of_rising μ ν hk (eval_two_lt_flag μ ν hk hk' zs he hw hl hb hh) ?_
  have hr := ha k (by simp; omega)
  rw [span_rows, eval_radix μ ν hk zs he hw hl] at hr
  exact hr

end LeanSF.HKOYEPositivity.Certificate.Spectrum
