module

public import Papers.HKOYEPositivity.ConcludingReciprocity
import Mathlib.Algebra.Polynomial.Inductions

/-! # A single integer test for all adjacent comparisons up to the center

Each coefficient has 511 data bits and one reserved bit. Adding a bias
before subtracting the predecessor polynomial prevents borrowing. The
reserved bit records exactly which differences are nonnegative. Evaluation
at two bounds the coefficients independently of the radix computation.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

open Polynomial

/-- The high bit of a digit. -/
def flag : ℕ := 1 <<< 511

/-- One more bit than the space reserved for the data. -/
def radix : ℕ := 1 <<< 512

/-- Set all high bits in the first m digits. -/
def mask : ℕ → ℕ
  | 0 => 0
  | m+1 => radix * mask m + flag

/-- Check the successive comparisons through the middle of a symmetric list. -/
def rising (x d : ℕ) : Bool :=
  let m := d/2+1
  let a := mask m
  ((a + x - (x * radix) % (1 <<< (512*m))) &&& a == a)

/-- A peak with weak increase to its left and weak decrease to its right.
The polynomial is read on all natural indices with trailing zeros. -/
def Unimodal (p : Polynomial ℕ) : Prop :=
  ∃ c : ℕ, (∀ j : ℕ, j < c → p.coeff j ≤ p.coeff (j+1)) ∧
    ∀ j : ℕ, c ≤ j → p.coeff (j+1) ≤ p.coeff j

theorem shift_pow {n m : ℕ} (hn : n = 1 <<< m) : n = 2^m :=
  hn.trans (Nat.one_shiftLeft m)

theorem radix_eq : radix = 2^512 := shift_pow (n := radix) (m := 512) rfl

theorem flag_eq : flag = 2^511 := shift_pow (n := flag) (m := 511) rfl

theorem radix_double : radix = flag + flag := by decide

theorem flag_lt : flag < radix := by decide

theorem radix_pos : 0 < radix := by decide

/-- Splitting at the constant coefficient agrees with Euclidean digits. -/
theorem eval_split (p : Polynomial ℕ) (x : ℕ) :
    p.eval x = x * p.divX.eval x + p.coeff 0 := by
  have he := congrArg (Polynomial.eval x) (X_mul_divX_add p)
  rw [eval_add, eval_mul, eval_X, eval_C] at he
  exact he.symm

/-- Each coefficient is at most the value at two. -/
theorem coeff_le_eval_two (p : Polynomial ℕ) (i : ℕ) :
    p.coeff i ≤ p.eval 2 := by
  induction i generalizing p with
  | zero => rw [eval_split p 2]; omega
  | succ i ih =>
    have hi := ih p.divX
    rw [coeff_divX] at hi
    rw [eval_split p 2]
    omega

/-- Truncate the evaluation to m base-radix digits. -/
def low (p : Polynomial ℕ) (m : ℕ) : ℕ := p.eval radix % radix^m

theorem low_succ (p : Polynomial ℕ) (m : ℕ) (hp : p.coeff 0 < flag) :
    low p (m+1) = radix * low p.divX m + p.coeff 0 := by
  have h0 : p.coeff 0 < radix := hp.trans flag_lt
  have hr := Nat.mod_lt (p.divX.eval radix) (pow_pos radix_pos m)
  have hm : radix * (p.divX.eval radix % radix^m) + p.coeff 0 < radix * radix^m := by
    calc
      _ < radix * (p.divX.eval radix % radix^m) + radix := Nat.add_lt_add_left h0 _
      _ = radix * (p.divX.eval radix % radix^m + 1) := by rw [Nat.mul_succ]
      _ ≤ radix * radix^m := Nat.mul_le_mul_left _ hr
  unfold low
  rw [eval_split p radix, pow_succ']
  conv_lhs =>
    arg 1
    rw [← Nat.mod_add_div (p.divX.eval radix) (radix^m), Nat.mul_add,
      ← Nat.mul_assoc, Nat.add_right_comm]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

theorem low_le_mask (p : Polynomial ℕ) (m : ℕ) (hp : ∀ j : ℕ, p.coeff j < flag) :
    low p m ≤ mask m := by
  induction m generalizing p with
  | zero => simp [low, mask, Nat.mod_one]
  | succ m ih =>
    rw [low_succ p m (hp 0), mask]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih p.divX fun j => by
      rw [coeff_divX]; exact hp _)) (hp 0).le

theorem shift_div {n m : ℕ} (h : n = 2^m) (x : ℕ) : x >>> m = x / n := by
  rw [Nat.shiftRight_eq_div_pow, h]

theorem test_low {u v b i j : ℕ} (hij : i < j) (hb : b < 2^j) (hf : 2^i < 2^j)
    (h : (2^j*u + b) &&& (2^j*v + 2^i) = 2^j*v + 2^i) : 2^i ≤ b := by
  have he := congrArg (fun z : ℕ => z.testBit i) h
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hf, ite_eq_left hij, ite_eq_left hij] at he
  by_contra! hl
  rw [Nat.testBit_two_pow_self, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hl] at he
  exact Bool.false_ne_true he

/-- Extract the comparison at the low digit and retain all higher tests. -/
theorem test_step {u v b : ℕ} (hb : b < radix)
    (h : (radix*u + b) &&& (radix*v + flag) = radix*v + flag) :
    flag ≤ b ∧ u &&& v = v := by
  constructor
  · have hf := flag_lt
    rw [radix_eq] at h hb hf
    rw [flag_eq] at h hf ⊢
    exact @test_low u v b 511 512 (Nat.lt_succ_self 511) hb hf h
  · have he := congrArg (fun z : ℕ => z >>> 512) h
    rw [Nat.shiftRight_and_distrib, shift_div radix_eq, shift_div radix_eq,
      Nat.mul_add_div radix_pos, Nat.mul_add_div radix_pos,
      Nat.div_eq_of_lt hb, Nat.div_eq_of_lt flag_lt, Nat.add_zero, Nat.add_zero] at he
    exact he

/-- Split the biased subtraction into the low digit and a smaller test.
Both the bias and the bound on the subtrahend are essential. -/
theorem subtract_step (p q : Polynomial ℕ) (m : ℕ) (hq : ∀ j : ℕ, q.coeff j < flag) :
    mask (m+1) + p.eval radix - low q (m+1) =
      radix * (mask m + p.divX.eval radix - low q.divX m) +
        (flag + p.coeff 0 - q.coeff 0) := by
  have hm := Nat.mul_le_mul_left radix (low_le_mask q.divX m fun j => by
    rw [coeff_divX]; exact hq _)
  have hv := hq 0
  rw [mask, eval_split p radix, low_succ q m hv, Nat.mul_sub, Nat.mul_add]
  omega

/-- All digits up to m are compared independently. -/
theorem comparisons (p q : Polynomial ℕ) (m : ℕ) (hp : ∀ j : ℕ, p.coeff j < flag)
    (hq : ∀ j : ℕ, q.coeff j < flag)
    (hr : (mask m + p.eval radix - low q m) &&& mask m = mask m) :
    ∀ j : ℕ, j < m → q.coeff j ≤ p.coeff j := by
  induction m generalizing p q with
  | zero => intro j hj; omega
  | succ m ih =>
    have h0 := hp 0
    have h1 := hq 0
    have hb : flag + p.coeff 0 - q.coeff 0 < radix := by rw [radix_double]; omega
    rw [subtract_step p q m hq, mask] at hr
    obtain ⟨hb0, hr'⟩ := test_step hb hr
    rintro (_ | j) hj
    · omega
    · have h := ih p.divX q.divX (fun i => by rw [coeff_divX]; exact hp _)
        (fun i => by rw [coeff_divX]; exact hq _) hr' j (by omega)
      rwa [coeff_divX, coeff_divX] at h

theorem shift_power {n h : ℕ} (hn : n = 2^h) (m : ℕ) :
    1 <<< (h*m) = n^m := by
  rw [Nat.one_shiftLeft, hn, pow_mul]

/-- Successful integer detection proves the comparison at every adjacent
pair on the left half. The predecessor polynomial is the shift by X. -/
theorem rising_sound (p : Polynomial ℕ) (d : ℕ) (hp : p.eval 2 < flag)
    (hr : rising (p.eval radix) d = true) (j : ℕ) (hj : j < d/2) :
    p.coeff j ≤ p.coeff (j+1) := by
  have hpc (i : ℕ) : p.coeff i < flag := (coeff_le_eval_two p i).trans_lt hp
  have hq (i : ℕ) : (p*X).coeff i < flag := by
    cases i with
    | zero => rw [coeff_mul_X_zero]; exact (Nat.zero_le _).trans_lt hp
    | succ i => rw [coeff_mul_X]; exact hpc _
  have h := comparisons p (p*X) (d/2+1) hpc hq
  have hl : (mask (d/2+1) + p.eval radix - low (p*X) (d/2+1)) &&& mask (d/2+1) =
      mask (d/2+1) := by
    rw [low, eval_mul, eval_X, ← shift_power radix_eq]
    exact beq_iff_eq.mp hr
  have he := h hl (j+1) (by omega)
  rwa [coeff_mul_X] at he

/-- For the actual polynomial of the normalized elementary coordinate,
the inversion theorem supplies the entire decreasing half, including the
central equality for an odd span and the infinite zero tail. -/
theorem unimodal_of_rising {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (hp : (positiveElementary μ ν hk).eval 2 < flag)
    (hr : rising ((positiveElementary μ ν hk).eval radix) (reciprocitySpan μ k) = true) :
    Unimodal (positiveElementary μ ν hk) := by
  let d := reciprocitySpan μ k
  have hle := rising_sound _ d hp hr
  refine ⟨d/2, hle, ?_⟩
  intro j hj
  by_cases hjd : j < d
  · have he := positiveElementary_reciprocal μ ν hk (j+1) hjd
    by_cases hi : d - (j+1) < d/2
    · have hl := hle (d-(j+1)) hi
      rw [show d-(j+1)+1 = d-j by omega] at hl
      rw [he, positiveElementary_reciprocal μ ν hk j hjd.le]
      exact hl
    · rw [he, show reciprocitySpan μ k - (j+1) = j by change d-(j+1) = j; omega]
  · rw [positiveElementary_zero_above μ ν hk (j+1) (by change d < j+1; omega)]
    exact Nat.zero_le _

end LeanSF.HKOYEPositivity.Certificate.Spectrum
