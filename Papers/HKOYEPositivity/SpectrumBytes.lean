module

public import Papers.HKOYEPositivity.CertificateShape

/-! # Parallel re-encoding of balanced bytes

One integer holds a column of coefficients shifted up by 128. To insert gaps
between its bytes, multiply by a geometric sum whose copies do not
overlap, then keep the desired diagonal of bytes with a mask.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum


open Finset

/-- Geometric sum with w terms and ratio 2^b. -/
def ones (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => (ones b w <<< b) + 1

/-- Place the first w values in a word with b bits per digit. -/
def pack (b w : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range w, f i * 2^(b*i)

/-- The byte starting at bit 8i. -/
def byte (v i : ℕ) : ℕ := v / 2^(8*i) % 256

theorem byte_lt (v i : ℕ) : byte v i < 256 := Nat.mod_lt _ (by decide)

theorem pack_succ (b w : ℕ) (f : ℕ → ℕ) :
    pack b (w+1) f = 2^b * pack b w (fun i => f (i+1)) + f 0 := by
  rw [pack, sum_range_succ', pack, Finset.mul_sum, Nat.mul_zero, pow_zero, mul_one]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.mul_succ, pow_add]; ac_rfl

theorem ones_pack (b w c : ℕ) :
    c * ones b w = pack b w (fun _ => c) := by
  induction w with
  | zero => simp [pack, ones]
  | succ w ih =>
    rw [ones, Nat.shiftLeft_eq, Nat.mul_add, ← Nat.mul_assoc, ih, Nat.mul_one, pack_succ]
    rw [Nat.mul_comm]

theorem pack_bit (b w : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 2^b)
    (i j : ℕ) (hj : j < b) :
    (pack b w f).testBit (b*i+j) = if i < w then (f i).testBit j else false := by
  induction w generalizing i f with
  | zero => simp [pack]
  | succ w ih =>
    rw [pack_succ, Nat.testBit_two_pow_mul_add _ (hf _)]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [Nat.mul_succ, ite_eq_right (by omega), show b*i+b+j-b=b*i+j by omega,
        ih _ (fun _ => hf _) i]
      simp

theorem byte_bit (v i j : ℕ) (hj : j < 8) :
    (byte v i).testBit j = v.testBit (8*i+j) := by
  change (v / 2^(8*i) % 2^8).testBit j = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm j]
  simp [hj]

/-- Copying the input at spacing b−8 puts byte i of copy i at bit bi. -/
theorem expand_bytes (b w v : ℕ) (hb : 8*w+8 ≤ b) (hv : v < 2^(8*w)) :
    ((v * ones (b-8) w) &&& (255 * ones b w)) = pack b w (byte v) := by
  by_cases hw : w = 0
  · subst w
    simp [pack, ones]
  have hb' : 0 < b := by omega
  have hv' : v < 2^(b-8) := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : 2^8 ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
  rw [ones_pack, ones_pack]
  apply Nat.eq_of_testBit_eq
  intro a
  let i := a / b
  let j := a % b
  have hj : j < b := Nat.mod_lt a hb'
  have ha : a = b*i + j := (Nat.div_add_mod _ _).symm
  rw [ha, Nat.testBit_and, pack_bit _ _ _ (fun _ => by omega) i j hj,
    pack_bit _ _ _ (fun r => (byte_lt v r).trans_le hc) i j hj]
  by_cases hi : i < w
  · rw [ite_eq_left hi, ite_eq_left hi]
    change (_ && (2^8-1 : ℕ).testBit j) = _
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hj' : j < 8
    · have he : b*i+j = (b-8)*i+(8*i+j) := by
        rw [Nat.sub_mul, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.mul_le_mul_right i (show 8 ≤ b by omega))]
      rw [byte_bit _ _ _ hj', he, pack_bit _ _ _ (fun _ => hv') i (8*i+j) (by omega),
        ite_eq_left hi]
      simp [hj']
    · rw [Nat.testBit_lt_two_pow (show byte v i < 2^j from
        (byte_lt v i).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 8 ≤ j)))]
      simp [hj']
  · simp [hi]

/-- A code is a list of t-coefficients in ascending order, each stored in bytes. -/
abbrev Code := List ℕ

/-- Width truncation is part of the decoding function. -/
def truncateWord (w z : ℕ) : ℕ := z % (1 <<< (8*w))

/-- Read byte i as an integer in the interval from −128 to 127. -/
def signedByte (w z i : ℕ) : ℤ := (byte (truncateWord w z) i : ℤ) - 128

/-- Evaluate a column by spreading the bytes, then removing the uniform offset. -/
def expand (b w z : ℕ) : ℤ :=
  let v := truncateWord w z
  let x := (v * ones (b-8) w) &&& (255 * ones b w)
  (x : ℤ) - (128 * ones b w : ℕ)

theorem expand_eq (b w z : ℕ) (hb : 8*w+8 ≤ b) :
    expand b w z = ∑ i ∈ range w, signedByte w z i * (2 : ℤ)^(b*i) := by
  have hv : truncateWord w z < 2^(8*w) := by
    rw [truncateWord, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_lt _ (by positivity)
  unfold expand
  dsimp only
  rw [expand_bytes _ _ _ hb hv]
  simp only [ones_pack, pack, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← Finset.sum_sub_distrib, signedByte, sub_mul]

end LeanSF.HKOYEPositivity.Certificate.Spectrum
