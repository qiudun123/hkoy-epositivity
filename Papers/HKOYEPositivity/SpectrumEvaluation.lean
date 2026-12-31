module

public import Papers.HKOYEPositivity.SpectrumBytes

/-! # Elementary coordinates and their evaluations

The expression in the two polynomial variables is the definition of a
candidate entry. Its integer evaluation uses a separate Horner scheme.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum


open IntegerPolynomialKronecker Finset

/-- Decoded column, as a polynomial independent of t. -/
noncomputable def column (w z : ℕ) : Poly :=
  ∑ i ∈ range w, Polynomial.monomial 0 (Polynomial.monomial i (signedByte w z i))

/-- An ordinary polynomial in q and t. -/
noncomputable def series (w : ℕ) : Code → Poly
  | [] => 0
  | z :: zs => column w z + Polynomial.X * series w zs

/-- Evaluate at q = 2^b and t = 2^u. -/
def horner (b w u : ℕ) : Code → ℤ
  | [] => 0
  | z :: zs => expand b w z + (↑((1 : ℕ) <<< u) : ℤ) * horner b w u zs

/-- Byte count allocated for a q-column in the elementary expansion. -/
def width (μ : Shape) : ℕ := ((hookExponents μ).map Prod.fst).sum + 1

/-- Sum of the inclusive legs, used to clear negative powers of q. -/
def height (μ : Shape) : ℕ := ((hookExponents μ).map Prod.snd).sum

/-- List version of the reciprocity span. -/
def span (μ : Shape) (k : ℕ) : ℕ :=
  ((hookExponents μ).map fun v => k * v.2 + v.1 - 1).sum

theorem signedByte_abs (w z i : ℕ) : (signedByte w z i).natAbs ≤ 128 := by
  have hi := byte_lt (truncateWord w z) i
  unfold signedByte
  omega

theorem column_bound (w z : ℕ) : Bounded (column w z) w (w * 128) := by
  have h := Bounded.sum (range w)
    (fun i => Polynomial.monomial 0 (Polynomial.monomial i (signedByte w z i)))
    (fun _ => 128) (d := w) (fun i hi =>
      (Bounded.monomial i 0 _).mono (mem_range.mp hi).le (signedByte_abs w z i))
  simpa [column] using h

theorem column_transpose (w z : ℕ) : Bounded (exchange (column w z)) 0 (w * 128) := by
  have h := Bounded.sum (range w)
    (fun i => Polynomial.monomial i (Polynomial.monomial 0 (signedByte w z i)))
    (fun _ => 128) (d := 0) (fun i _ =>
      (Bounded.monomial 0 i _).mono le_rfl (signedByte_abs w z i))
  simp only [column, map_sum, exchange_monomial]
  simpa using h

theorem atBits_column (b w u z : ℕ) (hb : 8*w+8 ≤ b) :
    atBits b u (column w z) = expand b w z := by
  rw [expand_eq _ _ _ hb, column, map_sum]
  simp only [atBits_monomial, mul_zero, add_zero, Nat.shiftLeft_eq, one_mul, Nat.cast_pow,
    Nat.cast_ofNat]

theorem atBits_horner (b w u : ℕ) (zs : Code) (hb : 8*w+8 ≤ b) :
    atBits b u (series w zs) = horner b w u zs := by
  induction zs with
  | nil => simp [series, horner]
  | cons z zs ih =>
    rw [series, map_add, atBits_column _ _ _ _ hb, map_mul, ih, horner]
    simp [atBits, Nat.shiftLeft_eq]

theorem atBits_exchange (b u : ℕ) (p : Poly) :
    atBits b u (exchange p) = atBits u b p := by
  have h : (atBits b u).comp exchange = atBits u b := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact Subsingleton.elim _ _
      · simp [atBits, exchange]
    · simp [atBits, exchange]
  exact DFunLike.congr_fun h p

theorem variable_bound : Bounded Polynomial.X 0 1 := by
  simpa [← Polynomial.C_mul_X_pow_eq_monomial] using Bounded.monomial 0 1 1

theorem variable_transpose : Bounded (exchange Polynomial.X) 1 1 := by
  simpa [exchange, ← Polynomial.C_mul_X_pow_eq_monomial] using Bounded.monomial 1 0 1

theorem series_bound (w : ℕ) (zs : Code) :
    Bounded (series w zs) w (zs.length * (w*128)) := by
  induction zs with
  | nil => simpa [series] using Bounded.zero.mono (Nat.zero_le w) le_rfl
  | cons z zs ih =>
    simpa [series, Nat.succ_mul, Nat.add_comm] using
      (column_bound w z).add (variable_bound.mul ih)

theorem series_transpose (w : ℕ) (zs : Code) :
    Bounded (exchange (series w zs)) zs.length (zs.length * (w*128)) := by
  induction zs with
  | nil => simpa [series] using Bounded.zero
  | cons z zs ih =>
    simpa [series, Nat.succ_mul, Nat.add_comm] using
      (column_transpose w z).add (variable_transpose.mul ih)

end LeanSF.HKOYEPositivity.Certificate.Spectrum
