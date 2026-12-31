module

public import Papers.HKOYEPositivity.SpectrumEvaluation
public import Papers.HKOYEPositivity.ElementaryCharacter

/-! # Integer tests of the power-product identities

Each table row is evaluated against the integer Hall weights of the
elementary basis. Degree and coefficient bounds are checked before lifting
a numerical identity to the polynomial ring.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum


open IntegerPolynomialKronecker Finset

/-- A row of signed coefficients paired against an integer vector. -/
noncomputable def pairing (w : ℕ) (zs : List Code) (cs : List ℤ) : Poly :=
  (List.zipWith (fun z c => constant c * series w z) zs cs).sum

/-- An integer dot product at the indicated parameter values. -/
def dot (b w u : ℕ) : List Code → List ℤ → ℤ
  | z::zs, c::cs => c * horner b w u z + dot b w u zs cs
  | _, _ => 0

/-- Product over the parts of a cycle type, at a power of two. -/
def pw (b : ℕ) : Shape → ℤ
  | [] => 1
  | i::is => (1 - (((1 : ℕ) <<< (i*b)) : ℤ)) * pw b is

/-- Total absolute weight in one vector. -/
def cost (cs : List ℤ) : ℕ := (cs.map Int.natAbs).sum

theorem constant_bound (c : ℤ) : Bounded (constant c) 0 c.natAbs := by
  rw [← atom_constant]
  exact (Expr.atom c 0 0).forward

theorem exchange_constant (c : ℤ) : exchange (constant c) = constant c := by
  simp [constant, exchange]

theorem atBits_constant (b u : ℕ) (c : ℤ) : atBits b u (constant c) = c := by
  simp [atBits, constant]

theorem pairing_bound (w h : ℕ) (zs : List Code) (cs : List ℤ)
    (hl : ∀ z ∈ zs, z.length ≤ h) :
    Bounded (pairing w zs cs) w (cost cs * (h * (w*128))) ∧
    Bounded (exchange (pairing w zs cs)) h (cost cs * (h * (w*128))) := by
  induction zs generalizing cs with
  | nil =>
    simp only [pairing, List.zipWith_nil_left, List.sum_nil, map_zero]
    exact ⟨Bounded.zero.mono (Nat.zero_le _) (Nat.zero_le _),
      Bounded.zero.mono (Nat.zero_le _) (Nat.zero_le _)⟩
  | cons z zs ih =>
    cases cs with
    | nil =>
      simp only [pairing, List.zipWith_nil_right, List.sum_nil, map_zero]
      exact ⟨Bounded.zero.mono (Nat.zero_le _) (Nat.zero_le _),
        Bounded.zero.mono (Nat.zero_le _) (Nat.zero_le _)⟩
    | cons c cs =>
      obtain ⟨hp,hq⟩ := ih cs (fun v hv => hl v (List.mem_cons_of_mem _ hv))
      have hz := hl z List.mem_cons_self
      have hm := Nat.mul_le_mul_right (w*128) hz
      have hx := (constant_bound c).mul ((series_bound w z).mono le_rfl hm)
      have hy := (constant_bound c).mul ((series_transpose w z).mono hz hm)
      change Bounded (constant c * series w z + pairing w zs cs) _ _ ∧
        Bounded (exchange (constant c * series w z + pairing w zs cs)) _ _
      rw [map_add, map_mul, exchange_constant]
      simpa [cost, add_mul] using And.intro (hx.add hp) (hy.add hq)

theorem atBits_pairing (b w u : ℕ) (zs : List Code) (cs : List ℤ) (hb : 8*w+8 ≤ b) :
    atBits b u (pairing w zs cs) = dot b w u zs cs := by
  induction zs generalizing cs with
  | nil => simp [pairing, dot]
  | cons z zs ih =>
    cases cs with
    | nil => simp [pairing, dot]
    | cons c cs =>
      change atBits b u (constant c * series w z + pairing w zs cs) = _
      rw [map_add, map_mul, atBits_constant, atBits_horner _ _ _ _ hb, ih, dot]

theorem pw_value (b u : ℕ) (ρ : Shape) : atBits b u (powerFactors ρ) = pw b ρ := by
  induction ρ with
  | nil => simp [pw, powerFactors]
  | cons i ρ ih =>
    change atBits b u ((1 - Polynomial.C (Polynomial.X ^ i)) * powerFactors ρ) = _
    rw [map_mul, ih, map_sub, map_one, pw]
    simp only [atBits, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_pow, Polynomial.eval_X, Nat.shiftLeft_eq, one_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.mul_comm i b, pow_mul]

theorem power_bound (ρ : Shape) :
    Bounded (powerFactors ρ) ρ.sum (2 ^ ρ.length) ∧
    Bounded (exchange (powerFactors ρ)) 0 (2 ^ ρ.length) := by
  induction ρ with
  | nil => simpa [powerFactors] using And.intro Bounded.one Bounded.one
  | cons i ρ ih =>
    change Bounded ((1 - Polynomial.C (Polynomial.X ^ i)) * powerFactors ρ) _ _ ∧
      Bounded (exchange ((1 - Polynomial.C (Polynomial.X ^ i)) * powerFactors ρ)) _ _
    rw [map_mul]
    have ha : Bounded (1 - Polynomial.C (Polynomial.X ^ i)) i 2 := by
      simpa [binomial, Expr.sub, Expr.atom, ← Polynomial.C_mul_X_pow_eq_monomial] using
        ((binomial i 0).forward)
    have hb : Bounded (exchange (1 - Polynomial.C (Polynomial.X ^ i))) 0 2 := by
      simpa [binomial, Expr.sub, Expr.atom, ← Polynomial.C_mul_X_pow_eq_monomial] using
        ((binomial i 0).reverse)
    simpa [pow_succ'] using And.intro (ha.mul ih.1) (hb.mul ih.2)

theorem sign_abs (n : ℕ) (ρ : Shape) : (powerSign n ρ).natAbs = 1 := by
  simp [powerSign]

/-- Bit spacing and stride are chosen from the row bounds. -/
def spacing (w : ℕ) : ℕ := max 96 (8*w+8)

/-- Test the cleared power-product relation for a row and its transpose.
The four numbers w, h, w', h' bound column widths and code lengths. -/
def checkPair (n w h w' h' : ℕ) (zs ys : List Code) (ρ : Shape) : Bool :=
  let b := spacing w
  let u := b * (max (n + w) h' + 1)
  let cs := weights n ρ
  let cap := 2^ρ.length * (cost cs * (h * (w*128))) +
    2^ρ.length * (cost cs * (h' * (w'*128)))
  decide (8*w'+8 ≤ u) && decide (cap < 1 <<< b) &&
  (pw b ρ * dot b w u zs cs ==
    powerSign n ρ * (pw u ρ * dot u w' b ys cs))

theorem checkPair_sound {n w h w' h' : ℕ} {zs ys : List Code} {ρ : Shape}
    (hl : ∀ z ∈ zs, z.length ≤ h) (hl' : ∀ z ∈ ys, z.length ≤ h')
    (hs : ρ.sum = n)
    (hc : checkPair n w h w' h' zs ys ρ = true) :
    powerFactors ρ * pairing w zs (weights n ρ) =
      constant (powerSign n ρ) * exchange (powerFactors ρ * pairing w' ys (weights n ρ)) := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  subst n
  obtain ⟨⟨hu,hb⟩,he⟩ := hc
  have ha := (power_bound ρ).1.mul (pairing_bound w h zs (weights ρ.sum ρ) hl).1
  have hd := (constant_bound (powerSign ρ.sum ρ)).mul
    ((power_bound ρ).2.mul (pairing_bound w' h' ys (weights ρ.sum ρ) hl').2)
  rw [sign_abs, one_mul, zero_add, zero_add, ← map_mul] at hd
  apply eq_of_encode_eq (b := (2 : ℤ)^spacing w) (stride := max (ρ.sum+w) h'+1)
    ha hd (Nat.lt_succ_self _)
  · rw [Int.natAbs_pow]
    rw [Nat.shiftLeft_eq, one_mul] at hb
    exact hb
  · rw [← atBits_eq, map_mul, pw_value, atBits_pairing (spacing w) w _ _ _ (le_max_right _ _),
      map_mul, atBits_constant, atBits_exchange, map_mul, pw_value,
      atBits_pairing _ _ _ _ _ hu]
    exact he

end LeanSF.HKOYEPositivity.Certificate.Spectrum
