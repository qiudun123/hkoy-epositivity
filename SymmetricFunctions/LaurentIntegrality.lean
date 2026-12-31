module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Rat.Cast.Order

/-! # Integral quotients by powers of 1-X

If a rational Laurent polynomial multiplied by (1-X)^n is an integer
polynomial, the original Laurent polynomial has integral coefficients and
no negative powers. We use finite differences on the whole integer line.
-/

public section

namespace LeanSF.LaurentIntegrality

open LaurentPolynomial

/-- A rational Laurent polynomial supported on ℕ with integer coefficients. -/
@[expose] def IntegralPolynomial (f : LaurentPolynomial ℚ) : Prop :=
  (∀ i : ℤ, i < 0 → f.coeff i = 0) ∧ ∀ j : ℕ, ∃ z : ℤ, f.coeff j = (z : ℚ)

/-- Inclusion in the Laurent ring preserves all coefficients of natural degree. -/
theorem coeff_nat (p : Polynomial ℚ) (j : ℕ) :
    p.toLaurent.coeff (j : ℤ) = p.coeff j := by
  rw [coeff_toLaurent]
  exact (Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding (R := ℤ)).injective
    p.toFinsupp.coeff j).trans (Polynomial.toFinsupp_apply p j)

/-- Ordinary polynomials have no Laurent coefficients of negative degree. -/
theorem coeff_neg (p : Polynomial ℚ) (i : ℤ) (hi : i < 0) :
    p.toLaurent.coeff i = 0 := by
  apply Finsupp.notMem_support_iff.mp
  rw [support_coeff_toLaurent]
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  change (j : ℤ) = i at hj
  omega

/-- An embedded integer polynomial satisfies the coefficientwise condition. -/
theorem of_int (p : Polynomial ℤ) :
    IntegralPolynomial (p.map (Int.castRingHom ℚ)).toLaurent := by
  refine ⟨coeff_neg _, fun j => ⟨p.coeff j, ?_⟩⟩
  rw [coeff_nat, Polynomial.coeff_map]
  rfl

/-- Multiplication by a single Laurent monomial shifts coefficient indices. -/
theorem coeff_shift (f : LaurentPolynomial ℚ) (a i : ℤ) :
    (T a * f).coeff i = f.coeff (i - a) := by
  unfold T
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (i - a) (by intros; omega), one_mul]

/-- Scalar multiplication acts at each exponent independently. -/
theorem coeff_scalar (f : LaurentPolynomial ℚ) (x : ℚ) (i : ℤ) :
    (C x * f).coeff i = x * f.coeff i := by
  rw [← single_eq_C]
  exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff i (by intros; simp)

/-- Multiplication by 1-X takes the backwards difference. -/
theorem coeff_difference (f : LaurentPolynomial ℚ) (i : ℤ) :
    ((1 - T 1) * f).coeff i = f.coeff i - f.coeff (i - 1) := by
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_shift]

/-- A finite Laurent series with integral polynomial first difference
is itself an integral polynomial. -/
theorem of_difference (f : LaurentPolynomial ℚ)
    (h : IntegralPolynomial ((1 - T 1) * f)) : IntegralPolynomial f := by
  have neg : ∀ i : ℤ, i < 0 → f.coeff i = 0 := by
    intro i hi
    by_contra hn
    have hmem := Finsupp.mem_support_iff.mpr hn
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image f.coeff.support id ⟨i, hmem⟩
    have hji : j ≤ i := hmin i hmem
    have h0 : f.coeff (j - 1) = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hprev
      have : j ≤ j - 1 := hmin _ hprev
      omega
    have hd := h.1 j (by omega)
    rw [coeff_difference, h0, sub_zero] at hd
    exact Finsupp.mem_support_iff.mp hj hd
  refine ⟨neg, ?_⟩
  intro j
  induction j with
  | zero =>
    obtain ⟨z,hz⟩ := h.2 0
    rw [coeff_difference, neg ((↑(0 : ℕ) : ℤ) - 1) (by omega), sub_zero] at hz
    exact ⟨z,hz⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := h.2 (j + 1)
    rw [coeff_difference, show ((↑(j + 1 : ℕ) : ℤ) - 1) = j by omega, ha] at hb
    exact ⟨b + a, by rw [Int.cast_add, ← hb, sub_add_cancel]⟩

/-- Descent through any power of 1-X, including exponent zero. -/
theorem of_difference_pow (f : LaurentPolynomial ℚ) (n : ℕ)
    (h : IntegralPolynomial ((1 - T 1) ^ n * f)) : IntegralPolynomial f := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih (of_difference _ h)

/-- If every coefficient is nonnegative, integrality and the support bound
give an actual natural polynomial, with equality in the Laurent ring. -/
theorem exists_nat (f : LaurentPolynomial ℚ) (h : IntegralPolynomial f)
    (hpos : ∀ i : ℤ, 0 ≤ f.coeff i) :
    ∃ p : Polynomial ℕ, (p.map (Nat.castRingHom ℚ)).toLaurent = f := by
  let g : ℕ →₀ ℚ := Finsupp.comapDomain (fun j : ℕ => (j : ℤ)) f.coeff
    (Nat.cast_injective.injOn)
  let p : Polynomial ℕ :=
    Polynomial.ofFinsupp (.ofCoeff (g.mapRange (fun x => x.num.toNat) (by simp)))
  have hp (j : ℕ) : p.coeff j = (f.coeff j).num.toNat := by
    unfold p
    rw [Polynomial.coeff_ofFinsupp]
    rfl
  refine ⟨p, LaurentPolynomial.ext fun i => ?_⟩
  by_cases hi : i < 0
  · rw [coeff_neg _ i hi, h.1 i hi]
  · lift i to ℕ using (by omega : 0 ≤ i)
    obtain ⟨z,hz⟩ := h.2 i
    have hn := hpos i
    rw [hz] at hn
    have hz0 : 0 ≤ z := by exact_mod_cast hn
    rw [coeff_nat, Polynomial.coeff_map, hp, hz, Rat.num_intCast]
    change (((z.toNat : ℕ) : ℚ)) = z
    rw [
      ← Int.cast_natCast, Int.toNat_of_nonneg hz0]

end LeanSF.LaurentIntegrality
