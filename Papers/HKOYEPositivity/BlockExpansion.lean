module

public import Papers.HKOYEPositivity.Blocks

/-! # From a positive block expansion to an ordinary natural polynomial

The input is an integer polynomial in two indeterminates. Only its
expansion takes place in the larger Laurent ring. After specialization
we descend through (1-q)^n and recover a witness in ℕ[q].
-/

public section

namespace LeanSF.HKOYEPositivity

open LaurentPolynomial LaurentIntegrality

/-- Embed ℤ[q] in the rational Laurent ring without changing exponents. -/
@[expose] noncomputable def intLaurent : Polynomial ℤ →+* LaurentPolynomial ℚ :=
  Polynomial.toLaurent.comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- Extend coefficients of the polynomial in t to allow Laurent powers of q. -/
@[expose] noncomputable def extendCoeffs : Polynomial (Polynomial ℤ) →+* Bivariate :=
  Polynomial.mapRingHom intLaurent

/-- Specialization can be performed over the integers before extending scalars. -/
theorem specialize_extendCoeffs (p : Polynomial (Polynomial ℤ)) (k : ℕ) :
    specialize k (extendCoeffs p) = intLaurent (p.eval (Polynomial.X ^ k)) := by
  have h : T (k : ℤ) = intLaurent (Polynomial.X ^ k) := by
    simp [intLaurent, Polynomial.toLaurent_X_pow]
  change (p.map intLaurent).eval (T (k : ℤ)) = _
  rw [Polynomial.eval_map, h, Polynomial.eval₂_at_apply]

/-- Natural coefficients are nonnegative at every Laurent index. -/
theorem natLaurent_nonneg (p : Polynomial ℕ) (i : ℤ) :
    0 ≤ (natLaurent p).coeff i := by
  change 0 ≤ (p.map (Nat.castRingHom ℚ)).toLaurent.coeff i
  by_cases hi : i < 0
  · rw [coeff_neg _ _ hi]
  · lift i to ℕ using (by omega : 0 ≤ i)
    rw [coeff_nat, Polynomial.coeff_map]
    exact Nat.cast_nonneg _

/-- All shifted coefficients of a single quotient are nonnegative. -/
theorem BlockTerm.quotient_nonneg {n : ℕ} (s : BlockTerm n) (k : ℕ) (i : ℤ) :
    0 ≤ (s.quotient k).coeff i := by
  rw [BlockTerm.quotient, mul_assoc, coeff_scalar, coeff_shift]
  exact mul_nonneg s.weight_pos.le (natLaurent_nonneg _ _)

/-- Specializing an expansion gives a Laurent quotient of finite support
with nonnegative rational coefficients. -/
theorem HasBlockExpansion.specialize_eq {n : ℕ} {E : Bivariate}
    (h : HasBlockExpansion n E) (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : LaurentPolynomial ℚ, specialize k E = (1 - T 1) ^ n * f ∧
      ∀ i : ℤ, 0 ≤ f.coeff i := by
  obtain ⟨terms, rfl⟩ := h
  induction terms with
  | nil => exact ⟨0, by simp, fun i => le_refl 0⟩
  | cons s tail ih =>
    obtain ⟨g, hg, hpos⟩ := ih
    refine ⟨s.quotient k + g, ?_, fun i => ?_⟩
    · rw [List.map_cons, List.sum_cons, map_add, s.specialize_eq k hk, hg, mul_add]
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact add_nonneg (s.quotient_nonneg k i) (hpos i)

/-- The earlier draft's block criterion for an integer numerator. This is a divisibility
identity of polynomials, so it also specifies the removable value at q=1. -/
theorem blockExpansion_positive {n : ℕ} (p : Polynomial (Polynomial ℤ))
    (h : HasBlockExpansion n (extendCoeffs p)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : Polynomial ℕ, p.eval (Polynomial.X ^ k) =
      (1 - Polynomial.X) ^ n * w.map (Nat.castRingHom ℤ) := by
  obtain ⟨f, hf, hpos⟩ := h.specialize_eq k hk
  rw [specialize_extendCoeffs] at hf
  have hint : IntegralPolynomial ((1 - T 1) ^ n * f) := by
    rw [← hf]
    exact of_int _
  obtain ⟨w, hw⟩ := exists_nat f (of_difference_pow f n hint) hpos
  have hinj : Function.Injective intLaurent :=
    Polynomial.toLaurent_injective.comp (Polynomial.map_injective _ (Int.cast_injective (α := ℚ)))
  refine ⟨w, hinj ?_⟩
  have hx : intLaurent Polynomial.X = T 1 := by simp [intLaurent]
  have hw' : intLaurent (w.map (Nat.castRingHom ℤ)) = f := by
    change ((w.map (Nat.castRingHom ℤ)).map (Int.castRingHom ℚ)).toLaurent = f
    rw [Polynomial.map_map, ← hw]
    congr 2
  rw [map_mul, map_pow, map_sub, map_one, hx, hw', hf]

end LeanSF.HKOYEPositivity
