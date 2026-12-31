module

public import SymmetricFunctions.MacdonaldIntegralRow
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Major index from finite principal specialization at reciprocal nodes -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Every reciprocal geometric denominator is nonzero. -/
theorem inverseGeometricDenominator_q_ne_zero (m : ℕ) :
    geometricCompleteDenominator RationalFunction q⁻¹ m ≠ 0 := by
  apply geometricCompleteDenominator_ne_zero
  intro k
  rw [inv_pow]
  exact sub_ne_zero.mpr (fun h => q_pow_ne_one k k.property (inv_eq_one.mp h.symm))

/-- One reciprocal progression factor with the corresponding forward
denominator reinstated. -/
theorem geometric_reciprocal_factor (a b : ℕ) :
    q^b * (1-q^a) * (1-q⁻¹^(b+a)) =
      (1-q⁻¹^a) * (1-q^(b+a)) := by
  have hq : q ≠ 0 := parameter_ne_zero 0
  have h (m : ℕ) : q^m * (1-q⁻¹^m) = q^m - 1 := by
    rw [inv_pow, mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hq)]
  apply mul_left_cancel₀ (pow_ne_zero a hq)
  rw [← mul_assoc, ← mul_assoc, ← pow_add, add_comm a b, mul_right_comm _ (1 - q^a),
    h, ← mul_assoc, h]
  ring

/-- Reversing an unrestricted weak-sequence generating function. The
premise is its standard finite q-binomial identity with denominators cleared. -/
theorem reciprocal_rectangle {n b : ℕ} {k : RationalFunction}
    (hk : k * geometricCompleteDenominator RationalFunction q⁻¹ n *
        geometricCompleteDenominator RationalFunction q⁻¹ b =
      geometricCompleteDenominator RationalFunction q⁻¹ (n+b)) :
    (q^b)^n * geometricCompleteDenominator RationalFunction q n * k =
      ∏ i ∈ Finset.range n, (1-q^(b+i+1)) := by
  have hh : k * geometricCompleteDenominator RationalFunction q⁻¹ n =
      ∏ i ∈ Finset.range n, (1-q⁻¹^(b+i+1)) := by
    apply mul_right_cancel₀ (inverseGeometricDenominator_q_ne_zero b)
    rw [hk, add_comm n b, geometricCompleteDenominator, Finset.prod_range_add, mul_comm]
    rfl
  apply mul_right_cancel₀ (inverseGeometricDenominator_q_ne_zero n)
  have hp : (q^b)^n = ∏ _i ∈ Finset.range n, q^b := by rw [Finset.prod_const, Finset.card_range]
  rw [mul_assoc, hh, hp, geometricCompleteDenominator, geometricCompleteDenominator,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [add_assoc, geometric_reciprocal_factor, mul_comm]

/-- The ordinary major index attached to an arbitrary set of descent positions.
The positions are stored from zero, so their labels are one greater. -/
def descentMajor {n : ℕ} (A : Finset (Fin (n-1))) : ℕ := ∑ i ∈ A, (i.val+1)

/-- The sum of the ordinary and complementary descent weights is n per descent. -/
theorem descentMajor_add_comajor {n : ℕ} (A : Finset (Fin (n-1))) :
    descentMajor (n := n) A + (∑ i ∈ A, (n-(i.val+1))) = A.card * n := by
  rw [descentMajor, ← Finset.sum_add_distrib]
  have h : ∑ _i ∈ A, n = A.card * n := by rw [Finset.sum_const, smul_eq_mul]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (by omega)

/-- The numerator for a fixed descent set, as a polynomial in the last
geometric node. The constant term is its true major-index weight. -/
noncomputable def descentNumerator {n : ℕ} (A : Finset (Fin (n-1))) : Polynomial RationalFunction :=
  Polynomial.C (q ^ descentMajor (n := n) A) *
    ∏ i ∈ Finset.range n, (1 - Polynomial.X * Polynomial.C (q^i * (q^A.card)⁻¹))

/-- The shift from the forced rises becomes the major index when the
whole alphabet is reversed. -/
theorem descentNumerator_reciprocal {n b : ℕ} (A : Finset (Fin (n-1))) (hb : A.card ≤ b)
    {k : RationalFunction}
    (hk : k * geometricCompleteDenominator RationalFunction q⁻¹ n *
        geometricCompleteDenominator RationalFunction q⁻¹ (b - A.card) =
      geometricCompleteDenominator RationalFunction q⁻¹ (n + (b - A.card))) :
    (descentNumerator (n := n) A).eval (q^(b+1)) =
      geometricCompleteDenominator RationalFunction q n * ((q^b)^n *
        (q⁻¹ ^ (∑ i ∈ A, (n-(i.val+1))) * k)) := by
  have hq : q ≠ 0 := parameter_ne_zero 0
  have h1 (i : ℕ) : q^(b+1) * (q^i * (q^A.card)⁻¹) = q^(b-A.card+i+1) := by
    rw [← mul_assoc, ← pow_add, ← pow_sub₀ q hq (show A.card ≤ b+1+i by omega),
      show b+1+i-A.card = b-A.card+i+1 by omega]
  have h2 : (q^b)^n * q⁻¹ ^ (∑ i ∈ A, (n-(i.val+1))) =
      q^(descentMajor (n := n) A) * (q^(b-A.card))^n := by
    have he : b*n = descentMajor (n := n) A + (b-A.card)*n + (∑ i ∈ A, (n-(i.val+1))) := by
      rw [add_right_comm, descentMajor_add_comajor, ← Nat.add_mul, Nat.add_sub_of_le hb]
    rw [← pow_mul, ← pow_mul, inv_pow, he, pow_add, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]
  simp only [descentNumerator, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, h1]
  rw [← reciprocal_rectangle hk, ← mul_assoc ((q^b)^n) (q⁻¹ ^ _), h2]
  ring

/-- A finite principal specialization expanded by descent sets determines
the q-hook quotient in every degree. The inputs are the usual finite split
into forced rises and weak rectangles, at the reciprocal geometric points. -/
theorem tableauHookQuotient_eq_sum_descent {n : ℕ} (μ : Nat.Partition n)
    {ι : Type*} [Fintype ι] (A : ι → Finset (Fin (n-1)))
    (h : ∀ b : ℕ, n ≤ b → ∃ k : ι → RationalFunction,
        MvPolynomial.aeval (fun i : Fin (b+1) => q⁻¹ ^ (i : ℕ))
          (specialize RationalFunction (b+1) (schur RationalFunction μ)).val =
          ∑ x : ι, q⁻¹ ^ (∑ i ∈ A x, (n-(i.val+1))) * k x ∧
        ∀ x, k x * geometricCompleteDenominator RationalFunction q⁻¹ n *
          geometricCompleteDenominator RationalFunction q⁻¹ (b - (A x).card) =
          geometricCompleteDenominator RationalFunction q⁻¹ (n + (b - (A x).card))) :
    tableauHookQuotient μ = ∑ x : ι, q ^ descentMajor (n := n) (A x) := by
  have hh : Polynomial.C (geometricCompleteDenominator RationalFunction q n) *
      geometricDifferencePolynomial RationalFunction q (schur RationalFunction μ) =
      ∑ x : ι, descentNumerator (n := n) (A x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun b : ℕ => q^(b+1)) :=
      fun _ _ he => Nat.succ.inj (q_natural_powers_injective he)
    refine ((Set.Ici_infinite n).image hi.injOn).mono ?_
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨k,hk,hk'⟩ := h b hb
    change Polynomial.eval (q^(b+1)) _ = Polynomial.eval (q^(b+1)) _
    rw [Polynomial.eval_mul, Polynomial.eval_C, geometricDifferencePolynomial_reversal b
      (schur_isHomogeneous _ _), hk, Finset.mul_sum, Finset.mul_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro x _
    have hc := Finset.card_le_univ (A x)
    rw [Fintype.card_fin] at hc
    exact (descentNumerator_reciprocal (n := n) (A x)
      (hc.trans ((Nat.sub_le _ _).trans hb)) (hk' x)).symm
  have he := congrArg (Polynomial.eval 0) hh
  rw [tableauHookQuotient_eq_principal]
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    descentNumerator, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, zero_mul, sub_zero, Finset.prod_const_one, mul_one] using he

end LeanSF.CoefficientField
