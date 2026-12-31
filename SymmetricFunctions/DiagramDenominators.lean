module

public import SymmetricFunctions.DiagramPrimeReduction
public import SymmetricFunctions.PlethysticAlphabet
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Clearing denominators in the integral parameter ring -/

@[expose] public section

namespace LeanSF

/-- A common nonzero coefficient denominator lifts a multivariate polynomial from
the fraction field to its original integral domain. -/
theorem mvPolynomial_clear_denominator {A B σ : Type*} [CommRing A] [IsDomain A]
    [CommRing B] (φ : A →+* B) (h : ∀ x : B, ∃ d a : A, d ≠ 0 ∧ φ a = φ d * x)
    (f : MvPolynomial σ B) :
    ∃ (d : A) (P : MvPolynomial σ A), d ≠ 0 ∧
      MvPolynomial.map φ P = MvPolynomial.C (φ d) * f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨d, a, hd, ha⟩ := h c
    exact ⟨d, MvPolynomial.C a, hd, by rw [MvPolynomial.map_C, ha, map_mul]⟩
  | add f g hf hg =>
    obtain ⟨d, P, hd, hP⟩ := hf
    obtain ⟨e, Q, he, hQ⟩ := hg
    refine ⟨d*e, MvPolynomial.C e * P + MvPolynomial.C d * Q, mul_ne_zero hd he, ?_⟩
    rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
      hP, hQ, map_mul, map_mul]
    ring
  | mul_X f i hf =>
    obtain ⟨d, P, hd, hP⟩ := hf
    exact ⟨d, P * MvPolynomial.X i, hd, by rw [map_mul, hP, MvPolynomial.map_X, mul_assoc]⟩

namespace CoefficientField

/-- Clearing rational coefficients in a bivariate polynomial only requires an integer. -/
theorem parameterPolynomial_clear_integer (f : ParameterPolynomial) :
    ∃ (d : ℤ) (P : IntegralParameterPolynomial), d ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) P = MvPolynomial.C (d : ℚ) * f := by
  apply mvPolynomial_clear_denominator (Int.castRingHom ℚ) _ f
  intro x
  obtain ⟨a, d, hd, ha⟩ := IsFractionRing.div_surjective ℤ x
  have hd' := nonZeroDivisors.ne_zero hd
  have h0 : (algebraMap ℤ ℚ) d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr hd'
  refine ⟨d, a, hd', ?_⟩
  rw [mul_comm]
  exact (div_eq_iff h0).mp ha

/-- Every coefficient in the ambient rational function field is a fraction
of two polynomials with integer coefficients. -/
theorem integralParameter_fraction (x : RationalFunction) :
    ∃ d a : IntegralParameterPolynomial, d ≠ 0 ∧
      integralParameterEmbedding a = integralParameterEmbedding d * x := by
  obtain ⟨f, g, hg, hfg⟩ := IsFractionRing.div_surjective ParameterPolynomial x
  obtain ⟨a, P, ha, hP⟩ := parameterPolynomial_clear_integer f
  obtain ⟨b, Q, hb, hQ⟩ := parameterPolynomial_clear_integer g
  have hg' := nonZeroDivisors.ne_zero hg
  have hQ' : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact (mul_ne_zero (MvPolynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr hb)) hg') hQ.symm
  refine ⟨MvPolynomial.C a * Q, MvPolynomial.C b * P,
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr ha) hQ', ?_⟩
  have hx := (div_eq_iff ((map_ne_zero_iff _ polynomialEmbedding_injective).mpr hg')).mp hfg
  rw [integralParameterEmbedding, RingHom.comp_apply, RingHom.comp_apply,
    map_mul, map_mul (MvPolynomial.map _), MvPolynomial.map_C, MvPolynomial.map_C,
    hP, hQ]
  simp only [map_mul, hx, Int.coe_castRingHom]
  ring

/-- A single integral bivariate denominator clears every coefficient of
a rational-function symmetric polynomial. -/
theorem symmetric_integralParameter_denominator (f : Symmetric) :
    ∃ (d : IntegralParameterPolynomial) (P : SymmetricFunction IntegralParameterPolynomial),
      d ≠ 0 ∧ MvPolynomial.map integralParameterEmbedding P =
        MvPolynomial.C (integralParameterEmbedding d) * f :=
  mvPolynomial_clear_denominator _ integralParameter_fraction f

end CoefficientField

end LeanSF
