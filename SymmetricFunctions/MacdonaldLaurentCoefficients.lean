module

public import SymmetricFunctions.DiagramEvaluationDensity
public import SymmetricFunctions.DiagramDenominators
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Integral Laurent coefficients from integral Macdonald diagram values -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- A symmetric function has integral Laurent coefficients precisely when an
overall monomial (qt)^m clears all negative exponents. -/
def HasIntegralLaurentCoefficients (f : Symmetric) : Prop :=
  ∃ (m : ℕ) (P : SymmetricFunction IntegralParameterPolynomial),
    MvPolynomial.map integralParameterEmbedding P = MvPolynomial.C ((q*t)^m) * f

/-- Outside the coordinate primes, divisibility of all sufficiently large diagram
values implies divisibility of every coefficient by the given prime. -/
theorem diagramEvaluation_prime_divides (p : IntegralParameterPolynomial) (hp : Prime p)
    (hq : ¬ p ∣ MvPolynomial.X 0 * MvPolynomial.X 1)
    (P : SymmetricFunction IntegralParameterPolynomial) (b : ℕ)
    (h : ∀ D : YoungDiagram, b ≤ D.card →
      p ∣ diagramEvaluation (MvPolynomial.X 0) (MvPolynomial.X 1) D P) :
    MvPolynomial.C p ∣ P := by
  obtain ⟨K, hK, φ, hφ⟩ := exists_integralParameter_prime_field p hp
  let : Field K := hK
  rw [MvPolynomial.C_dvd_iff_map_hom_eq_zero φ p hφ]
  have h0 : φ (MvPolynomial.X 0) ≠ 0 := fun hz =>
    hq (dvd_mul_of_dvd_left ((hφ _).mp hz) _)
  have h1 : φ (MvPolynomial.X 1) ≠ 0 := fun hz =>
    hq (dvd_mul_of_dvd_right ((hφ _).mp hz) _)
  refine diagramEvaluation_dense_either _ _ h0 h1
    (integralParameter_powers_distinct p hp.not_isUnit φ hφ) b _ ?_
  intro D hD
  rw [diagramEvaluation_map, hφ]
  exact h D hD

/-- The only possible common denominators undetected by all sufficiently large diagram
values are monomials in the two parameters. -/
theorem diagramEvaluation_clear_divisibility (d : IntegralParameterPolynomial)
    (hd : d ≠ 0) (P : SymmetricFunction IntegralParameterPolynomial) (b : ℕ)
    (h : ∀ D : YoungDiagram, b ≤ D.card →
      d ∣ diagramEvaluation (MvPolynomial.X 0) (MvPolynomial.X 1) D P) :
    ∃ m : ℕ, MvPolynomial.C d ∣
      MvPolynomial.C ((MvPolynomial.X 0 * MvPolynomial.X 1)^m) * P := by
  induction d using UniqueFactorizationMonoid.induction_on_prime generalizing P with
  | h₁ => exact False.elim (hd rfl)
  | h₂ d hu => exact ⟨0, (hu.map MvPolynomial.C).dvd⟩
  | h₃ d p hd' hp ih =>
    by_cases hq : p ∣ MvPolynomial.X 0 * MvPolynomial.X 1
    · obtain ⟨m, U, hu⟩ := ih hd' P (fun D hD => (dvd_mul_left d p).trans (h D hD))
      obtain ⟨y, hy⟩ := hq
      refine ⟨m+1, MvPolynomial.C y * U, ?_⟩
      rw [pow_succ, map_mul, mul_right_comm _ _ P, hu, hy]
      simp only [map_mul]
      ring
    obtain ⟨Q, hQ⟩ := diagramEvaluation_prime_divides p hp hq P b
      (fun D hD => (dvd_mul_right p d).trans (h D hD))
    have hs (D : YoungDiagram) (hD : b ≤ D.card) :
        d ∣ diagramEvaluation (MvPolynomial.X 0) (MvPolynomial.X 1) D Q := by
      have he := h D hD
      rw [hQ, map_mul, diagramEvaluation, MvPolynomial.aeval_C,
        Algebra.algebraMap_self_apply] at he
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp he
    obtain ⟨m, U, hu⟩ := ih hd' Q hs
    refine ⟨m, U, ?_⟩
    rw [hQ, map_mul, mul_left_comm, hu, mul_assoc]

/-- Integer-polynomial values on all diagrams of sufficiently large size force
all elementary coordinates to have integral Laurent coefficients. -/
theorem hasIntegralLaurentCoefficients_of_diagram_values (f : Symmetric) (b : ℕ)
    (h : ∀ D : YoungDiagram, b ≤ D.card →
      ∃ a : IntegralParameterPolynomial, integralParameterEmbedding a = diagramAlphabet D f) :
    HasIntegralLaurentCoefficients f := by
  obtain ⟨d, P, hd, hP⟩ := symmetric_integralParameter_denominator f
  have he (D : YoungDiagram) (hD : b ≤ D.card) :
      d ∣ diagramEvaluation (MvPolynomial.X 0) (MvPolynomial.X 1) D P := by
    obtain ⟨a, ha⟩ := h D hD
    refine ⟨a, integralParameterEmbedding_injective ?_⟩
    rw [← diagramEvaluation_map, integralParameterEmbedding_X, integralParameterEmbedding_X,
      hP, map_mul integralParameterEmbedding, ha, ← diagramEvaluation_eq_diagramAlphabet]
    change diagramEvaluation q t D (MvPolynomial.C (integralParameterEmbedding d) * f) = _
    rw [map_mul, diagramEvaluation, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  obtain ⟨m, F, hF⟩ := diagramEvaluation_clear_divisibility d hd P b he
  refine ⟨m, F, ?_⟩
  have hd' := (map_ne_zero_iff integralParameterEmbedding integralParameterEmbedding_injective).mpr hd
  apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hd')
  rw [← MvPolynomial.map_C, ← map_mul, ← hF, map_mul, MvPolynomial.map_C, map_pow,
    map_mul, integralParameterEmbedding_X, integralParameterEmbedding_X, hP, mul_left_comm,
    MvPolynomial.map_C]
  rfl

/-- The common denominator witness gives an ordinary integral polynomial for
every elementary coefficient after the same parameter shift. -/
theorem HasIntegralLaurentCoefficients.coeff {f : Symmetric}
    (h : HasIntegralLaurentCoefficients f) (s : ℕ →₀ ℕ) :
    ∃ (m : ℕ) (a : IntegralParameterPolynomial), integralParameterEmbedding a =
      (q*t)^m * f.coeff s := by
  obtain ⟨m, P, hP⟩ := h
  refine ⟨m, P.coeff s, ?_⟩
  rw [← MvPolynomial.coeff_map, hP, MvPolynomial.coeff_C_mul]

/-- Every natural parameter polynomial is also an integral one, with the same value. -/
theorem integralParameterEmbedding_of_natural (p : NaturalParameterPolynomial) :
    integralParameterEmbedding (MvPolynomial.map (Nat.castRingHom ℤ) p) =
      naturalParameterEmbedding p := by
  rw [integralParameterEmbedding, naturalParameterEmbedding, RingHom.comp_apply,
    RingHom.comp_apply, MvPolynomial.map_map]
  have h : (Int.castRingHom ℚ).comp (Nat.castRingHom ℤ) = Nat.castRingHom ℚ := by
    ext n
    simp
  rw [h]

end LeanSF.CoefficientField
