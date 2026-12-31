module

public import SymmetricFunctions.NaturalParameterPolynomial
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Prime reduction of integral parameter polynomials -/

@[expose] public section

namespace LeanSF.CoefficientField

/-- The integral parameter ring in the two independent variables q and t. -/
abbrev IntegralParameterPolynomial := MvPolynomial (Fin 2) ℤ

/-- Embed the integral parameter ring into the ambient rational function field. -/
noncomputable def integralParameterEmbedding : IntegralParameterPolynomial →+* RationalFunction :=
  (algebraMap ParameterPolynomial RationalFunction).comp (MvPolynomial.map (Int.castRingHom ℚ))

/-- The embedding sends each formal variable to the corresponding parameter. -/
theorem integralParameterEmbedding_X (i : Fin 2) :
    integralParameterEmbedding (MvPolynomial.X i) = parameter i := by
  rw [integralParameterEmbedding, RingHom.comp_apply, MvPolynomial.map_X]
  rfl

/-- The integral parameter embedding is faithful. -/
theorem integralParameterEmbedding_injective : Function.Injective integralParameterEmbedding :=
  polynomialEmbedding_injective.comp
    (MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)))

/-- A common divisor of nonzero univariate power differences in q and in t
is a unit. The first difference is monic in q and the second has q-degree zero. -/
theorem integralParameter_power_difference_coprime (p : IntegralParameterPolynomial)
    {a b c d : ℕ} (hab : b < a) (hcd : c ≠ d)
    (hp : p ∣ MvPolynomial.X 0 ^ a - MvPolynomial.X 0 ^ b)
    (hp' : p ∣ MvPolynomial.X 1 ^ c - MvPolynomial.X 1 ^ d) : IsUnit p := by
  let e := MvPolynomial.finSuccEquiv ℤ 1
  have ha := map_dvd e hp
  have hc := map_dvd e hp'
  rw [map_sub, map_pow, map_pow, show e (MvPolynomial.X 0) = Polynomial.X from
    MvPolynomial.finSuccEquiv_X_zero] at ha
  rw [map_sub, map_pow, map_pow, show e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) from
    MvPolynomial.finSuccEquiv_X_succ (j := 0), ← map_pow, ← map_pow, ← map_sub] at hc
  have h0 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ)^c -
      MvPolynomial.X 0 ^ d ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hh
    have h := congrArg (MvPolynomial.degreeOf 0) hh
    rw [MvPolynomial.degreeOf_X_self_pow, MvPolynomial.degreeOf_X_self_pow] at h
    exact hcd h
  have hd := Polynomial.natDegree_le_of_dvd hc (Polynomial.C_ne_zero.mpr h0)
  rw [Polynomial.natDegree_C] at hd
  have hm : (Polynomial.X^a - Polynomial.X^b :
      Polynomial (MvPolynomial (Fin 1) ℤ)).Monic :=
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X_pow]; exact_mod_cast hab)
  by_contra hu
  have he : ¬IsUnit (e p) := fun hv => hu (by simpa using hv.map e.symm)
  exact (not_lt_of_ge hd) (Polynomial.natDegree_pos_of_not_isUnit_of_dvd_monic hm he ha)

/-- In any field receiving the quotient by a nonunit principal ideal faithfully,
at least one parameter has pairwise distinct natural powers. -/
theorem integralParameter_powers_distinct {K : Type*} [Field K]
    (p : IntegralParameterPolynomial) (hp : ¬IsUnit p)
    (φ : IntegralParameterPolynomial →+* K) (hφ : ∀ r, φ r = 0 ↔ p ∣ r) :
    (Function.Injective fun m : ℕ => φ (MvPolynomial.X 0)^m) ∨
      (Function.Injective fun m : ℕ => φ (MvPolynomial.X 1)^m) := by
  by_contra! h
  obtain ⟨h0, h1⟩ := h
  unfold Function.Injective at h0 h1
  push Not at h0 h1
  obtain ⟨a, b, hab, hne⟩ := h0
  obtain ⟨c, d, hcd, hne'⟩ := h1
  have hd : p ∣ MvPolynomial.X 1 ^ c - MvPolynomial.X 1 ^ d := by
    rw [← hφ, map_sub, map_pow, map_pow, hcd, sub_self]
  apply hp
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact integralParameter_power_difference_coprime p hlt hne' (by
      rw [← hφ, map_sub, map_pow, map_pow, hab, sub_self]) hd
  · exact integralParameter_power_difference_coprime p hlt hne' (by
      rw [← hφ, map_sub, map_pow, map_pow, hab, sub_self]) hd

/-- Reduction modulo a prime parameter polynomial followed by embedding in its
fraction field. The kernel records exactly the multiples of that prime. -/
theorem exists_integralParameter_prime_field (p : IntegralParameterPolynomial) (hp : Prime p) :
    ∃ (K : Type) (_ : Field K) (φ : IntegralParameterPolynomial →+* K),
      ∀ r, φ r = 0 ↔ p ∣ r := by
  let I := Ideal.span ({p} : Set IntegralParameterPolynomial)
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let S := IntegralParameterPolynomial ⧸ I
  let K := FractionRing S
  refine ⟨K, inferInstance, (algebraMap S K).comp (Ideal.Quotient.mk I), ?_⟩
  intro r
  rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective S K),
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton

end LeanSF.CoefficientField
