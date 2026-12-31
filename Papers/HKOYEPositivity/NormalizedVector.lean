module

public import Papers.HKOYEPositivity.NegativeWitness
public import Papers.HKOYEPositivity.IntegralSpecialization
public import Papers.HKOYEPositivity.IntroExamples
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Specialization in the genuine homogeneous component

The integral representative of J has coefficients in the two nested
integer polynomial rings. Its evaluations give a homogeneous vector
over any commutative ring. The normalized vector is only divided after
specialization to a field.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction LowDegree

variable {n k : ℕ}

theorem naturalAt_q_injective : Function.Injective (naturalAt q) := by
  have he : naturalAt q = Certificate.realize.comp
      (Polynomial.C.comp (Polynomial.mapRingHom (Nat.castRingHom ℤ))) := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [naturalAt, Certificate.realize]
  rw [he]
  exact Certificate.realize_injective.comp
    (Polynomial.C_injective.comp (Polynomial.map_injective _ Nat.cast_injective))

theorem independent_q_ne_one : q ≠ 1 := by
  have h := one_sub_parameter_pow_ne_zero 0 1 (by decide)
  rw [pow_one] at h
  exact (sub_ne_zero.mp h).symm

/-- The integral Macdonald polynomial after substitution in its integral e-coordinates. -/
noncomputable def integralVector {R : Type*} [CommRing R] (μ : Nat.Partition n) (x y : R) :
    homogeneousSubmodule R n :=
  ∑ ν : Nat.Partition n, atParameters x y (elementaryPolynomial μ ν) • elementaryBasis R n ν

theorem integralVector_coeff {R : Type*} [CommRing R] (μ ν : Nat.Partition n) (x y : R) :
    (elementaryBasis R n).repr (integralVector μ x y) ν =
      atParameters x y (elementaryPolynomial μ ν) := by
  classical
  simp [integralVector, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem integralVector_independent (μ : Nat.Partition n) :
    integralVector μ q t = ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ := by
  apply (elementaryBasis RationalFunction n).repr.injective
  ext ν
  rw [integralVector_coeff]
  exact elementaryPolynomial_realize μ ν


theorem independent_q_ne_zero : q ≠ 0 := by
  rw [← naturalAt_X q]
  exact fun h => Polynomial.X_ne_zero (naturalAt_q_injective (h.trans (map_zero _).symm))

variable {K : Type} [Field K] [Algebra ℚ K]

theorem integralVector_as_J (μ : Nat.Partition n) (x y : K) :
    integralVector μ x y = ⟨macdonaldJAt μ x y, macdonaldJAt_homogeneous μ x y⟩ := by
  apply (elementaryBasis K n).repr.injective
  ext ν
  rw [integralVector_coeff, macdonaldJAt_elementaryPolynomial]

/-- The manuscript's F, formed from the ordinary integral specialization. -/
noncomputable def normalizedF (μ : Nat.Partition n) (k : ℕ) (x : K) :
    homogeneousSubmodule K n :=
  (x^(k * rowWeight (YoungDiagram.ofPartition μ)) / (x-1)^n) •
    (⟨macdonaldJAt μ x ((x^k)⁻¹), macdonaldJAt_homogeneous μ x ((x^k)⁻¹)⟩ :
      homogeneousSubmodule K n)

theorem normalizedF_low (μ : Nat.Partition n) (hn : n ≤ 9) (k : ℕ) (x : K) :
    (normalizedF μ k x).val = negativeAt μ hn x k := by
  rw [normalizedF, Submodule.coe_smul_of_tower, negativeAt]
  simp only [macdonaldJAt_through_nine μ hn]

theorem normalizedF_shifted (x : K) (hx : x ≠ 0) (μ ρ : Nat.Partition n)
    (e : Equiv.Perm (Fin (n+1))) (he : shifted μ k = shifted ρ k ∘ e) :
    normalizedF μ k x = normalizedF ρ k x := by
  apply Subtype.ext
  simp only [normalizedF, Submodule.coe_smul_of_tower, div_eq_inv_mul, mul_smul,
    shifted_macdonaldJAt_negative x hx μ ρ e he]

theorem normalizedF_sigma (x : K) (hx : x ≠ 0) (μ : Nat.Partition n) (hk : 1 ≤ k) :
    normalizedF μ k x = normalizedF (sigma μ hk) k x :=
  (normalizedF_shifted x hx _ μ (Tuple.sort (shifted μ k)) (sigma_shifted μ hk)).symm

theorem integralVector_sigma (x : K) (hx : x ≠ 0) (μ : Nat.Partition n) (hk : 1 ≤ k) :
    x^(k * rowWeight (YoungDiagram.ofPartition μ)) • integralVector μ x ((x^k)⁻¹) =
      x^(k * rowWeight (YoungDiagram.ofPartition (sigma μ hk))) •
        integralVector (sigma μ hk) x ((x^k)⁻¹) := by
  apply Subtype.ext
  simp only [integralVector_as_J, Submodule.coe_smul_of_tower, sigma_macdonaldJAt_negative x hx μ hk]

theorem elementary_cleared (x : K) (hx : x ≠ 0) (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    x^(k * rowWeight (YoungDiagram.ofPartition μ)) *
      atParameters x ((x^k)⁻¹) (elementaryPolynomial μ ν) =
        (x-1)^n * naturalAt x (positiveElementary μ ν hk) := by
  have he := congrArg (fun f => (elementaryBasis K n).repr f ν) (integralVector_sigma x hx μ hk)
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, integralVector_coeff] at he
  exact he.trans (sorted_elementary_cleared x hx μ ν hk)

theorem normalizedF_elementary (x : K) (hx : x ≠ 0) (h1 : x ≠ 1)
    (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    (elementaryBasis K n).repr (normalizedF μ k x) ν =
      naturalAt x (positiveElementary μ ν hk) := by
  rw [normalizedF, map_smul, Finsupp.smul_apply, smul_eq_mul, macdonaldJAt_elementaryPolynomial,
    div_mul_eq_mul_div, div_eq_iff (pow_ne_zero n (sub_ne_zero.mpr h1)),
    elementary_cleared x hx μ ν hk, mul_comm]

theorem normalizedF_paths (x : K) (hx : x ≠ 0) (h1 : x ≠ 1)
    (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    (elementaryBasis K n).repr (normalizedF μ k x) ν =
      positivePathSum x k D wordRow (orbitWords (D.rowLen 0) ν) :=
  (normalizedF_elementary x hx h1 μ ν hk).trans (positiveElementary_eval x μ ν hk)

theorem normalizedF_schur (x : K) (hx : x ≠ 0) (h1 : x ≠ 1)
    (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    hallForm K (normalizedF μ k x).val (schur K ν) =
      naturalAt x (positiveSchur μ ν hk) := by
  rw [schur_eq_kostka_sum]
  simp only [positiveSchur, map_sum, map_mul, map_natCast, normalizedF_elementary x hx h1 _ _ hk]

/-- Conjecture 1.1 and Theorem 1.2. The variable is the transcendental q,
and the witnessing polynomial has natural coefficients in all degrees. -/
theorem hkoy (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    ∃! p : Polynomial ℕ, naturalAt q p =
      (elementaryBasis RationalFunction n).repr (normalizedF μ k q) ν := by
  refine ⟨positiveElementary μ ν hk, ?_, ?_⟩
  · exact (normalizedF_elementary q independent_q_ne_zero independent_q_ne_one μ ν hk).symm
  · exact fun _ hp => naturalAt_q_injective (hp.trans
      (normalizedF_elementary q independent_q_ne_zero independent_q_ne_one μ ν hk))

/-- Wilson's Schur positivity follows by the ordinary transpose Kostka rule. -/
theorem wilson (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    ∃! p : Polynomial ℕ, naturalAt q p =
      hallForm RationalFunction (normalizedF μ k q).val (schur RationalFunction ν) := by
  refine ⟨positiveSchur μ ν hk, ?_, ?_⟩
  · exact (normalizedF_schur q independent_q_ne_zero independent_q_ne_one μ ν hk).symm
  · exact fun _ hp => naturalAt_q_injective (hp.trans
      (normalizedF_schur q independent_q_ne_zero independent_q_ne_one μ ν hk))

/-- Each coefficient of the unique witness has a finite combinatorial interpretation. -/
theorem normalizedF_marks (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    {p : Polynomial ℕ} (hp : naturalAt q p =
      (elementaryBasis RationalFunction n).repr (normalizedF μ k q) ν) (j : ℕ) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    p.coeff j =
      Fintype.card {v : MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν) // markWeight v.2 = j} := by
  rw [naturalAt_q_injective (hp.trans
    (normalizedF_elementary q independent_q_ne_zero independent_q_ne_one μ ν hk))]
  exact positiveElementary_marks μ ν hk j

end LeanSF.HKOYEPositivity
