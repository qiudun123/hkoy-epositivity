module

public import Papers.HKOYEPositivity.MacdonaldF
public import Papers.HKOYEPositivity.IntegralCoordinates
public import Papers.HKOYEPositivity.LowElementary
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Integer coordinates and specialization of the integral form

The elementary coordinates supplied by the path expansion and the Hall coordinates
supplied by the Kostka matrix are faithful polynomial representatives even before
specializing the two parameters. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- Insertion of integer parameters followed by specialization evaluates the original
nested polynomial at the same scalars. -/
theorem evalParameters_parameterLift {K : Type*} [CommRing K] [Algebra ℚ K] (x y : K) :
    (evalParameters x y).comp Certificate.parameterLift = LowDegree.atParameters x y := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [Certificate.parameterLift, LowDegree.atParameters, evalParameters_X]
  · simp [Certificate.parameterLift, LowDegree.atParameters, evalParameters_X]

variable {n : ℕ}

/-- The elementary coefficient of the unspecialized integral lift is the unique
polynomial read from the path expansion. -/
theorem macdonaldJPolynomial_elementary (μ ν : Nat.Partition n) :
    (macdonaldJPolynomial μ).coeff (partitionExponent ν) =
      Certificate.parameterLift (elementaryPolynomial μ ν) := by
  apply polynomialEmbedding_injective
  have hp := elementaryPolynomial_realize μ ν
  rw [Certificate.realize_eq_parameterLift, RingHom.comp_apply,
    elementaryBasis_repr_eq_coeff] at hp
  rw [hp, ← MvPolynomial.coeff_map]
  exact congrArg (fun f : SymmetricFunction RationalFunction => f.coeff (partitionExponent ν))
    (macdonaldJPolynomial_spec μ)

/-- The polynomial integral form has the Schur expansion given by the integer
representatives from the independent-parameter Hall coordinates. -/
theorem macdonaldJPolynomial_schur (μ : Nat.Partition n) :
    macdonaldJPolynomial μ = ∑ ν : Nat.Partition n,
      Certificate.parameterLift (schurPolynomial μ ν) • schur ParameterPolynomial ν := by
  apply MvPolynomial.map_injective _ polynomialEmbedding_injective
  change mapCoefficients _ _ = mapCoefficients _ _
  rw [macdonaldJPolynomial_spec, map_sum]
  have hs := congrArg (fun p : homogeneousSubmodule RationalFunction n => p.val)
    ((schurBasis RationalFunction n).sum_repr ⟨_, macdonaldJ_isHomogeneous μ⟩)
  rw [Submodule.coe_sum] at hs
  refine hs.symm.trans ?_
  apply Finset.sum_congr rfl
  intro ν _
  rw [Submodule.coe_smul_of_tower, ← hallForm_schur_eq_schurCoeff,
    (hallForm_isSymm RationalFunction).eq, schurBasis_apply, mapCoefficients_smul,
    mapCoefficients_schur]
  have hp := schurPolynomial_realize μ ν
  rw [Certificate.realize_eq_parameterLift, RingHom.comp_apply] at hp
  exact congrArg (fun a => a • schur RationalFunction ν) hp.symm

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The elementary basis coordinate of the specialized integral form is precisely
the evaluated integer path polynomial for any pair of parameters. -/
theorem macdonaldJAt_elementaryPolynomial (μ ν : Nat.Partition n) (x y : K) :
    (elementaryBasis K n).repr ⟨macdonaldJAt μ x y, macdonaldJAt_homogeneous μ x y⟩ ν =
      LowDegree.atParameters x y (elementaryPolynomial μ ν) := by
  rw [elementaryBasis_repr_eq_coeff, ← evalParameters_parameterLift, RingHom.comp_apply]
  exact (MvPolynomial.coeff_map (evalParameters x y) (macdonaldJPolynomial μ)
    (partitionExponent ν)).trans (congrArg (evalParameters x y)
      (macdonaldJPolynomial_elementary μ ν))

/-- Any representative of the independent elementary basis coordinate gives the
same value after evaluation. -/
theorem macdonaldJAt_elementary (μ ν : Nat.Partition n) (x y : K) (p : Certificate.Poly)
    (hp : Certificate.realize p = (elementaryBasis RationalFunction n).repr
      ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν) :
    (elementaryBasis K n).repr ⟨macdonaldJAt μ x y, macdonaldJAt_homogeneous μ x y⟩ ν =
      LowDegree.atParameters x y p := by
  rw [macdonaldJAt_elementaryPolynomial, Certificate.realize_injective
    (hp.trans (elementaryPolynomial_realize μ ν).symm)]

/-- Schur expansion of the specialized integral form by the integer coordinates. -/
theorem macdonaldJAt_schur_sum (μ : Nat.Partition n) (x y : K) :
    macdonaldJAt μ x y = ∑ ν : Nat.Partition n,
      LowDegree.atParameters x y (schurPolynomial μ ν) • schur K ν := by
  rw [macdonaldJAt, macdonaldJPolynomial_schur, map_sum, ← evalParameters_parameterLift]
  simp only [mapCoefficients_smul, mapCoefficients_schur, RingHom.comp_apply]

/-- Each Hall coordinate specializes to its evaluated integral polynomial. -/
theorem macdonaldJAt_schurPolynomial (μ ν : Nat.Partition n) (x y : K) :
    hallForm K (macdonaldJAt μ x y) (schur K ν) =
      LowDegree.atParameters x y (schurPolynomial μ ν) := by
  rw [macdonaldJAt_schur_sum]
  simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hallForm_schur_schur]

/-- Each Hall coordinate can be specialized using any independently identified
integral representative. -/
theorem macdonaldJAt_schur (μ ν : Nat.Partition n) (x y : K) (p : Certificate.Poly)
    (hp : Certificate.realize p = hallForm RationalFunction (macdonaldJ μ)
      (schur RationalFunction ν)) :
    hallForm K (macdonaldJAt μ x y) (schur K ν) = LowDegree.atParameters x y p := by
  rw [macdonaldJAt_schurPolynomial, Certificate.representative_unique hp
    (schurPolynomial_realize μ ν)]

/-- The checked small-degree implementation agrees with the general specialization. -/
theorem macdonaldJAt_through_nine (μ : Nat.Partition n) (hn : n ≤ 9) (x y : K) :
    macdonaldJAt μ x y = LowDegree.integralAt μ hn x y := by
  simp only [macdonaldJAt_schur_sum, LowDegree.integralAt, schurPolynomial_through_nine hn]

variable {F : Type} [Field F] [Algebra ℚ F] {k : ℕ}

/-- At the negative specialization, two shifted-row rearrangements have equal
normalized Schur coordinates for any faithful integral representatives. -/
theorem shifted_integralSchur_negative (x : F) (hx : x ≠ 0) (μ ρ ν : Nat.Partition n)
    (e : Equiv.Perm (Fin (n+1))) (he : shifted μ k = shifted ρ k ∘ e)
    (p r : Certificate.Poly)
    (hp : Certificate.realize p = hallForm RationalFunction (macdonaldJ μ)
      (schur RationalFunction ν))
    (hr : Certificate.realize r = hallForm RationalFunction (macdonaldJ ρ)
      (schur RationalFunction ν)) :
    x^(k * rowWeight (YoungDiagram.ofPartition μ)) * LowDegree.atParameters x ((x^k)⁻¹) p =
      x^(k * rowWeight (YoungDiagram.ofPartition ρ)) * LowDegree.atParameters x ((x^k)⁻¹) r := by
  have h := congrArg (fun f => hallForm F f (schur F ν))
    (shifted_macdonaldJAt_negative x hx μ ρ e he)
  simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, macdonaldJAt_schur μ ν _ _ p hp,
    macdonaldJAt_schur ρ ν _ _ r hr] using h

/-- The Schur coordinates of the integral form satisfy the normalized sorting
identity under negative-power specialization. -/
theorem sigma_integralSchur_negative (x : F) (hx : x ≠ 0) (μ ν : Nat.Partition n)
    (hk : 1 ≤ k) (p r : Certificate.Poly)
    (hp : Certificate.realize p = hallForm RationalFunction (macdonaldJ μ)
      (schur RationalFunction ν))
    (hr : Certificate.realize r = hallForm RationalFunction (macdonaldJ (sigma μ hk))
      (schur RationalFunction ν)) :
    x^(k * rowWeight (YoungDiagram.ofPartition μ)) * LowDegree.atParameters x ((x^k)⁻¹) p =
      x^(k * rowWeight (YoungDiagram.ofPartition (sigma μ hk))) *
        LowDegree.atParameters x ((x^k)⁻¹) r :=
  (shifted_integralSchur_negative x hx _ μ ν (Tuple.sort (shifted μ k)) (sigma_shifted μ hk)
    r p hr hp).symm

end LeanSF.HKOYEPositivity
