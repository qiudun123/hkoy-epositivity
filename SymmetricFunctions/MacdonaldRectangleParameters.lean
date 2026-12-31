module

public import SymmetricFunctions.MacdonaldPrefixMonic
public import SymmetricFunctions.ParameterRowOmega

import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Simultaneous inversion of the parameters of ordinary P -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel FiniteKernel.Prefix

variable {N r s m n p : ℕ}

/-- Simultaneous parameter inversion changes the ordinary scalar factor
by a pure degree shift. -/
theorem parameterInversion_macdonaldFactor (k : ℕ+) :
    parameterInversion (macdonaldFactor k) = (t/q) ^ (k : ℕ) * macdonaldFactor k := by
  rw [macdonaldFactor, map_div₀, q, t, parameterInversion_one_sub_pow, parameterInversion_one_sub_pow,
    mul_div_mul_comm, neg_div_neg_eq, inv_div_inv, div_pow]

/-- In a fixed degree, the effect of inversion on the Macdonald scaling is
independent of the partition. -/
theorem coefficientInversion_macdonaldScale {f : Symmetric} (hf : IsHomogeneous f n) :
    coefficientInversion (macdonaldScale f) =
      (t/q)^n • macdonaldScale (coefficientInversion f) := by
  have he : powerScale RationalFunction (fun i : ℕ+ => parameterInversion (macdonaldFactor i)) =
      (degreeScale RationalFunction (t/q)).comp macdonaldScale.toAlgHom := by
    apply power_algHom_ext
    intro i
    simp only [powerScale_powerSum, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      macdonaldScale_powerSum, map_smul, degreeScale_powerSum, smul_smul,
      parameterInversion_macdonaldFactor, mul_comm]
  have hh := coefficientInversion_powerScale (fun i => macdonaldFactor i) f
  rw [he, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, degreeScale_of_isHomogeneous _ _
    (macdonaldScale_isHomogeneous (coefficientInversion_isHomogeneous hf))] at hh
  exact hh

/-- Schur vectors are fixed under simultaneous parameter inversion. -/
theorem coefficientInversion_schur (μ : Nat.Partition n) :
    coefficientInversion (schur RationalFunction μ) = schur RationalFunction μ :=
  mapCoefficients_schur parameterInversion.toRingHom μ

/-- The Hall pairing commutes with the simultaneous field automorphism. -/
theorem hallForm_coefficientInversion {f g : Symmetric}
    (hf : IsHomogeneous f n) (hg : IsHomogeneous g n) :
    hallForm RationalFunction (coefficientInversion f) (coefficientInversion g) =
      parameterInversion (hallForm RationalFunction f g) := by
  have hs (u : Symmetric) (hu : IsHomogeneous u n) :
      u = ∑ i : Nat.Partition n,
        (schurBasis RationalFunction n).repr ⟨u,hu⟩ i • schur RationalFunction i := by
    have h := congrArg (fun p : homogeneousSubmodule RationalFunction n => p.val)
      ((schurBasis RationalFunction n).sum_repr ⟨u,hu⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, schurBasis_coe] using h.symm
  rw [hs f hf, hs g hg]
  simp only [map_sum, coefficientInversion_smul, coefficientInversion_schur,
    map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hallForm_schur_schur,
    map_mul, apply_ite parameterInversion, map_one, map_zero]

/-- Monicity and orthogonality are preserved by simultaneous inversion. -/
theorem coefficientInversion_macdonaldP (μ : Nat.Partition n) :
    coefficientInversion (macdonaldP μ) = macdonaldP μ := by
  let f (a : Nat.Partition n) := homogeneousCoefficientMap parameterInversion.toRingHom n
    (homogeneousMacdonaldP a)
  have hs (a : Nat.Partition n) : ∀ b,
      (monomialBasis RationalFunction n).repr (f a) b ≠ 0 → partitionDominanceLE b a := by
    apply (monomial_schur_lower_iff _ _).mpr
    intro b hb
    apply (monomial_schur_lower_iff a _).mp (macdonaldP_dominance a) b
    intro he
    exact hb (by dsimp only [f]; rw [schur_repr_coefficientInversion, he, map_zero])
  apply macdonaldP_unique f _ hs _ μ
  · intro a
    rw [← monomial_schur_lower_leading a _ (hs a)]
    dsimp only [f]
    rw [schur_repr_coefficientInversion,
      monomial_schur_lower_leading a _ (macdonaldP_dominance a), macdonaldP_monic, map_one]
  · intro a b hab
    have hh := hallForm_coefficientInversion (macdonaldScale_isHomogeneous (macdonaldP_isHomogeneous a))
      (macdonaldP_isHomogeneous b)
    rw [← macdonaldForm_apply, macdonaldP_orthogonal hab, map_zero,
      coefficientInversion_macdonaldScale (macdonaldP_isHomogeneous a),
      map_smul, LinearMap.smul_apply, smul_eq_mul] at hh
    have hn : (t/q)^n ≠ 0 := pow_ne_zero _ (div_ne_zero (parameter_ne_zero 1) (parameter_ne_zero 0))
    rw [macdonaldForm_apply]
    exact (mul_eq_zero.mp hh).resolve_left hn

end LeanSF.CoefficientField
