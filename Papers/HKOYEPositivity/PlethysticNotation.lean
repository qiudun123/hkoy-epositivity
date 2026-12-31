module

public import Papers.HKOYEPositivity.PlethysticReversal
public import Papers.HKOYEPositivity.IntegralBackground
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Plethystic notation for the two Kostka normalizations

Identify all the alphabet maps used in the proof with the concrete Adams
plethysm. The operator inverting t acts on the coefficients of J separately
from plethystic division of the letters by 1−t⁻¹. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- The Adams operation on qᵏ is raising qᵏ to the indicated power. -/
theorem adams_q_power (k : ℕ) (j : ℕ+) :
    adams j (q^k) = (q^k) ^ (j : ℕ) := by
  rw [map_pow, adams_q, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Dilation of X by the single monomial qᵏ is the degree scaling used above. -/
theorem plethysmRight_q_power (k : ℕ) :
    plethysmRight ((q^k) • powerSum RationalFunction 1) = degreeScale RationalFunction (q^k) := by
  rw [plethysmRight_scalar_powerSum_one]
  apply power_algHom_ext
  intro j
  rw [powerScale_powerSum, adams_q_power, degreeScale_powerSum]

/-- The virtual difference (qᵏ−1)X acts on every power sum by qᵏʲ−1. -/
theorem plethysmRight_q_power_minus_one (k : ℕ) :
    plethysmRight ((q^k-1) • powerSum RationalFunction 1) =
      letterMinusOneAlphabet RationalFunction (q^k) := by
  rw [plethysmRight_scalar_powerSum_one]
  apply power_algHom_ext
  intro j
  rw [powerScale_powerSum, map_sub, map_one, adams_q_power, letterMinusOneAlphabet_powerSum]

/-- The ordinary homogeneity identity in actual plethystic notation. -/
theorem plethysm_q_power {n : ℕ} {f : Symmetric} (hf : IsHomogeneous f n) (k : ℕ) :
    plethysm f ((q^k) • powerSum RationalFunction 1) = q^(k*n) • f := by
  rw [plethysm, plethysmRight_q_power, homogeneous_power_scale _ _ hf]

/-- Plethystic division by the inverted parameter difference. -/
theorem plethysmRight_inverse_one_minus_inverted_t :
    plethysmRight ((1 - t⁻¹)⁻¹ • powerSum RationalFunction 1) =
      oneMinusInvertedT.symm.toAlgHom := by
  rw [plethysmRight_scalar_powerSum_one]
  apply power_algHom_ext
  intro j
  rw [powerScale_powerSum, map_inv₀, map_sub, map_inv₀, map_one, adams_t, ← inv_pow,
    AlgEquiv.coe_toAlgHom]
  apply oneMinusInvertedT.injective
  rw [map_smul, oneMinusInvertedT_powerSum, ← mul_smul,
    AlgEquiv.apply_symm_apply, inv_mul_cancel₀, one_smul]
  rw [inv_pow]
  exact sub_ne_zero.mpr (inv_ne_one.mpr (t_pow_ne_one _ j.property)).symm

/-- Plethystic division after t is replaced by qᵏ gives the quotient with its
actual nonzero power-sum denominators. -/
theorem plethysmRight_inverse_one_minus_inverse_q_power {k : ℕ} (hk : 1 ≤ k) :
    plethysmRight ((1 - (q^k)⁻¹)⁻¹ • powerSum RationalFunction 1) =
      (quotientAlphabet ((q^k)⁻¹) (inverse_q_power_denominators hk)).toAlgHom := by
  rw [plethysmRight_scalar_powerSum_one]
  apply power_algHom_ext
  intro j
  rw [powerScale_powerSum, AlgEquiv.coe_toAlgHom, quotientAlphabet_powerSum,
    map_inv₀, map_sub, map_inv₀, map_one, adams_q_power, inv_pow]

variable {n : ℕ}

/-- Specializing J at q and t⁻¹ in its polynomial lift agrees with the involution
inverting t on the coefficient field. -/
theorem macdonaldJAt_inversion (μ : Nat.Partition n) :
    macdonaldJAt μ q t⁻¹ = coefficientTInversion (macdonaldJ μ) := by
  have he : evalParameters q t⁻¹ =
      tInversion.toRingEquiv.toRingHom.comp (evalParameters q t) :=
    RingHom.ext evalParameters_inversion
  rw [← macdonaldJAt_parameters, macdonaldJAt, macdonaldJAt, coefficientTInversion_apply,
    mapCoefficients_comp, he]

/-- H̃μ[X;q,t] in terms of the original J, with its coefficients evaluated
at (q,t⁻¹) and its alphabet replaced by X/(1−t⁻¹). -/
theorem modifiedMacdonald_plethysm (μ : Nat.Partition n) :
    modifiedMacdonald μ = t ^ QtKostka.rowMoment μ •
      plethysm (macdonaldJAt μ q t⁻¹) ((1 - t⁻¹)⁻¹ • powerSum RationalFunction 1) := by
  rw [rowMoment_eq_sum_cells, plethysm, plethysmRight_inverse_one_minus_inverted_t,
    AlgEquiv.coe_toAlgHom, macdonaldJAt_inversion, modifiedMacdonald_eq_macdonaldJ]

/-- The original Macdonald positivity expansion in the Schur functions
at the plethystic alphabet (1−t)X. -/
theorem macdonaldJ_kostka_plethysm (μ : Nat.Partition n) :
    ∃ K : Nat.Partition n → NaturalParameterPolynomial, macdonaldJ μ =
      ∑ τ : Nat.Partition n, naturalParameterEmbedding (K τ) •
        plethysm (schur RationalFunction τ) ((1-t) • powerSum RationalFunction 1) := by
  obtain ⟨K,hK⟩ := macdonaldJ_kostka_expansion μ
  refine ⟨K, ?_⟩
  simpa only [plethysm, t, plethysmRight_oneMinusParameter,
    oneMinusParameter_eq_differenceAlphabet] using hK

/-- At t=qᵏ the modified form first specializes and then receives the virtual
alphabet (qᵏ−1)X. The resulting numerator is the normalized integral numerator. -/
theorem modifiedMacdonaldAt_plethysm {k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    plethysm (modifiedMacdonaldAt μ q (q^k)) ((q^k-1) • powerSum RationalFunction 1) =
      q^(k * rowWeight (YoungDiagram.ofPartition μ)) • macdonaldJAt μ q ((q^k)⁻¹) := by
  rw [plethysm, plethysmRight_q_power_minus_one, modifiedMacdonaldAt_q_power μ hk]

end LeanSF.HKOYEPositivity
