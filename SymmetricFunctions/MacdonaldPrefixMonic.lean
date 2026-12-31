module

public import SymmetricFunctions.MacdonaldPrefixSeparation
public import SymmetricFunctions.MacdonaldPrefixSupport
public import SymmetricFunctions.MacdonaldFullColumn
public import SymmetricFunctions.FiniteSchurDifference
public import SymmetricFunctions.FiniteClearingBaseChange

import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Finite Schur and Macdonald vectors in the prefix equation -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

open CoefficientField SymmetricFunction

variable {N r s m n p : ℕ}

/-- The lower monomial flag gives simultaneous degree bounds on all subsets. -/
theorem dominated_specialize (N : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : ∀ ν, (monomialBasis RationalFunction n).repr f ν ≠ 0 → partitionDominanceLE ν μ) :
    Dominated μ (homogeneousPolynomialSpecialize RationalFunction N n f) := by
  intro S
  rw [← (monomialBasis RationalFunction n).sum_repr f]
  simp only [map_sum, map_smul, homogeneousPolynomialSpecialize_monomialBasis]
  apply weightedTotalDegree_sum_le
  intro ν _
  by_cases h : (monomialBasis RationalFunction n).repr f ν = 0
  · simp [h, weightedTotalDegree_zero]
  rw [Algebra.smul_def, algebraMap_eq]
  exact (weightedTotalDegree_C_mul_le _ _ _ _).trans
    ((weightedDegree_msymm_subset_le _ _ ν S _ le_rfl).trans (hf ν h _))

/-- Read a monomial coordinate at the padded row exponent. -/
theorem coeff_rows {μ : Nat.Partition n} (h : partitionLength μ ≤ N)
    (f : homogeneousSubmodule RationalFunction n) :
    (homogeneousPolynomialSpecialize RationalFunction N n f).coeff (rows N μ) =
      (monomialBasis RationalFunction n).repr f μ := by
  have hh : rows N μ = (partitionFiniteSym N μ h).val.toFinsupp :=
    Finsupp.ext fun i => (partitionFiniteSym_exponent N μ h i).symm
  rw [hh, homogeneousPolynomialSpecialize_coeff_shape]

/-- Finite Schur vectors form a monic family for the reciprocal parameters. -/
theorem regular_schur (N : ℕ) (μ : Nat.Partition n) (h : partitionLength μ ≤ N) :
    Regular q q⁻¹ μ (finiteSchur RationalFunction N μ) := by
  have he : finiteSchur RationalFunction N μ =
      homogeneousPolynomialSpecialize RationalFunction N n (schurBasis RationalFunction n μ) := by
    rw [← specialize_schur, ← schurBasis_coe]
    rfl
  refine ⟨he.symm ▸ dominated_specialize N μ _ (schurBasis_lower μ), ?_, ?_⟩
  · rw [he, coeff_rows h, ← monomial_schur_lower_leading μ _ (schurBasis_lower μ),
      Module.Basis.repr_self_apply, ite_eq_left rfl]
  · have hq : q ≠ 0 := parameter_ne_zero 0
    have hq' : q ≠ 1 := by simpa using q_pow_ne_one 1 Nat.one_pos
    apply equation_of_cleared (by simpa using hq' : q⁻¹ ≠ 1)
    have hh := clearedDifferenceAction_finiteSchur RationalFunction μ h q q⁻¹ (mul_inv_cancel₀ hq)
    have ht : ∑ i, q ^ partitionAlternantExponent μ N i =
        q^(N-1) * spectrum q q⁻¹ (rows N μ) := (spectrum_reciprocal _).symm
    rw [ht, inv_pow q (N-1), mul_assoc (1-q⁻¹), ← mul_assoc ((q ^ (N-1))⁻¹), inv_mul_cancel₀
      (pow_ne_zero _ hq), one_mul] at hh
    exact hh

/-- Before inverting t, the finite unnormalized vector solves the independent
parameter equation. -/
theorem equation_parameterDual (N : ℕ) (μ : Nat.Partition n) (h : partitionLength μ ≤ N) :
    Equation q (spectrum q t (rows N μ)) (den RationalFunction N) (wt t)
      (homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ)) := by
  have ht : t ≠ 1 := by simpa using t_pow_ne_one 1 Nat.one_pos
  apply equation_of_cleared ht
  let P := homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ)
  have he := finiteMacdonaldDifference_parameterDualMacdonald 0 N n μ
  have hh := finiteMacdonaldDifference_cleared (Fin N) 0 P (C (partitionCandidateEigenvalue μ) * P)
    (by rw [map_mul, aeval_C]; exact he)
  have hs : partitionCandidateEigenvalue μ = t ^ N + (1-t) * spectrum q t (rows N μ) := by
    rw [partitionCandidateEigenvalue_eq_sum_rows μ N h, spectrum]
    rw [← Fin.sum_univ_eq_sum_range (fun i => t ^ i * q ^ partitionPaddedRow μ i) N]
    rfl
  rw [hs, mul_left_comm] at hh
  exact hh.symm

/-- Solutions are stable under multiplication by a scalar. -/
theorem Equation.scale {K : Type*} [Field K] {a b c : K} {P : MvPolynomial (Fin N) K}
    (h : Equation a c (den K N) (wt b) P) (z : K) :
    Equation a c (den K N) (wt b) (z • P) := by
  unfold Equation at *
  simp only [map_smul, mul_smul_comm, ← Finset.smul_sum, h]

/-- Simultaneous base change of both spectral parameters. -/
theorem Equation.map {K L : Type*} [Field K] [Field L] {a b : K} {P : MvPolynomial (Fin N) K}
    {e : Fin N → ℕ} (h : Equation a (spectrum a b e) (den K N) (wt b) P) (φ : K →+* L) :
    Equation (φ a) (spectrum (φ a) (φ b) e) (den L N) (wt (φ b)) (MvPolynomial.map φ P) := by
  unfold Equation den wt spectrum at h ⊢
  simpa only [map_sum, map_mul, map_C, map_pow, map_clearedDifferenceWeight_X,
    map_variableRescale, map_commonDifferenceDenominator_X] using congrArg (MvPolynomial.map φ) h

/-- The actual monic P is regular with the shift parameter t inverted. -/
theorem regular_macdonald (N : ℕ) (μ : Nat.Partition n) (h : partitionLength μ ≤ N) :
    Regular q t⁻¹ μ (finiteMacdonaldP N μ) := by
  refine ⟨?_, ?_, ?_⟩
  · change Dominated μ (homogeneousPolynomialSpecialize RationalFunction N n (homogeneousMacdonaldP μ))
    exact dominated_specialize N μ (homogeneousMacdonaldP μ) (macdonaldP_dominance μ)
  · change (homogeneousPolynomialSpecialize RationalFunction N n (homogeneousMacdonaldP μ)).coeff (rows N μ) = 1
    exact (coeff_rows h (homogeneousMacdonaldP μ)).trans (macdonaldP_monic μ)
  · rw [finiteMacdonaldP_eq_map]
    apply Equation.scale
    have he := equation_parameterDual N μ h
    have hh := he.map tInversion.toRingHom
    rw [show tInversion.toRingHom q = q from tInversion_q,
      show tInversion.toRingHom t = t⁻¹ from tInversion_t] at hh
    exact hh

/-- Inverting the second independent parameter preserves separation. -/
theorem separates_macdonald (N : ℕ) (μ : Nat.Partition n) : Separates q t⁻¹ N μ := by
  intro d hd he
  apply separates_independent N μ d hd
  have hh := congrArg tInversion he
  simpa only [spectrum, map_sum, map_mul, map_pow, map_inv₀, tInversion_t, tInversion_q, inv_inv]
    using hh

end LeanSF.FiniteKernel.Prefix
