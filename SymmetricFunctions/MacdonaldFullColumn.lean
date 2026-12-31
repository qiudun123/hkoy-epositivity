module

public import SymmetricFunctions.MacdonaldDualCauchy
public import SymmetricFunctions.StaircaseEvaluation
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Full columns in finite ordinary and integral Macdonald polynomials -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Appending a full column increases every alternant exponent by one. -/
theorem partitionColumnShift_alternantExponent (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (i : Fin N) :
    partitionAlternantExponent (partitionColumnShift N μ hμ) N i =
      partitionAlternantExponent μ N i + 1 := by
  rw [partitionAlternantExponent, partitionAlternantExponent, partitionColumnShift_row]
  omega

/-- In exactly N variables, the column factors out of the Schur alternant. -/
theorem finiteSchur_fullColumn (R : Type*) [CommRing R] [IsDomain R]
    (N : ℕ) {n : ℕ} (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N) :
    finiteSchur R N (partitionColumnShift N μ hμ) =
      (∏ j : Fin N, MvPolynomial.X j) * finiteSchur R N μ := by
  have hne : staircaseAlternant R N ≠ 0 :=
    AlphabetSeries.powerAlternant_ne_zero R _ (fun _ _ h => Fin.rev_strictAnti h)
  apply mul_right_cancel₀ hne
  rw [finiteSchur_mul_staircaseAlternant _ _ _ (by rw [partitionColumnShift_length]),
    mul_assoc, finiteSchur_mul_staircaseAlternant _ _ _ hμ, schurAlternant, schurAlternant,
    ← Matrix.det_mul_row]
  congr 1
  ext i j : 1
  simp only [AlphabetSeries.powerAlternantMatrix, Matrix.of_apply,
    partitionColumnShift_alternantExponent, pow_succ']

/-- The alternant coefficient functional separates all finite Schur functions
with at most N rows, even across different total degrees. -/
theorem finiteSchur_linearIndependent (R : Type*) [Field R] [Algebra ℚ R] (N : ℕ) :
    LinearIndependent R (fun i : (Σ n : ℕ, {μ : Nat.Partition n // partitionLength μ ≤ N}) =>
      finiteSchur R N i.2.val) := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  obtain ⟨n,μ,hμ⟩ := i
  have hc := congrArg (fun p : MvPolynomial (Fin N) R =>
    (p * staircaseAlternant R N).coeff (alphabetExponent (partitionAlternantExponent μ N))) ha
  simp only [Finset.sum_mul, smul_mul_assoc, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    zero_mul, AddMonoidAlgebra.coeff_zero, smul_eq_mul] at hc
  rw [Finset.sum_eq_single_of_mem ⟨n,μ,hμ⟩ hi] at hc
  · rw [← specialize_schur, ← hallForm_schur_eq_alternant_coefficient R μ N hμ,
      hallForm_schur_schur, ite_eq_left rfl, mul_one] at hc
    exact hc
  · rintro ⟨m,ν,hν⟩ _ hne
    rw [← specialize_schur, ← hallForm_schur_eq_alternant_coefficient R μ N hμ]
    refine mul_eq_zero_of_right _ ?_
    by_cases he : n = m
    · subst m
      rw [hallForm_schur_schur, ite_eq_right]
      intro h
      change μ = ν at h
      subst ν
      exact hne rfl
    exact hallForm_homogeneous_orthogonal R he (homogeneousSchur R μ) (homogeneousSchur R ν)

/-- Express finite P by the scaled finite eigenvector before inverting t. -/
theorem finiteMacdonaldP_eq_map (N : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    finiteMacdonaldP N μ = (tInversion (parameterDualLeading μ))⁻¹ •
      MvPolynomial.map tInversion.toRingHom
        (homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ)) := by
  rw [finiteMacdonaldP, macdonaldP, map_smul, coefficientTInversion_apply]
  change (tInversion (parameterDualLeading μ))⁻¹ •
    (specialize RationalFunction N (mapCoefficients tInversion.toRingHom
      (parameterDualMacdonaldBasis 0 n μ).val)).val = _
  rw [specialize_mapCoefficients]
  rfl

/-- The monic normalization makes the full-column proportionality scalar one. -/
theorem finiteMacdonaldP_fullColumn (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    finiteMacdonaldP N (partitionColumnShift N μ hμ) =
      (∏ j : Fin N, MvPolynomial.X j) * finiteMacdonaldP N μ := by
  obtain ⟨c,hc,h⟩ := finite_parameterDualMacdonald_fullColumn N n μ hμ
  have hlead := parameterDualLeading_fullColumn N μ hμ c h
  have hmul := congrArg (MvPolynomial.map tInversion.toRingHom) h
  rw [map_mul, map_prod, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    MvPolynomial.map_C] at hmul
  simp only [MvPolynomial.map_X] at hmul
  rw [finiteMacdonaldP_eq_map, finiteMacdonaldP_eq_map, mul_smul_comm, hmul, hlead,
    map_mul, mul_inv_rev, mul_smul]
  congr 1
  have hcancel (p : MvPolynomial (Fin N) RationalFunction) :
      (tInversion c)⁻¹ • (MvPolynomial.C (tInversion.toRingHom c) * p) = p := by
    rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
    exact inv_smul_smul₀ ((map_ne_zero tInversion).mpr hc) p
  exact (hcancel _).symm

/-- One step of the ordinary column rule preserves the Schur coordinate.
The alternant coefficient formula also accommodates alphabets smaller than n. -/
theorem macdonaldP_fullColumn_schur (N : ℕ) {n : ℕ} (μ ν : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N) :
    hallForm RationalFunction (macdonaldP (partitionColumnShift N μ hμ))
      (schur RationalFunction (partitionColumnShift N ν hν)) =
    hallForm RationalFunction (macdonaldP μ) (schur RationalFunction ν) := by
  have he : alphabetExponent (partitionAlternantExponent (partitionColumnShift N ν hν) N) =
      (∑ i : Fin N, Finsupp.single i 1) + alphabetExponent (partitionAlternantExponent ν N) := by
    ext i
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change partitionAlternantExponent _ _ i = 1 + partitionAlternantExponent _ _ i
    rw [partitionColumnShift_alternantExponent, add_comm]
  have hx : (∏ i : Fin N, MvPolynomial.X i : MvPolynomial (Fin N) RationalFunction) =
      MvPolynomial.monomial (∑ i : Fin N, Finsupp.single i 1) 1 :=
    (MvPolynomial.monomial_sum_one _ (fun i => Finsupp.single i 1)).symm
  rw [(hallForm_isSymm RationalFunction).eq, hallForm_schur_eq_alternant_coefficient _ _ N
      (by rw [partitionColumnShift_length]), he,
      (hallForm_isSymm RationalFunction).eq, hallForm_schur_eq_alternant_coefficient _ ν N hν]
  change (finiteMacdonaldP N (partitionColumnShift N μ hμ) * _).coeff _ = _
  rw [finiteMacdonaldP_fullColumn, hx, mul_assoc, MvPolynomial.coeff_monomial_mul, one_mul]
  rfl

/-- The new first column supplies the missing factors in the integral normalization. -/
theorem macdonaldC_fullColumn (N : ℕ) {n : ℕ} (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N) :
    macdonaldC (partitionColumnShift N μ hμ) =
      (∏ i ∈ Finset.range N, (1 - q ^ partitionPaddedRow μ i * t ^ (N-i))) * macdonaldC μ := by
  rw [macdonaldC, macdonaldC, partitionColumnShift_arm_leg_product
    (fun a l => 1 - q^a * t^(l+1)) N μ hμ]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [Nat.sub_add_cancel (show 1 ≤ N-i by omega)]

/-- The integral-form Schur coordinate gains precisely the N factors
coming from the new first column. -/
theorem macdonaldJ_fullColumn_schur (N : ℕ) {n : ℕ} (μ ν : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N) :
    hallForm RationalFunction (macdonaldJ (partitionColumnShift N μ hμ))
      (schur RationalFunction (partitionColumnShift N ν hν)) =
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) *
      ∏ i ∈ Finset.range N, (1 - q ^ partitionPaddedRow μ i * t ^ (N-i)) := by
  rw [macdonaldJ, macdonaldJ, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_smul, LinearMap.smul_apply, smul_eq_mul, macdonaldC_fullColumn,
    macdonaldP_fullColumn_schur, mul_assoc, mul_comm]

end LeanSF.CoefficientField
