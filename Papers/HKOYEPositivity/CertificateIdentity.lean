module

public import Papers.HKOYEPositivity.CharacterStep
public import Papers.HKOYEPositivity.CertificateShape

/-! # The checked rows give the actual integral Macdonald functions

Use the lower Schur flag, the hook diagonal, and a second flag after
the Macdonald scaling. The second flag follows from the power-product
pairings in the checked table and Schur transposition.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate

open SymmetricFunction CoefficientField

/-- Common denominator for the row of shape μ. -/
def denom {n : ℕ} (μ : Nat.Partition n) : ℕ :=
  ((tableByDegree n).row (partitionRows μ)).denominator

/-- The numerator is an integer polynomial in the independent q and t. -/
noncomputable def numerator {n : ℕ} (μ ν : Nat.Partition n) : Poly :=
  ((tableByDegree n).row (partitionRows μ)).coeff (partitionRows ν)

/-- A symmetric function over the field with the row denominator removed. -/
noncomputable def candidate {n : ℕ} (μ : Nat.Partition n) : Symmetric :=
  ∑ ν : Nat.Partition n,
    ((denom μ : RationalFunction)⁻¹ * realize (numerator μ ν)) • schur RationalFunction ν

theorem denom_ne_zero {n : ℕ} (hn : n ≤ 9) (μ : Nat.Partition n) :
    (denom μ : RationalFunction) ≠ 0 :=
  Nat.cast_ne_zero.mpr ((table_checked hn).denominator_pos (table_mem hn μ)).ne'

theorem denom_conjugate {n : ℕ} (hn : n ≤ 9) (μ : Nat.Partition n) :
    denom μ = denom μ.conjugate := by
  simpa only [denom, transposeShape_rows] using
    (table_checked hn).denominator_eq (table_mem hn μ)

theorem candidate_homogeneous {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (candidate μ) n := by
  change candidate μ ∈ homogeneousSubmodule RationalFunction n
  apply Submodule.sum_mem
  exact fun ν _ => Submodule.smul_mem _ _ (schur_isHomogeneous RationalFunction ν)

theorem candidate_schur {n : ℕ} (μ ν : Nat.Partition n) :
    hallForm RationalFunction (candidate μ) (schur RationalFunction ν) =
      (denom μ : RationalFunction)⁻¹ * realize (numerator μ ν) := by
  classical
  simp only [candidate, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hallForm_schur_schur, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem candidate_lead {n : ℕ} (hn : n ≤ 9) (μ : Nat.Partition n) :
    hallForm RationalFunction (candidate μ) (schur RationalFunction μ) = macdonaldC μ := by
  rw [candidate_schur, numerator, (table_checked hn).diagonal (table_mem hn μ), map_mul,
    realize_constant, realize_hooks, Int.cast_natCast]
  exact inv_mul_cancel_left₀ (denom_ne_zero hn μ) _

theorem candidate_lower {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n)
    (h : hallForm RationalFunction (candidate μ) (schur RationalFunction ν) ≠ 0) :
    partitionDominanceLE ν μ := by
  rw [← dominance_eq]
  by_contra ho
  exact h (by rw [candidate_schur, numerator,
    (table_checked hn).triangular (table_mem hn μ) ho, map_zero, mul_zero])

theorem candidate_power {n : ℕ} (hn : n ≤ 9) (μ ρ : Nat.Partition n) :
    hallForm RationalFunction (candidate μ) (powerProduct RationalFunction ρ) =
      (denom μ : RationalFunction)⁻¹ *
        realize ((tableByDegree n).pairing (partitionRows μ) (partitionRows ρ)) := by
  rw [candidate, table_pairing hn, map_sum, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, realize_constant,
    chi_eq_hall hn, (hallForm_isSymm RationalFunction).eq (schur _ ν)]
  unfold numerator
  ac_rfl

/-- Restoring the denominator converts the integer polynomial identity
to the identity of power-product coordinates in the parameter field. -/
theorem candidate_exchange {n : ℕ} (hn : n ≤ 9) (μ ρ : Nat.Partition n) :
    (ρ.parts.map macdonaldFactor).prod *
      hallForm RationalFunction (candidate μ) (powerProduct RationalFunction ρ) =
      (-1 : RationalFunction) ^ (n - partitionLength ρ) *
        parameterSwap (hallForm RationalFunction (candidate μ.conjugate)
          (powerProduct RationalFunction ρ)) := by
  have hx := congrArg realize
    ((table_checked hn).omega_eq (table_mem hn μ) (table_mem hn ρ))
  rw [transposeShape_rows, map_mul, realize_powerFactors, map_mul, realize_constant,
    realize_exchange, map_mul, realize_powerFactors, map_mul, map_multiset_prod,
    Multiset.map_map, powerSign, Int.cast_pow, Int.cast_neg, Int.cast_one] at hx
  simp only [Function.comp_def, map_sub, map_pow, map_one, parameterSwap_q,
    partitionRows, YoungDiagram.length_rowLens] at hx
  have ht : (ρ.parts.map (fun i => 1 - t ^ i)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp h
    exact one_sub_parameter_pow_ne_zero 1 i (ρ.parts_pos hi) he
  rw [candidate_power hn, candidate_power hn, denom_conjugate hn μ, map_mul, map_inv₀,
    map_natCast, show (ρ.parts.map macdonaldFactor).prod =
      (ρ.parts.map (fun i => 1 - q ^ i)).prod / (ρ.parts.map (fun i => 1 - t ^ i)).prod from
        Multiset.prod_map_div, div_mul_eq_mul_div, div_eq_iff ht, mul_left_comm]
  rw [partitionRows, partitionRows, partitionRows, hx, partitionLength]
  ac_rfl

theorem scaled_candidate_power {n : ℕ} (hn : n ≤ 9) (μ ρ : Nat.Partition n) :
    hallForm RationalFunction (macdonaldScale (candidate μ)) (powerProduct RationalFunction ρ) =
      hallForm RationalFunction (coefficientSwap (omega RationalFunction (candidate μ.conjugate)))
        (powerProduct RationalFunction ρ) := by
  have hp : IsHomogeneous (powerProduct RationalFunction ρ) n := by
    rw [← powerBasis_eq_product]
    exact (powerBasis RationalFunction n ρ).property
  have he := hallForm_coefficientSwap
    (omega_isHomogeneous _ (candidate_homogeneous μ.conjugate)) hp
  rw [coefficientSwap_powerProduct, hallForm_omega_adjoint, omega_powerProduct, map_smul,
    smul_eq_mul, map_mul, map_pow, map_neg, map_one] at he
  rw [he, ← macdonaldForm_apply, macdonaldForm_isSymm.eq, macdonaldForm_apply,
    macdonaldScale_powerProduct, map_smul, LinearMap.smul_apply, smul_eq_mul,
    (hallForm_isSymm RationalFunction).eq (powerProduct _ ρ), candidate_exchange hn]

theorem scaled_candidate_schur {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    hallForm RationalFunction (macdonaldScale (candidate μ)) (schur RationalFunction ν) =
      parameterSwap (hallForm RationalFunction (candidate μ.conjugate)
        (schur RationalFunction ν.conjugate)) := by
  rw [← hallForm_swap_omega_schur (candidate_homogeneous μ.conjugate)]
  have hs := congrArg (fun f : homogeneousSubmodule RationalFunction n => f.val)
    ((powerBasis RationalFunction n).sum_repr
      ⟨_, schur_isHomogeneous RationalFunction ν⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, powerBasis_eq_product] at hs
  rw [← hs]
  simp only [map_sum, map_smul, scaled_candidate_power hn]

/-- The two flags and the diagonal identify each row independently.
This equality is with the ordinary integral form defined from monic P. -/
theorem candidate_eq_macdonaldJ {n : ℕ} (hn : n ≤ 9) (μ : Nat.Partition n) :
    candidate μ = macdonaldJ μ := by
  apply macdonaldJ_unique_of_hall μ _ (candidate_homogeneous μ)
    (candidate_lead hn μ) (candidate_lower hn μ)
  intro ν h
  rw [scaled_candidate_schur hn] at h
  have ht := candidate_lower hn μ.conjugate ν.conjugate
    (fun he => h (by rw [he, map_zero]))
  simpa only [Nat.Partition.conjugate_conjugate] using partitionDominanceLE_conjugate ht

/-- The actual Schur coefficient represented by each numerator, including
the implicit zero entries. -/
theorem table_schur {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) =
      (denom μ : RationalFunction)⁻¹ * realize (numerator μ ν) := by
  rw [← candidate_eq_macdonaldJ hn]
  exact candidate_schur μ ν

end LeanSF.HKOYEPositivity.Certificate
