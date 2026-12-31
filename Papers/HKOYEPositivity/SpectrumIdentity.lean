module

public import Papers.HKOYEPositivity.ElementaryCharacter
public import Papers.HKOYEPositivity.IntegralCoordinates
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Recognition of an integral Macdonald row in elementary coordinates

Elementary support above the conjugate shape gives the lower Schur flag.
The power-product equations supply the opposite flag after Macdonald
scaling. Injectivity of parameter realization recovers polynomial equality
before any dependent specialization.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

open SymmetricFunction CoefficientField

/-- Triangular support, hook normalization, and the power-product identities
on all partition words of a single degree. -/
def Identifies (n : ℕ) (A : Shape → Shape → Poly) : Prop :=
  (∀ μ ∈ partitionLists n, ∀ lam ∈ partitionLists n,
    A μ lam ≠ 0 → Dominates lam (transposeShape μ)) ∧
  (∀ μ ∈ partitionLists n, A μ (transposeShape μ) = hooks μ) ∧
  (∀ μ ∈ partitionLists n, ∀ ρ ∈ partitionLists n,
    powerFactors ρ * ((partitionLists n).map fun lam =>
      constant (integerWeight ρ lam) * A μ lam).sum =
    constant (powerSign n ρ) * exchange (powerFactors ρ * ((partitionLists n).map fun lam =>
      constant (integerWeight ρ lam) * A (transposeShape μ) lam).sum))

variable {n : ℕ} {A : Shape → Shape → Poly}

/-- Realize a candidate row in the homogeneous elementary basis. -/
noncomputable def packet (A : Shape → Shape → Poly) (μ : Nat.Partition n) :
    homogeneousSubmodule RationalFunction n :=
  ∑ lam : Nat.Partition n, realize (A (partitionRows μ) (partitionRows lam)) •
    elementaryBasis RationalFunction n lam

/-- Realizing a row retains its given elementary coordinates. -/
theorem packet_repr (A : Shape → Shape → Poly) (μ lam : Nat.Partition n) :
    (elementaryBasis RationalFunction n).repr (packet A μ) lam =
      realize (A (partitionRows μ) (partitionRows lam)) := by
  classical
  simp [packet, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- In a nonzero Schur summand the elementary shape is between two conjugates. -/
theorem Identifies.interval (ha : Identifies n A) (μ ν lam : Nat.Partition n)
    (h : (kostkaNumber ν.conjugate lam : RationalFunction) *
      (elementaryBasis RationalFunction n).repr (packet A μ) lam ≠ 0) :
    partitionDominanceLE μ.conjugate lam ∧ partitionDominanceLE lam ν.conjugate := by
  rw [packet_repr] at h
  have ht : A (partitionRows μ) (partitionRows lam) ≠ 0 :=
    fun he => h (by rw [he, map_zero, mul_zero])
  have hk : kostkaNumber ν.conjugate lam ≠ 0 :=
    fun he => h (by rw [he, Nat.cast_zero, zero_mul])
  have hs := ha.1 _ (partitionRows_mem μ) _ (partitionRows_mem lam) ht
  rw [transposeShape_rows, dominance_eq] at hs
  exact ⟨hs, QtKostka.kostkaCount_dominance hk⟩

/-- At the Schur diagonal only the conjugate elementary shape contributes. -/
theorem Identifies.lead (ha : Identifies n A) (μ : Nat.Partition n) :
    hallForm RationalFunction (packet A μ).val (schur RationalFunction μ) =
      macdonaldC μ := by
  classical
  rw [schur_eq_kostka_sum, Finset.sum_eq_single μ.conjugate]
  · have hk : kostkaNumber μ.conjugate μ.conjugate = 1 :=
      QtKostka.kostkaCount_self μ.conjugate
    rw [hk, Nat.cast_one, one_mul, packet_repr, ← transposeShape_rows,
      ha.2.1 _ (partitionRows_mem μ), realize_hooks]
  · intro lam _ hne
    by_contra h
    obtain ⟨hl,hu⟩ := ha.interval μ μ lam h
    exact hne (partitionDominanceLE_antisymm hu hl)
  · simp

/-- The realized candidate is in the lower Schur flag. -/
theorem Identifies.lower (ha : Identifies n A) (μ ν : Nat.Partition n)
    (h : hallForm RationalFunction (packet A μ).val (schur RationalFunction ν) ≠ 0) :
    partitionDominanceLE ν μ := by
  rw [schur_eq_kostka_sum] at h
  by_contra hn
  refine h (Finset.sum_eq_zero fun lam _ => ?_)
  by_contra he
  obtain ⟨hl,hu⟩ := ha.interval μ ν lam he
  exact hn ((partitionDominanceLE_conjugate_iff _ _).mpr
    (partitionDominanceLE_trans hl hu))

/-- The power-product coordinate is the integer character sum. -/
theorem packet_power (A : Shape → Shape → Poly) (hn : n ≤ 11) (μ ρ : Nat.Partition n) :
    hallForm RationalFunction (packet A μ).val (powerProduct RationalFunction ρ) =
      realize ((partitionLists n).map fun lam =>
        constant (integerWeight (partitionRows ρ) lam) * A (partitionRows μ) lam).sum := by
  rw [← sum_partitionLists, map_sum, packet, Submodule.coe_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Submodule.coe_smul, elementaryBasis_eq_product, map_smul, LinearMap.smul_apply,
    smul_eq_mul, map_mul, realize_constant, integerWeight_eq hn, mul_comm]

/-- The cleared polynomial equations become the parameter-swap identities
in the independent rational function field. -/
theorem Identifies.exchange_eq (ha : Identifies n A) (hn : n ≤ 11) (μ ρ : Nat.Partition n) :
    (ρ.parts.map macdonaldFactor).prod *
      hallForm RationalFunction (packet A μ).val (powerProduct RationalFunction ρ) =
      (-1 : RationalFunction) ^ (n - partitionLength ρ) *
        parameterSwap (hallForm RationalFunction (packet A μ.conjugate).val
          (powerProduct RationalFunction ρ)) := by
  have hx := congrArg realize (ha.2.2 _ (partitionRows_mem μ) _ (partitionRows_mem ρ))
  rw [transposeShape_rows, map_mul, realize_powerFactors, map_mul, realize_constant,
    realize_exchange, map_mul, realize_powerFactors, map_mul, map_multiset_prod,
    Multiset.map_map, powerSign, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← packet_power A hn, ← packet_power A hn] at hx
  have hl : (partitionRows ρ).length = partitionLength ρ := by
    rw [partitionRows, YoungDiagram.length_rowLens]
    rfl
  simp only [Function.comp_def, map_sub, map_pow, map_one, parameterSwap_q, hl] at hx
  have ht : (ρ.parts.map (fun i => 1 - t ^ i)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp h
    exact one_sub_parameter_pow_ne_zero 1 i (ρ.parts_pos hi) he
  rw [show (ρ.parts.map macdonaldFactor).prod =
      (ρ.parts.map (fun i => 1 - q ^ i)).prod / (ρ.parts.map (fun i => 1 - t ^ i)).prod from
        Multiset.prod_map_div, div_mul_eq_mul_div, div_eq_iff ht, hx]
  ac_rfl

/-- Macdonald scaling and the swapped conjugate row agree on power products. -/
theorem Identifies.scale_power (ha : Identifies n A) (hn : n ≤ 11) (μ ρ : Nat.Partition n) :
    hallForm RationalFunction (macdonaldScale (packet A μ).val) (powerProduct RationalFunction ρ) =
      hallForm RationalFunction (coefficientSwap (omega RationalFunction (packet A μ.conjugate).val))
        (powerProduct RationalFunction ρ) := by
  have hp : IsHomogeneous (powerProduct RationalFunction ρ) n := by
    rw [← powerBasis_eq_product]
    exact (powerBasis RationalFunction n ρ).property
  have he := hallForm_coefficientSwap
    (omega_isHomogeneous _ (packet A μ.conjugate).property) hp
  rw [coefficientSwap_powerProduct, hallForm_omega_adjoint, omega_powerProduct, map_smul,
    smul_eq_mul, map_mul, map_pow, map_neg, map_one] at he
  rw [he, ← macdonaldForm_apply, macdonaldForm_isSymm.eq, macdonaldForm_apply,
    macdonaldScale_powerProduct, map_smul, LinearMap.smul_apply, smul_eq_mul,
    (hallForm_isSymm RationalFunction).eq (powerProduct _ ρ), ha.exchange_eq hn]

/-- Expand Schur functions in power products to transfer the other flag. -/
theorem Identifies.scale_schur (ha : Identifies n A) (hn : n ≤ 11) (μ ν : Nat.Partition n) :
    hallForm RationalFunction (macdonaldScale (packet A μ).val) (schur RationalFunction ν) =
      parameterSwap (hallForm RationalFunction (packet A μ.conjugate).val
        (schur RationalFunction ν.conjugate)) := by
  rw [← hallForm_swap_omega_schur (packet A μ.conjugate).property]
  have hs := congrArg (fun f : homogeneousSubmodule RationalFunction n => f.val)
    ((powerBasis RationalFunction n).sum_repr
      ⟨_, schur_isHomogeneous RationalFunction ν⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, powerBasis_eq_product] at hs
  rw [← hs]
  simp only [map_sum, map_smul, ha.scale_power hn]

/-- The row determined by these relations is the ordinary integral form. -/
theorem Identifies.packet_eq (ha : Identifies n A) (hn : n ≤ 11) (μ : Nat.Partition n) :
    (packet A μ).val = macdonaldJ μ := by
  apply macdonaldJ_unique_of_hall μ _ (packet A μ).property (ha.lead μ) (ha.lower μ)
  intro ν h
  rw [ha.scale_schur hn] at h
  exact (partitionDominanceLE_conjugate_iff _ _).mpr (ha.lower μ.conjugate ν.conjugate
    (fun he => h (by rw [he, map_zero])))

/-- Identify all polynomial coordinates of the candidate with the corresponding
elementary coefficients of the integral form at independent parameters. -/
theorem Identifies.eq (ha : Identifies n A) (hn : n ≤ 11) (μ ν : Nat.Partition n) :
    A (partitionRows μ) (partitionRows ν) = elementaryPolynomial μ ν := by
  apply realize_injective
  have h : packet A μ = ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ :=
    Subtype.ext (ha.packet_eq hn μ)
  rw [elementaryPolynomial_realize, ← h, packet_repr]

end LeanSF.HKOYEPositivity.Certificate.Spectrum
