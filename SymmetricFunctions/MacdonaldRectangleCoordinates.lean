module

public import SymmetricFunctions.MacdonaldRectangleProducts

import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Reflection of Schur coefficients in a common rectangle -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K L : Type*} [Field K] [Field L] {N w m n : ℕ}
  {μ : Nat.Partition n} {ν : Nat.Partition m} {P : MvPolynomial (Fin N) K}

/-- Any sufficiently large finite set of exponents computes the reflection. -/
theorem reflect_eq_sum (w : ℕ) {S : Finset (Fin N →₀ ℕ)} (h : P.support ⊆ S) :
    reflect w P = ∑ d ∈ S, monomial (reflectExp w d) (P.coeff d) := by
  apply Finset.sum_subset h
  intro d _ hd
  rw [mem_support_iff, not_not] at hd
  rw [hd, map_zero]

/-- Reflection is a linear operation, including on a sum with coefficient cancellations. -/
noncomputable def reflectLinear (K : Type*) [Field K] (N w : ℕ) :
    MvPolynomial (Fin N) K →ₗ[K] MvPolynomial (Fin N) K where
  toFun := reflect w
  map_add' P Q := by
    rw [reflect_eq_sum w (show (P+Q).support ⊆ P.support ∪ Q.support from support_add),
      reflect_eq_sum w (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
      reflect_eq_sum w (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right)]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' z P := by
    rw [reflect_eq_sum w (show (z • P).support ⊆ P.support from support_smul)]
    simp only [reflect, RingHom.id_apply, Finset.smul_sum, coeff_smul, smul_monomial]

open CoefficientField SymmetricFunction

/-- Schur polynomial vanishing in too few variables, from the lower monomial flag. -/
theorem schur_zero_short (N : ℕ) (μ : Nat.Partition n) (h : N < partitionLength μ) :
    finiteSchur RationalFunction N μ = 0 := by
  rw [← specialize_schur, ← schurBasis_coe]
  change homogeneousPolynomialSpecialize RationalFunction N n (schurBasis RationalFunction n μ) = 0
  rw [← (monomialBasis RationalFunction n).sum_repr (schurBasis RationalFunction n μ)]
  simp only [map_sum, map_smul, homogeneousPolynomialSpecialize_monomialBasis]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : (monomialBasis RationalFunction n).repr (schurBasis RationalFunction n μ) a = 0
  · rw [ha, zero_smul]
  have hh := partitionDominanceLE_length a μ (schurBasis_lower μ a ha)
  rw [finite_msymm_zero_of_length N a (h.trans_le hh), smul_zero]

/-- The reflected alternant coefficient functional. -/
noncomputable def reflectedCoordinate (N w : ℕ) (ν : Nat.Partition m) :
    MvPolynomial (Fin N) RationalFunction →ₗ[RationalFunction] RationalFunction where
  toFun P := (reflectLinear RationalFunction N w P * staircaseAlternant RationalFunction N).coeff
    (alphabetExponent (partitionAlternantExponent ν N))
  map_add' P Q := by simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' z P := by simp only [map_smul, smul_mul_assoc, coeff_smul, RingHom.id_apply]

/-- At a Schur label the reflected coefficient picks out exactly its complement. -/
theorem reflectedCoordinate_schur (h : RectangleComplement N w μ ν)
    (x : Nat.Partition n) (hw : partitionPaddedRow x 0 ≤ w) :
    reflectedCoordinate N w ν (finiteSchur RationalFunction N x) = if μ = x then 1 else 0 := by
  by_cases hl : partitionLength x ≤ N
  · obtain ⟨y,hy⟩ := exists_rectangleComplement x hl hw h.area
    change (reflect w _ * _).coeff _ = _
    rw [reflect_schur hy, ← specialize_schur, ← hallForm_schur_eq_alternant_coefficient _ _ _ h.2.1,
      hallForm_schur_schur]
    have he : ν = y ↔ μ = x :=
      ⟨by rintro rfl; exact h.symm.unique hy.symm, by rintro rfl; exact h.unique hy⟩
    simp only [he]
  · have hn : μ ≠ x := by rintro rfl; exact hl h.1
    rw [schur_zero_short _ _ (lt_of_not_ge hl), map_zero, ite_eq_right hn]

/-- On ordinary Macdonald polynomials the coefficient at the complementary
exponent agrees with the original Schur coordinate. -/
theorem reflectedCoordinate_macdonald (h : RectangleComplement N w μ ν)
    (x : Nat.Partition n) (hw : partitionPaddedRow x 0 ≤ w) :
    reflectedCoordinate N w ν (finiteMacdonaldP N x) =
      hallForm RationalFunction (schur RationalFunction μ) (macdonaldP x) := by
  let f := homogeneousMacdonaldP x
  have he := congrArg ((reflectedCoordinate N w ν).comp
    (homogeneousPolynomialSpecialize RationalFunction N n))
    ((schurBasis RationalFunction n).sum_repr f)
  simp only [LinearMap.comp_apply, map_sum, map_smul, homogeneousPolynomialSpecialize_apply,
    schurBasis_coe, specialize_schur, smul_eq_mul] at he
  change reflectedCoordinate N w ν (specialize RationalFunction N f.val).val =
    hallForm RationalFunction (schur RationalFunction μ) f.val
  rw [← he, hallForm_schur_eq_schurCoeff, Finset.sum_eq_single μ]
  · rw [reflectedCoordinate_schur h _ (h.width 0), ite_eq_left rfl, mul_one]
  · intro a _ hne
    by_cases hz : (schurBasis RationalFunction n).repr f a = 0
    · rw [hz, zero_mul]
    have ha := (monomial_schur_lower_iff x f).mp (macdonaldP_dominance x) a hz 1
    simp only [partitionRowPrefix_succ, partitionRowPrefix_zero, zero_add] at ha
    rw [reflectedCoordinate_schur h a (ha.trans hw), ite_eq_right hne.symm, mul_zero]
  · simp

end LeanSF.FiniteKernel.Prefix

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel.Prefix

/-- Reflecting both labels in the same rectangle preserves the ordinary
Macdonald-to-Schur coordinate, even when the two areas differ. -/
theorem macdonaldP_complement_schur {N w m n : ℕ} {μ ν : Nat.Partition n}
    {x y : Nat.Partition m} (h : RectangleComplement N w μ x) (h' : RectangleComplement N w ν y) :
    hallForm RationalFunction (macdonaldP μ) (schur RationalFunction ν) =
      hallForm RationalFunction (macdonaldP x) (schur RationalFunction y) := by
  rw [(hallForm_isSymm RationalFunction).eq, ← reflectedCoordinate_macdonald h' μ (h.width 0),
    (hallForm_isSymm RationalFunction).eq, hallForm_schur_eq_alternant_coefficient _ _ _ h'.2.1]
  change (reflect w (finiteMacdonaldP N μ) * _).coeff _ = _
  rw [reflect_macdonald h]
  rfl

end LeanSF.CoefficientField
