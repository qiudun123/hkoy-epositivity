module

public import SymmetricFunctions.MacdonaldCharacterization
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Transposition of Schur functions over the Macdonald coefficient field -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Transfer the dual eigenbasis upper flag to the Schur basis. -/
theorem homogeneousOmega_schur_support {n : ℕ} (μ ν : Nat.Partition n)
    (hν : (schurBasis RationalFunction n).repr
      (homogeneousOmega RationalFunction n (schurBasis RationalFunction n μ)) ν ≠ 0) :
    partitionDominanceLE μ.conjugate ν := by
  let : PartialOrder (Nat.Partition n) :=
    @OrderDual.instPartialOrder (Nat.Partition n) (partitionDominanceOrder n)
  let f := schurBasis RationalFunction n μ
  let b := parameterDualMacdonaldBasis 0 n
  have hs : ∀ i, (schurBasis RationalFunction n).repr f i ≠ 0 → partitionDominanceLE i μ := by
    intro i hi
    by_cases h : μ = i
    · subst i
      exact partitionDominanceLE_refl _
    exact (hi (by rw [Module.Basis.repr_self_apply, ite_eq_right h])).elim
  have hb : ∀ i, b.repr f i ≠ 0 → partitionDominanceLE i μ :=
    (basis_upper_support_iff b (monomialBasis RationalFunction n)
      (fun i j => parameterDualMacdonald_q_support n j i)
      (fun i => isUnit_iff_ne_zero.mpr (parameterDualMacdonald_q_leading_ne_zero n i))
      {i | partitionDominanceLE i μ}
      (fun _ _ h h' => partitionDominanceLE_trans h' h) f).mpr
        ((monomial_schur_lower_iff μ f).mpr hs)
  refine schur_support_of_complete_support RationalFunction n μ.conjugate
    (homogeneousOmega RationalFunction n f) ?_ ν hν
  intro j hj
  by_contra h
  apply hj
  rw [← b.sum_repr f]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : b.repr f i = 0
  · rw [hi, zero_mul]
  refine mul_eq_zero_of_right _ ?_
  by_contra hn
  apply h
  apply partitionDominanceLE_trans (partitionDominanceLE_conjugate (hb i hi))
  apply orientedParameterDualMacdonald_omega_complete_support 0 n i j
  rw [orientedParameterDualMacdonaldBasis_zero]
  exact hn

/-- Hall isometry removes all strictly upper coefficients after transposition. -/
theorem homogeneousOmega_schur_line {n : ℕ} (μ : Nat.Partition n) :
    ∃ a : RationalFunction, a ^ 2 = 1 ∧
      homogeneousOmega RationalFunction n (schurBasis RationalFunction n μ) =
        a • schurBasis RationalFunction n μ.conjugate := by
  classical
  let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
  let b := schurBasis RationalFunction n
  let w := homogeneousOmega RationalFunction n
  let bad := Finset.univ.filter (fun i : Nat.Partition n =>
    ¬ ∃ a : RationalFunction, a ^ 2 = 1 ∧ w (b i) = a • b i.conjugate)
  by_contra hμ
  obtain ⟨i,hi⟩ := bad.exists_minimal ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hμ⟩⟩
  apply (Finset.mem_filter.mp hi.1).2
  have hw (j k : Nat.Partition n) : hallPairing n (w (b j)) (w (b k)) = if j = k then 1 else 0 := by
    rw [← hallForm_homogeneous]
    change hallForm RationalFunction (omega RationalFunction (b j).val)
      (omega RationalFunction (b k).val) = _
    rw [hallForm_omega_omega, hallForm_homogeneous]
    exact hallPairing_schurBasis n j k
  let a := b.repr (w (b i)) i.conjugate
  have he : w (b i) = a • b i.conjugate := by
    apply b.repr.injective
    ext j
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : i.conjugate = j
    · subst j
      rw [ite_eq_left rfl, mul_one]
    rw [ite_eq_right h, mul_zero]
    by_contra hn
    have hij := partitionDominanceLE_conjugate (homogeneousOmega_schur_support i j hn)
    rw [Nat.Partition.conjugate_conjugate] at hij
    have hne : j.conjugate ≠ i := by
      intro hx
      exact h (by rw [← hx, Nat.Partition.conjugate_conjugate])
    have hgood : j.conjugate ∉ bad := fun hbad => hne (le_antisymm hij (hi.2 hbad hij))
    obtain ⟨z,hz,hz'⟩ : ∃ z : RationalFunction, z ^ 2 = 1 ∧ w (b j.conjugate) =
        z • b j.conjugate.conjugate := by simpa only [bad, Finset.mem_filter, Finset.mem_univ,
          true_and, not_not] using hgood
    have h0 := hw j.conjugate i
    rw [hz', Nat.Partition.conjugate_conjugate, ite_eq_right hne, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hallPairing_schurBasis_eq_schurCoeff] at h0
    exact mul_ne_zero (by intro he; rw [he, sq, zero_mul] at hz; exact zero_ne_one hz) hn h0
  refine ⟨a, ?_, he⟩
  have h := hw i i
  rw [he, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    hallPairing_schurBasis, ite_eq_left rfl, ite_eq_left rfl, mul_one] at h
  exact (sq a).trans h

/-- Specializing the elementary product over the naturals exhibits each
actual monomial coefficient as a natural number. -/
theorem elementaryProduct_monomialCoeff_nat {n : ℕ} (μ ν : Nat.Partition n) :
    ∃ m : ℕ, (monomialBasis RationalFunction n).repr (elementaryBasis RationalFunction n μ) ν = m := by
  have h : MvPolynomial.map (Nat.castRingHom RationalFunction) (MvPolynomial.esymmPart (Fin n) ℕ μ) =
      MvPolynomial.esymmPart (Fin n) RationalFunction μ := by
    rw [MvPolynomial.esymmPart, MvPolynomial.esymmPart, map_multiset_prod, Multiset.map_map]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro k _
    exact MvPolynomial.map_esymm _ _ _ _
  rw [monomialBasis_repr, elementaryBasis_eq_product, specialize_elementaryProduct,
    ← h, MvPolynomial.coeff_map]
  exact ⟨_,rfl⟩

/-- Complete products have unit diagonal in the upper Schur flag. -/
theorem complete_schur_upper {n : ℕ} (μ : Nat.Partition n) :
    (schurBasis RationalFunction n).repr (completeBasis RationalFunction n μ) μ = 1 ∧
      ∀ ν, (schurBasis RationalFunction n).repr (completeBasis RationalFunction n μ) ν ≠ 0 →
        partitionDominanceLE μ ν := by
  have h : ∀ ν, (completeBasis RationalFunction n).repr (completeBasis RationalFunction n μ) ν ≠ 0 →
      partitionDominanceLE μ ν := by
    intro ν hν
    by_cases e : μ = ν
    · subst ν
      exact partitionDominanceLE_refl _
    exact (hν (by rw [Module.Basis.repr_self_apply, ite_eq_right e])).elim
  exact ⟨(complete_schur_leading_eq RationalFunction n μ _ h).symm.trans
    (by rw [Module.Basis.repr_self_apply, ite_eq_left rfl]),
    schur_support_of_complete_support RationalFunction n μ _ h⟩

/-- The sign on a transposed Schur line is fixed by the natural coefficient
of the conjugate monomial in the corresponding elementary product. -/
theorem homogeneousOmega_schur {n : ℕ} (μ : Nat.Partition n) :
    homogeneousOmega RationalFunction n (schurBasis RationalFunction n μ) =
      schurBasis RationalFunction n μ.conjugate := by
  let b := schurBasis RationalFunction n
  let h := completeBasis RationalFunction n
  let e := elementaryBasis RationalFunction n
  let w := homogeneousOmega RationalFunction n
  obtain ⟨a, ha, he⟩ := homogeneousOmega_schur_line μ
  have hh : e μ = w (h μ) := by
    apply Subtype.ext
    change (elementaryBasis RationalFunction n μ).val =
      omega RationalFunction (completeBasis RationalFunction n μ).val
    rw [elementaryBasis_eq_product, completeBasis_eq_product, omega_completeProduct]
  have hh' : hallPairing n (h μ.conjugate) (e μ) = a := by
    rw [hh, ← b.sum_repr (h μ), map_sum, map_sum, Finset.sum_eq_single μ]
    · rw [map_smul, map_smul, (complete_schur_upper μ).1, one_smul, he, map_smul,
        (hallPairing_isSymm n).eq, hallPairing_schurBasis_eq_schurCoeff,
        (complete_schur_upper μ.conjugate).1, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_smul, map_smul, smul_eq_mul]
      by_cases hj' : b.repr (h μ) j = 0
      · rw [hj', zero_mul]
      obtain ⟨z,_,hz⟩ := homogeneousOmega_schur_line j
      rw [hz, map_smul, smul_eq_mul, (hallPairing_isSymm n).eq,
        hallPairing_schurBasis_eq_schurCoeff]
      have hx : b.repr (h μ.conjugate) j.conjugate = 0 := by
        by_contra hn
        exact hj (partitionDominanceLE_antisymm
          ((partitionDominanceLE_conjugate_iff j μ).mpr ((complete_schur_upper μ.conjugate).2 _ hn))
          ((complete_schur_upper μ).2 _ hj'))
      rw [hx, mul_zero, mul_zero]
    · simp
  obtain ⟨k,hk⟩ := elementaryProduct_monomialCoeff_nat μ μ.conjugate
  rw [hallPairing_completeBasis_eq_monomialCoeff, hk] at hh'
  have h1 : a = 1 := by
    rcases sq_eq_one_iff.mp ha with h1 | h1
    · exact h1
    have hz : ((k+1 : ℕ) : RationalFunction) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, hh', h1, neg_add_cancel]
    exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) hz).elim
  rw [he, h1, one_smul]

/-- The Hall involution transposes Schur functions. -/
theorem omega_schur {n : ℕ} (μ : Nat.Partition n) :
    omega RationalFunction (schur RationalFunction μ) = schur RationalFunction μ.conjugate := by
  have h := congrArg (fun f : homogeneousSubmodule RationalFunction n => f.val)
    (homogeneousOmega_schur μ)
  change omega RationalFunction (schurBasis RationalFunction n μ).val =
    (schurBasis RationalFunction n μ.conjugate).val at h
  rwa [schurBasis_coe, schurBasis_coe] at h

/-- The power-sum product picks up the sign of its cycle type under ω. -/
theorem omega_powerProduct {n : ℕ} (ρ : Nat.Partition n) :
    omega RationalFunction (powerProduct RationalFunction ρ) =
      (-1 : RationalFunction) ^ (n - partitionLength ρ) • powerProduct RationalFunction ρ := by
  change (omega RationalFunction).toAlgHom _ = _
  rw [omega_eq_powerScale, powerScale_powerProduct_of_nat _
    _ (fun i => (-1 : RationalFunction) ^ (i - 1)) (fun _ => rfl),
    multiset_prod_const_pow, partition_sum_sub_one, partitionLength_eq_card]

/-- Character transposition law for arbitrary size, including the empty type. -/
theorem hallForm_powerProduct_schur_conjugate {n : ℕ} (ρ μ : Nat.Partition n) :
    hallForm RationalFunction (powerProduct RationalFunction ρ) (schur RationalFunction μ.conjugate) =
      (-1 : RationalFunction) ^ (n - partitionLength ρ) *
        hallForm RationalFunction (powerProduct RationalFunction ρ) (schur RationalFunction μ) := by
  rw [← omega_schur, ← hallForm_omega_adjoint, omega_powerProduct,
    map_smul, LinearMap.smul_apply, smul_eq_mul]

end LeanSF.CoefficientField
