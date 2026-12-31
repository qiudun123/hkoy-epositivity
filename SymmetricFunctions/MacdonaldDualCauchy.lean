module

public import SymmetricFunctions.MacdonaldSchurDual
public import SymmetricFunctions.MacdonaldParameterSwap
public import SymmetricFunctions.ElementaryKernelExpansion
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Ordinary Macdonald duality under parameter exchange and transposition -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Exchange parameters after applying ω and the Macdonald scaling. -/
noncomputable def reversedMacdonaldP {n : ℕ} (μ : Nat.Partition n) : Symmetric :=
  coefficientSwap (omega RationalFunction (macdonaldScale (macdonaldP μ)))

/-- The reversed vector stays homogeneous. -/
theorem reversedMacdonaldP_isHomogeneous {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (reversedMacdonaldP μ) n :=
  coefficientSwap_isHomogeneous (omega_isHomogeneous _
    (macdonaldScale_isHomogeneous (macdonaldP_isHomogeneous μ)))

/-- A second scaling cancels the first through the parameter swap. -/
theorem macdonaldScale_reversedMacdonaldP {n : ℕ} (μ : Nat.Partition n) :
    macdonaldScale (reversedMacdonaldP μ) =
      coefficientSwap (omega RationalFunction (macdonaldP μ)) := by
  have hw : omega RationalFunction (macdonaldScale (macdonaldP μ)) =
      macdonaldScale (omega RationalFunction (macdonaldP μ)) :=
    omega_powerScaleEquiv _ macdonaldScaleUnit _
  rw [reversedMacdonaldP, hw, coefficientSwap_macdonaldScale, AlgEquiv.apply_symm_apply]

/-- Schur coordinates of swapped omega are the transposed coordinates
with q and t interchanged. -/
theorem hallForm_swap_omega_schur {n : ℕ} {f : Symmetric} (hf : IsHomogeneous f n)
    (ν : Nat.Partition n) :
    hallForm RationalFunction (coefficientSwap (omega RationalFunction f))
      (schur RationalFunction ν) =
      parameterSwap (hallForm RationalFunction f (schur RationalFunction ν.conjugate)) := by
  have h := hallForm_coefficientSwap (omega_isHomogeneous _ hf) (schur_isHomogeneous RationalFunction ν)
  rw [coefficientSwap_schur, hallForm_omega_adjoint, omega_schur] at h
  exact h

/-- A Schur vector lies in its lower monomial flag. -/
theorem schurBasis_lower {n : ℕ} (μ : Nat.Partition n) :
    ∀ i, (monomialBasis RationalFunction n).repr (schurBasis RationalFunction n μ) i ≠ 0 →
      partitionDominanceLE i μ := by
  refine (monomial_schur_lower_iff μ _).mpr ?_
  intro i hi
  by_cases h : μ = i
  · subst i
    exact partitionDominanceLE_refl _
  exact (hi (by rw [Module.Basis.repr_self_apply, ite_eq_right h])).elim

/-- The transposed diagonal of the reversed vector is the swapped norm. -/
theorem reversedMacdonaldP_leading {n : ℕ} (μ : Nat.Partition n) :
    hallForm RationalFunction (reversedMacdonaldP μ) (schur RationalFunction μ.conjugate) =
      parameterSwap (macdonaldForm (macdonaldP μ) (macdonaldP μ)) := by
  rw [reversedMacdonaldP, hallForm_swap_omega_schur
      (macdonaldScale_isHomogeneous (macdonaldP_isHomogeneous μ)),
    Nat.Partition.conjugate_conjugate, ← macdonaldForm_apply, ← schurBasis_coe,
    macdonaldPBasis_coordinate, ← macdonaldPBasis_repr_leading μ _ (schurBasis_lower μ),
    ← monomial_schur_lower_leading μ _ (schurBasis_lower μ),
    Module.Basis.repr_self_apply, ite_eq_left rfl, one_mul]

/-- Transposition gives the lower Schur support. -/
theorem reversedMacdonaldP_lower {n : ℕ} (μ ν : Nat.Partition n)
    (h : hallForm RationalFunction (reversedMacdonaldP μ) (schur RationalFunction ν) ≠ 0) :
    partitionDominanceLE ν μ.conjugate := by
  rw [reversedMacdonaldP, hallForm_swap_omega_schur
      (macdonaldScale_isHomogeneous (macdonaldP_isHomogeneous μ)),
    ← macdonaldForm_apply, ← schurBasis_coe, macdonaldPBasis_coordinate] at h
  have h' := macdonaldPBasis_repr_support ν.conjugate _ (schurBasis_lower ν.conjugate) μ
    (fun hz => h (by rw [hz, zero_mul, map_zero]))
  simpa only [Nat.Partition.conjugate_conjugate] using partitionDominanceLE_conjugate h'

/-- After scaling, the reversed vector lies in the upper Schur flag. -/
theorem reversedMacdonaldP_upper {n : ℕ} (μ ν : Nat.Partition n)
    (h : hallForm RationalFunction (macdonaldScale (reversedMacdonaldP μ))
      (schur RationalFunction ν) ≠ 0) : partitionDominanceLE μ.conjugate ν := by
  rw [macdonaldScale_reversedMacdonaldP, hallForm_swap_omega_schur (macdonaldP_isHomogeneous μ),
    (hallForm_isSymm RationalFunction).eq] at h
  have h' := (monomial_schur_lower_iff μ (homogeneousMacdonaldP μ)).mp
    (macdonaldP_dominance μ) ν.conjugate (by
      rw [← hallForm_schur_eq_schurCoeff]
      exact fun hz => h ((congrArg parameterSwap hz).trans (map_zero _)))
  simpa only [Nat.Partition.conjugate_conjugate] using partitionDominanceLE_conjugate h'

/-- The two transposed Schur supports identify the reversed vector
with the ordinary monic polynomial multiplied by the swapped norm. -/
theorem reversedMacdonaldP_eq {n : ℕ} (μ : Nat.Partition n) :
    reversedMacdonaldP μ =
      parameterSwap (macdonaldForm (macdonaldP μ) (macdonaldP μ)) • macdonaldP μ.conjugate := by
  let a := parameterSwap (macdonaldForm (macdonaldP μ) (macdonaldP μ))
  have ha : a ≠ 0 := (map_ne_zero parameterSwap).mpr (macdonaldP_norm_ne_zero μ)
  let c := macdonaldC μ.conjugate
  have he : c • a⁻¹ • reversedMacdonaldP μ = macdonaldJ μ.conjugate := by
    apply macdonaldJ_unique_of_hall μ.conjugate
    · exact (homogeneousSubmodule RationalFunction n).smul_mem _
        ((homogeneousSubmodule RationalFunction n).smul_mem _ (reversedMacdonaldP_isHomogeneous μ))
    · rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, reversedMacdonaldP_leading, inv_mul_cancel₀ ha, mul_one]
    · intro ν h
      apply reversedMacdonaldP_lower μ ν
      intro hz
      apply h
      rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
        hz, smul_zero, smul_zero]
    · intro ν h
      apply reversedMacdonaldP_upper μ ν
      intro hz
      apply h
      simp only [map_smul, LinearMap.smul_apply, hz, smul_zero]
  have he' := (smul_right_inj (macdonaldC_ne_zero μ.conjugate)).mp
    (show macdonaldC μ.conjugate • a⁻¹ • reversedMacdonaldP μ =
      macdonaldC μ.conjugate • macdonaldP μ.conjugate from he)
  exact (smul_inv_smul₀ ha _).symm.trans (congrArg (fun p => a • p) he')

/-- Macdonald duality in ordinary normalization. The transposed polynomial
with exchanged parameters is ω applied to the norm-dual vector. -/
theorem coefficientSwap_macdonaldP_conjugate {n : ℕ} (μ : Nat.Partition n) :
    coefficientSwap (macdonaldP μ.conjugate) =
      (macdonaldForm (macdonaldP μ) (macdonaldP μ))⁻¹ •
        omega RationalFunction (macdonaldScale (macdonaldP μ)) := by
  have he := congrArg coefficientSwap (reversedMacdonaldP_eq μ)
  rw [reversedMacdonaldP, coefficientSwap_involutive, coefficientSwap_smul,
    parameterSwap_involutive] at he
  rw [he, inv_smul_smul₀ (macdonaldP_norm_ne_zero μ)]

/-- The ω-transforms of ordinary P are Hall-dual to the transposed
ordinary polynomials in the opposite parameter order. -/
theorem hallForm_omega_macdonaldP_swap {n : ℕ} (μ ν : Nat.Partition n) :
    hallForm RationalFunction (omega RationalFunction (macdonaldP μ))
      (coefficientSwap (macdonaldP ν.conjugate)) = if μ = ν then 1 else 0 := by
  rw [coefficientSwap_macdonaldP_conjugate, map_smul, smul_eq_mul, hallForm_omega_omega,
    (hallForm_isSymm RationalFunction).eq, ← macdonaldForm_apply]
  by_cases h : μ = ν
  · subst ν
    rw [ite_eq_left rfl, inv_mul_cancel₀ (macdonaldP_norm_ne_zero μ)]
  · rw [ite_eq_right h, macdonaldP_orthogonal (Ne.symm h), mul_zero]

/-- The order-swapped polynomial is again homogeneous. -/
noncomputable def homogeneousSwappedP {n : ℕ} (μ : Nat.Partition n) :
    homogeneousSubmodule RationalFunction n :=
  ⟨coefficientSwap (macdonaldP μ), coefficientSwap_isHomogeneous (macdonaldP_isHomogeneous μ)⟩

/-- Expansion of a homogeneous element in ordinary P with reversed parameter order. -/
theorem homogeneousSwappedP_expansion {n : ℕ} (f : homogeneousSubmodule RationalFunction n) :
    f = ∑ μ : Nat.Partition n,
      hallForm RationalFunction (omega RationalFunction (macdonaldP μ.conjugate)) f.val •
        homogeneousSwappedP μ := by
  classical
  let b := (macdonaldPBasis n).map (homogeneousOmega RationalFunction n)
  have hb (i : Nat.Partition n) :
      (b i).val = omega RationalFunction (macdonaldP i) := by
    unfold b
    rw [Module.Basis.map_apply, macdonaldPBasis_apply]
    rfl
  rw [← (partitionConjugateEquiv n).sum_comp (fun μ =>
    hallForm RationalFunction (omega RationalFunction (macdonaldP μ.conjugate)) f.val •
      homogeneousSwappedP μ)]
  simp only [partitionConjugateEquiv_apply, Nat.Partition.conjugate_conjugate]
  apply sub_eq_zero.mp
  apply (hallPairing_nondegenerate n).right
  intro g
  rw [← b.sum_repr g, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [map_smul, LinearMap.smul_apply, map_sub, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, ← hallForm_homogeneous, ← hallForm_homogeneous, hb]
    change _ • (_ - _ • hallForm RationalFunction (omega RationalFunction (macdonaldP i))
      (coefficientSwap (macdonaldP i.conjugate))) = _
    rw [hallForm_omega_macdonaldP_swap, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero]
  · intro j _ hj
    rw [map_smul, ← hallForm_homogeneous, hb]
    change _ • hallForm RationalFunction (omega RationalFunction (macdonaldP i))
      (coefficientSwap (macdonaldP j.conjugate)) = _
    rw [hallForm_omega_macdonaldP_swap, ite_eq_right (Ne.symm hj), smul_zero]
  · simp

/-- Elementary coefficients are obtained by pairing the ω-image with
the Hall-dual monomial basis. -/
theorem hallForm_omega_monomial_eq_elementaryCoeff {n : ℕ}
    (f : homogeneousSubmodule RationalFunction n) (lam : Nat.Partition n) :
    hallForm RationalFunction (omega RationalFunction f.val) (monomialSymmetric RationalFunction lam) =
      (elementaryBasis RationalFunction n).repr f lam := by
  have h := congrArg (fun g : homogeneousSubmodule RationalFunction n =>
    hallForm RationalFunction (omega RationalFunction g.val) (monomialSymmetric RationalFunction lam))
    ((elementaryBasis RationalFunction n).sum_repr f)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, elementaryBasis_eq_product,
    omega_elementaryProduct, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    hallForm_completeProduct_monomialSymmetric, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h.symm

/-- Stable coefficient identity underlying the extraction of the elementary
coefficient of P from the swapped ordinary basis. -/
theorem monomialSymmetric_eq_sum_swappedP {n : ℕ} (lam : Nat.Partition n) :
    monomialSymmetric RationalFunction lam = ∑ μ : Nat.Partition n,
      (elementaryBasis RationalFunction n).repr (homogeneousMacdonaldP μ.conjugate) lam •
        coefficientSwap (macdonaldP μ) := by
  have h := congrArg (fun g : homogeneousSubmodule RationalFunction n => g.val)
    (homogeneousSwappedP_expansion (monomialBasis RationalFunction n lam))
  simp only [Submodule.coe_sum, Submodule.coe_smul, monomialBasis_coe] at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro μ _
  exact congrArg (fun a : RationalFunction => a • coefficientSwap (macdonaldP μ))
    (hallForm_omega_monomial_eq_elementaryCoeff (homogeneousMacdonaldP μ.conjugate) lam)

/-- Ordinary P in N variables with no restriction on the number of rows. -/
noncomputable def finiteMacdonaldP (N : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial (Fin N) RationalFunction :=
  (specialize RationalFunction N (macdonaldP μ)).val

/-- P in N variables with the two independent parameters interchanged. -/
noncomputable def finiteSwappedP (N : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial (Fin N) RationalFunction :=
  (specialize RationalFunction N (coefficientSwap (macdonaldP μ))).val

/-- Exchanging the parameters commutes with finite specialization. -/
theorem finiteSwappedP_eq_map (N : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    finiteSwappedP N μ = MvPolynomial.map parameterSwap.toRingHom (finiteMacdonaldP N μ) :=
  specialize_mapCoefficients parameterSwap.toRingHom N _

/-- Specializing ordinary P to fewer variables than rows gives zero. -/
theorem finiteMacdonaldP_zero_of_length (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : N < partitionLength μ) : finiteMacdonaldP N μ = 0 := by
  change homogeneousPolynomialSpecialize RationalFunction N n (homogeneousMacdonaldP μ) = 0
  rw [← (monomialBasis RationalFunction n).sum_repr (homogeneousMacdonaldP μ)]
  simp only [map_sum, map_smul, homogeneousPolynomialSpecialize_monomialBasis]
  refine Finset.sum_eq_zero ?_
  intro ν _
  by_cases hν : (monomialBasis RationalFunction n).repr (homogeneousMacdonaldP μ) ν = 0
  · rw [hν, zero_smul]
  have h := partitionDominanceLE_length ν μ (macdonaldP_dominance μ ν hν)
  rw [finite_msymm_zero_of_length N ν (hμ.trans_le h), smul_zero]

/-- The parameter swap does not alter the vanishing criterion. -/
theorem finiteSwappedP_zero_of_length (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : N < partitionLength μ) : finiteSwappedP N μ = 0 := by
  rw [finiteSwappedP_eq_map, finiteMacdonaldP_zero_of_length N μ hμ, map_zero]

/-- In every finite alphabet the expansion of m in P with exchanged
parameters has the elementary coordinates of the transposed P as coefficients. -/
theorem msymm_eq_sum_finiteSwappedP (N : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    MvPolynomial.msymm (Fin N) RationalFunction lam =
      ∑ μ : Nat.Partition n with partitionLength μ ≤ N,
        (elementaryBasis RationalFunction n).repr (homogeneousMacdonaldP μ.conjugate) lam •
          finiteSwappedP N μ := by
  rw [Finset.sum_filter_of_ne (by
    intro μ _ h
    by_contra hm
    exact h (by rw [finiteSwappedP_zero_of_length N μ (lt_of_not_ge hm), smul_zero]))]
  have h := congrArg ((MvPolynomial.symmetricSubalgebra (Fin N) RationalFunction).val.comp
    (specialize RationalFunction N)) (monomialSymmetric_eq_sum_swappedP lam)
  rw [map_sum] at h
  simp only [map_smul, AlgHom.comp_apply, Subalgebra.val_apply,
    specialize_monomialSymmetric] at h
  exact h

/-- In N variables the classical elementary kernel has the expected row cutoff. -/
theorem finiteElementaryKernel_restricted (N n : ℕ) :
    PowerSeries.coeff n (PowerSeriesFactor.finiteKernel (elementarySeries RationalFunction)
        (Finset.univ : Finset (Fin N))) =
      ∑ μ : Nat.Partition n with partitionLength μ ≤ N,
        MvPolynomial.C (elementaryProduct RationalFunction μ) *
          MvPolynomial.map (algebraMap RationalFunction Symmetric)
            (MvPolynomial.msymm (Fin N) RationalFunction μ) := by
  rw [finiteElementaryKernel_expansion]
  symm
  apply Finset.sum_filter_of_ne
  intro μ _ h
  by_contra hm
  exact h (by rw [finite_msymm_zero_of_length N μ (lt_of_not_ge hm), map_zero, mul_zero])

/-- Degree-by-degree dual Cauchy identity over independent q and t. The first
alphabet is stable, the second consists of N ordinary variables. -/
theorem finiteMacdonald_dualCauchy (N n : ℕ) :
    PowerSeries.coeff n (PowerSeriesFactor.finiteKernel (elementarySeries RationalFunction)
        (Finset.univ : Finset (Fin N))) =
      ∑ μ : Nat.Partition n with partitionLength μ ≤ N,
        MvPolynomial.C (macdonaldP μ.conjugate) *
          MvPolynomial.map (algebraMap RationalFunction Symmetric) (finiteSwappedP N μ) := by
  rw [finiteElementaryKernel_expansion]
  simp only [msymm_eq_sum_finiteSwappedP, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro μ _
  have hp := congrArg (fun f : homogeneousSubmodule RationalFunction n => f.val)
    ((elementaryBasis RationalFunction n).sum_repr (homogeneousMacdonaldP μ.conjugate))
  simp only [Submodule.coe_sum, Submodule.coe_smul, elementaryBasis_eq_product] at hp
  change _ = MvPolynomial.C (homogeneousMacdonaldP μ.conjugate).val * _
  rw [← hp, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, map_mul,
      MvPolynomial.map_C, map_mul]
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

end LeanSF.CoefficientField
