module

public import SymmetricFunctions.MacdonaldIntegralForm
public import SymmetricFunctions.SchurDominance
public import SymmetricFunctions.HallDuality
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Ordinary Macdonald polynomials, triangularity, orthogonality and uniqueness -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The Hall form transforms naturally under inversion of t. -/
theorem hallForm_coefficientTInversion {n : ℕ} {f g : Symmetric}
    (hf : IsHomogeneous f n) (hg : IsHomogeneous g n) :
    hallForm RationalFunction (coefficientTInversion f) (coefficientTInversion g) =
      tInversion (hallForm RationalFunction f g) := by
  have hs (u : Symmetric) (hu : IsHomogeneous u n) :
      u = ∑ i : Nat.Partition n,
        (schurBasis RationalFunction n).repr ⟨u,hu⟩ i • schur RationalFunction i := by
    have h := congrArg (fun p : homogeneousSubmodule RationalFunction n => p.val)
      ((schurBasis RationalFunction n).sum_repr ⟨u,hu⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, schurBasis_coe] using h.symm
  rw [hs f hf, hs g hg]
  simp only [map_sum, coefficientTInversion_smul, coefficientTInversion_schur,
    map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hallForm_schur_schur,
    map_mul, apply_ite tInversion, map_one, map_zero]

/-- A homogeneous element sent through coefficient inversion has its
monomial coefficients transformed by the same field automorphism. -/
theorem coefficientTInversion_monomialCoeff {n : ℕ}
    (f : homogeneousSubmodule RationalFunction n) (ν : Nat.Partition n) :
    (monomialBasis RationalFunction n).repr
        ⟨coefficientTInversion f.val, coefficientTInversion_isHomogeneous f.property⟩ ν =
      tInversion ((monomialBasis RationalFunction n).repr f ν) := by
  let b := monomialBasis RationalFunction n
  have h : (⟨coefficientTInversion f.val, coefficientTInversion_isHomogeneous f.property⟩ :
        homogeneousSubmodule RationalFunction n) =
      ∑ i, tInversion (b.repr f i) • b i := by
    apply Subtype.ext
    have he := congrArg (fun g : homogeneousSubmodule RationalFunction n =>
      coefficientTInversion g.val) (b.sum_repr f)
    simpa only [b, Submodule.coe_sum, Submodule.coe_smul, map_sum, coefficientTInversion_smul,
      monomialBasis_coe, coefficientTInversion_monomial] using he.symm
  rw [h]
  simp only [b, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Ordinary Macdonald polynomial as a homogeneous element. -/
noncomputable def homogeneousMacdonaldP {n : ℕ} (μ : Nat.Partition n) :
    homogeneousSubmodule RationalFunction n :=
  ⟨macdonaldP μ, macdonaldP_isHomogeneous μ⟩

/-- Exact ordinary monomial coordinates in terms of the dual eigenbasis. -/
theorem macdonaldP_monomialCoeff {n : ℕ} (μ ν : Nat.Partition n) :
    (monomialBasis RationalFunction n).repr (homogeneousMacdonaldP μ) ν =
      (tInversion (parameterDualLeading μ))⁻¹ *
        tInversion ((monomialBasis RationalFunction n).repr (parameterDualMacdonaldBasis 0 n μ) ν) := by
  let f := parameterDualMacdonaldBasis 0 n μ
  change (monomialBasis RationalFunction n).repr
    ((tInversion (parameterDualLeading μ))⁻¹ • (⟨coefficientTInversion f.val,
      coefficientTInversion_isHomogeneous f.property⟩ : homogeneousSubmodule RationalFunction n)) ν = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coefficientTInversion_monomialCoeff]

/-- Unit leading monomial required in the ordinary normalization. -/
theorem macdonaldP_monic {n : ℕ} (μ : Nat.Partition n) :
    (monomialBasis RationalFunction n).repr (homogeneousMacdonaldP μ) μ = 1 := by
  rw [macdonaldP_monomialCoeff]
  exact inv_mul_cancel₀ (tInversion_parameterDualLeading_ne_zero μ)

/-- Only monomial terms dominated by the shape can occur. -/
theorem macdonaldP_dominance {n : ℕ} (μ ν : Nat.Partition n)
    (h : (monomialBasis RationalFunction n).repr (homogeneousMacdonaldP μ) ν ≠ 0) :
    partitionDominanceLE ν μ := by
  apply parameterDualMacdonald_q_support n μ ν
  intro he
  exact h (by rw [macdonaldP_monomialCoeff, he, map_zero, mul_zero])

/-- The Macdonald scalar-product operator takes the t-divided alphabet
back to its q analogue. -/
theorem macdonaldScale_oneMinusT (f : Symmetric) :
    macdonaldScale (oneMinusParameter 1 f) = oneMinusParameter 0 f := by
  suffices h : macdonaldScale.toAlgHom.comp (oneMinusParameter 1).toAlgHom =
      (oneMinusParameter 0).toAlgHom from DFunLike.congr_fun h f
  apply power_algHom_ext
  intro j
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    oneMinusParameter_powerSum, map_smul, macdonaldScale_powerSum, smul_smul]
  rw [macdonaldFactor, q, t, mul_div_cancel₀ _ (one_sub_parameter_pow_ne_zero 1 j j.property)]

/-- Diagonal pairing of the ordinary polynomials, with its normalization
computed from the independently constructed modified eigenbasis. -/
theorem macdonaldP_pairing {n : ℕ} (μ ν : Nat.Partition n) :
    macdonaldForm (macdonaldP μ) (macdonaldP ν) =
      (tInversion (parameterDualLeading μ))⁻¹ * (tInversion (parameterDualLeading ν))⁻¹ *
      (-t⁻¹)^n * tInversion (if μ = ν then modifiedMacdonaldStarNorm n μ else 0) := by
  rw [macdonaldForm_apply, macdonaldP, macdonaldP,
    map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    coefficientTInversion_parameterDual μ, map_smul, macdonaldScale_oneMinusT,
    ← coefficientTInversion_oneMinusQ, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hallForm_coefficientTInversion (oneMinusParameter_isHomogeneous 0
      (modifiedMacdonald_isHomogeneous μ)) (parameterDualMacdonaldBasis 0 n ν).property,
    hallForm_scaled_modifiedMacdonald_parameterDual]
  ring

/-- Macdonald orthogonality in each degree. -/
theorem macdonaldP_orthogonal {n : ℕ} {μ ν : Nat.Partition n} (h : μ ≠ ν) :
    macdonaldForm (macdonaldP μ) (macdonaldP ν) = 0 := by
  rw [macdonaldP_pairing, ite_eq_right h, map_zero, mul_zero]

/-- Different degrees are orthogonal as well. -/
theorem macdonaldP_orthogonal_of_degree {n m : ℕ} (μ : Nat.Partition n) (ν : Nat.Partition m)
    (h : n ≠ m) : macdonaldForm (macdonaldP μ) (macdonaldP ν) = 0 :=
  macdonaldForm_homogeneous_orthogonal h (homogeneousMacdonaldP μ) (homogeneousMacdonaldP ν)

/-- The norm is nonzero over the independent parameters. -/
theorem macdonaldP_norm_ne_zero {n : ℕ} (μ : Nat.Partition n) :
    macdonaldForm (macdonaldP μ) (macdonaldP μ) ≠ 0 := by
  rw [macdonaldP_pairing, ite_eq_left rfl]
  have ht : t ≠ 0 := parameter_ne_zero 1
  have hl := inv_ne_zero (tInversion_parameterDualLeading_ne_zero μ)
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero hl hl) (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero ht))))
    ((map_ne_zero tInversion).mpr (modifiedMacdonaldStarNorm_ne_zero n μ))

/-- A family with diagonal nondegenerate pairing is linearly independent. -/
theorem linearIndependent_of_nonzero_diagonal {ι K V : Type*} [Fintype ι]
    [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V)
    (u : ι → V) (hd : ∀ i, B (u i) (u i) ≠ 0)
    (ho : ∀ i j, i ≠ j → B (u i) (u j) = 0) :
    LinearIndependent K u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (B (u i)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (hd i)
  · intro j _ hj
    rw [map_smul, smul_eq_mul, ho _ _ (Ne.symm hj), mul_zero]
  · simp

/-- Linear independence, by testing the Macdonald form against each row. -/
theorem homogeneousMacdonaldP_linearIndependent (n : ℕ) :
    LinearIndependent RationalFunction (homogeneousMacdonaldP (n := n)) := by
  have hd (μ : Nat.Partition n) : macdonaldPairing n (homogeneousMacdonaldP μ)
      (homogeneousMacdonaldP μ) ≠ 0 := by
    rw [← macdonaldForm_homogeneous]
    exact macdonaldP_norm_ne_zero μ
  have ho (μ ν : Nat.Partition n) (h : μ ≠ ν) : macdonaldPairing n (homogeneousMacdonaldP μ)
      (homogeneousMacdonaldP ν) = 0 := by
    rw [← macdonaldForm_homogeneous]
    exact macdonaldP_orthogonal h
  with_unfolding_all
    exact linearIndependent_of_nonzero_diagonal (macdonaldPairing n) homogeneousMacdonaldP hd ho

/-- The monic, dominance-triangular orthogonal basis in degree n. -/
noncomputable def macdonaldPBasis (n : ℕ) :
    Module.Basis (Nat.Partition n) RationalFunction (homogeneousSubmodule RationalFunction n) := by
  with_unfolding_all
    exact basisOfLinearIndependentOfCardEqFinrank' (homogeneousMacdonaldP (n := n))
      (homogeneousMacdonaldP_linearIndependent n)
      (Module.finrank_eq_card_basis (monomialBasis RationalFunction n)).symm

/-- The basis construction retains the original homogeneous P vectors. -/
theorem macdonaldPBasis_apply (n : ℕ) (μ : Nat.Partition n) :
    macdonaldPBasis n μ = homogeneousMacdonaldP μ := by
  with_unfolding_all
    simp only [macdonaldPBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

/-- The change between monomial and ordinary Macdonald coordinates preserves
every lower principal dominance ideal. -/
theorem macdonaldPBasis_repr_support {n : ℕ} (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : ∀ i, (monomialBasis RationalFunction n).repr f i ≠ 0 → partitionDominanceLE i μ) :
    ∀ i, (macdonaldPBasis n).repr f i ≠ 0 → partitionDominanceLE i μ := by
  let : PartialOrder (Nat.Partition n) :=
    @OrderDual.instPartialOrder (Nat.Partition n) (partitionDominanceOrder n)
  exact (basis_upper_support_iff (macdonaldPBasis n) (monomialBasis RationalFunction n)
    (fun i j h => macdonaldP_dominance j i (by rwa [macdonaldPBasis_apply] at h))
    (fun i => by rw [macdonaldPBasis_apply, macdonaldP_monic]; exact isUnit_one)
    {i | partitionDominanceLE i μ}
    (fun _ _ h h' => partitionDominanceLE_trans h' h) f).mpr hf

/-- The two coordinates on the top of each lower dominance flag agree. -/
theorem macdonaldPBasis_repr_leading {n : ℕ} (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : ∀ i, (monomialBasis RationalFunction n).repr f i ≠ 0 → partitionDominanceLE i μ) :
    (monomialBasis RationalFunction n).repr f μ = (macdonaldPBasis n).repr f μ := by
  let : PartialOrder (Nat.Partition n) :=
    @OrderDual.instPartialOrder (Nat.Partition n) (partitionDominanceOrder n)
  exact basis_principal_leading_eq (macdonaldPBasis n) (monomialBasis RationalFunction n)
    (fun i j h => macdonaldP_dominance j i (by rwa [macdonaldPBasis_apply] at h))
    (fun i => by rw [macdonaldPBasis_apply, macdonaldP_monic]) f μ
    (macdonaldPBasis_repr_support μ f hf)

/-- Recover an arbitrary P-coordinate from the Macdonald form. -/
theorem macdonaldPBasis_coordinate {n : ℕ} (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    macdonaldForm (macdonaldP μ) f.val =
      (macdonaldPBasis n).repr f μ * macdonaldForm (macdonaldP μ) (macdonaldP μ) := by
  have h := congrArg (fun g : homogeneousSubmodule RationalFunction n =>
    macdonaldForm (macdonaldP μ) g.val) ((macdonaldPBasis n).sum_repr f)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul,
    macdonaldPBasis_apply, homogeneousMacdonaldP] at h
  rw [← h, Finset.sum_eq_single μ]
  · intro i _ hi
    rw [macdonaldP_orthogonal (Ne.symm hi), mul_zero]
  · simp

/-- A triangular family with arbitrary prescribed diagonal and pairwise
orthogonality must consist of the corresponding scalar multiples of P. -/
theorem macdonaldP_unique_scaled {n : ℕ}
    (f : Nat.Partition n → homogeneousSubmodule RationalFunction n)
    (d : Nat.Partition n → RationalFunction) (hd : ∀ μ, d μ ≠ 0)
    (hlead : ∀ μ, (monomialBasis RationalFunction n).repr (f μ) μ = d μ)
    (hsupp : ∀ μ ν, (monomialBasis RationalFunction n).repr (f μ) ν ≠ 0 →
      partitionDominanceLE ν μ)
    (hortho : ∀ μ ν, μ ≠ ν → macdonaldForm (f μ).val (f ν).val = 0)
    (μ : Nat.Partition n) : (f μ).val = d μ • macdonaldP μ := by
  classical
  let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
  let bad := Finset.univ.filter (fun i => (f i).val ≠ d i • macdonaldP i)
  by_contra hμ
  obtain ⟨i,hi⟩ := bad.exists_minimal ⟨μ,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ⟩⟩
  apply (Finset.mem_filter.mp hi.1).2
  suffices he : f i = d i • macdonaldPBasis n i by
    rw [he, macdonaldPBasis_apply, Submodule.coe_smul]
    rfl
  apply (macdonaldPBasis n).repr.injective
  ext j
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, mul_one, ← macdonaldPBasis_repr_leading i (f i) (hsupp i), hlead]
  rw [ite_eq_right hij, mul_zero]
  by_contra hn
  have hji : j ≤ i := macdonaldPBasis_repr_support i (f i) (hsupp i) j hn
  have hj : (f j).val = d j • macdonaldP j := by
    by_contra h
    exact hij (le_antisymm (hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩) hji) hji)
  have ho := hortho j i (Ne.symm hij)
  rw [hj, map_smul, LinearMap.smul_apply, smul_eq_mul, macdonaldPBasis_coordinate] at ho
  exact (mul_ne_zero (hd j) (mul_ne_zero hn (macdonaldP_norm_ne_zero j))) ho

/-- The usual unitriangularity and orthogonality conditions characterize P. -/
theorem macdonaldP_unique {n : ℕ}
    (f : Nat.Partition n → homogeneousSubmodule RationalFunction n)
    (hlead : ∀ μ, (monomialBasis RationalFunction n).repr (f μ) μ = 1)
    (hsupp : ∀ μ ν, (monomialBasis RationalFunction n).repr (f μ) ν ≠ 0 →
      partitionDominanceLE ν μ)
    (hortho : ∀ μ ν, μ ≠ ν → macdonaldForm (f μ).val (f ν).val = 0)
    (μ : Nat.Partition n) : (f μ).val = macdonaldP μ := by
  simpa only [one_smul] using
    macdonaldP_unique_scaled f (fun _ => 1) (fun _ => one_ne_zero) hlead hsupp hortho μ

open scoped Matrix

/-- Hall duality expresses the Schur coefficient vector by a triangular
matrix acting on the monomial coefficient vector. -/
theorem schurCoeff_eq_complete_mul_monomial {n : ℕ}
    (f : homogeneousSubmodule RationalFunction n) :
    (fun μ ν => (completeBasis RationalFunction n).repr (schurBasis RationalFunction n μ) ν) *ᵥ
      (fun ν => (monomialBasis RationalFunction n).repr f ν) =
        fun μ => (schurBasis RationalFunction n).repr f μ := by
  funext μ
  have h := congrArg (fun g => hallPairing n g f)
    ((completeBasis RationalFunction n).sum_repr (schurBasis RationalFunction n μ))
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, hallPairing_completeBasis_eq_monomialCoeff,
    hallPairing_schurBasis_eq_schurCoeff] using h

/-- The Schur and monomial lower flags are the same. -/
theorem monomial_schur_lower_iff {n : ℕ} (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    (∀ ν, (monomialBasis RationalFunction n).repr f ν ≠ 0 → partitionDominanceLE ν μ) ↔
      ∀ ν, (schurBasis RationalFunction n).repr f ν ≠ 0 → partitionDominanceLE ν μ := by
  let : PartialOrder (Nat.Partition n) :=
    @OrderDual.instPartialOrder (Nat.Partition n) (partitionDominanceOrder n)
  let A : Matrix (Nat.Partition n) (Nat.Partition n) RationalFunction :=
    fun i j => (completeBasis RationalFunction n).repr (schurBasis RationalFunction n i) j
  have hA : ∀ i j, A i j ≠ 0 → j ≤ i := completeBasis_repr_schurBasis_dominance RationalFunction n
  have hd : ∀ i, IsUnit (A i i) := by
    intro i
    unfold A
    rw [completeBasis_repr_schurBasis_self]
    exact isUnit_one
  let U := {i | partitionDominanceLE i μ}
  have hU : ∀ i j, i ∈ U → i ≤ j → j ∈ U :=
    fun _ _ h h' => partitionDominanceLE_trans h' h
  constructor
  · intro h
    have hh := posetTriangular_preserves_upper_support A hA U hU
      (fun ν => (monomialBasis RationalFunction n).repr f ν) h
    unfold A at hh
    rw [schurCoeff_eq_complete_mul_monomial] at hh
    exact hh
  · intro h
    apply posetTriangular_reflects_upper_support A hA hd U hU
      (fun ν => (monomialBasis RationalFunction n).repr f ν)
    unfold A
    rw [schurCoeff_eq_complete_mul_monomial]
    exact h

/-- The top coordinate of a lower flag is also independent of these bases. -/
theorem monomial_schur_lower_leading {n : ℕ} (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : ∀ ν, (monomialBasis RationalFunction n).repr f ν ≠ 0 → partitionDominanceLE ν μ) :
    (schurBasis RationalFunction n).repr f μ = (monomialBasis RationalFunction n).repr f μ := by
  let : PartialOrder (Nat.Partition n) :=
    @OrderDual.instPartialOrder (Nat.Partition n) (partitionDominanceOrder n)
  have h := posetTriangular_principal_leading
    (fun i j => (completeBasis RationalFunction n).repr (schurBasis RationalFunction n i) j)
    (completeBasis_repr_schurBasis_dominance RationalFunction n)
    (fun ν => (monomialBasis RationalFunction n).repr f ν) μ hf
  rw [schurCoeff_eq_complete_mul_monomial, completeBasis_repr_schurBasis_self, one_mul] at h
  exact h

/-- A single integral-form candidate is determined by its lower Schur
support, its top coefficient, and upper Schur support after Macdonald scaling. -/
theorem macdonaldJ_unique_of_schur {n : ℕ} (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hlead : (schurBasis RationalFunction n).repr f μ = macdonaldC μ)
    (hlower : ∀ ν, (schurBasis RationalFunction n).repr f ν ≠ 0 → partitionDominanceLE ν μ)
    (hupper : ∀ ν, (schurBasis RationalFunction n).repr
      ⟨macdonaldScale f.val, macdonaldScale_isHomogeneous f.property⟩ ν ≠ 0 → partitionDominanceLE μ ν) :
    f.val = macdonaldJ μ := by
  let g : homogeneousSubmodule RationalFunction n :=
    ⟨macdonaldScale f.val, macdonaldScale_isHomogeneous f.property⟩
  have hm := (monomial_schur_lower_iff μ f).mpr hlower
  suffices he : f = macdonaldC μ • macdonaldPBasis n μ by
    rw [he, macdonaldPBasis_apply, Submodule.coe_smul]
    rfl
  apply (macdonaldPBasis n).repr.injective
  ext i
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h : μ = i
  · subst i
    rw [ite_eq_left rfl, mul_one, ← macdonaldPBasis_repr_leading μ f hm,
      ← monomial_schur_lower_leading μ f hm, hlead]
  rw [ite_eq_right h, mul_zero]
  by_contra hn
  have hi := macdonaldPBasis_repr_support μ f hm i hn
  have hu := (schur_complete_support_iff RationalFunction n μ g).mp hupper
  have hz : hallPairing n g (homogeneousMacdonaldP i) = 0 := by
    rw [← (completeBasis RationalFunction n).sum_repr g, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hallPairing_completeBasis_eq_monomialCoeff]
    by_cases hgj : (completeBasis RationalFunction n).repr g j = 0
    · rw [hgj, zero_mul]
    refine mul_eq_zero_of_right _ ?_
    by_contra hj
    exact h (partitionDominanceLE_antisymm
      (partitionDominanceLE_trans (hu j hgj) (macdonaldP_dominance i j hj)) hi)
  rw [← hallForm_homogeneous] at hz
  change hallForm RationalFunction (macdonaldScale f.val) (macdonaldP i) = 0 at hz
  rw [← macdonaldForm_apply, macdonaldForm_isSymm.eq, macdonaldPBasis_coordinate] at hz
  exact mul_ne_zero hn (macdonaldP_norm_ne_zero i) hz

/-- Hall-coordinate version of the criterion, suited to finite certificates.
There is no requirement to construct the other rows of the candidate family. -/
theorem macdonaldJ_unique_of_hall {n : ℕ} (μ : Nat.Partition n) (f : Symmetric)
    (hf : IsHomogeneous f n)
    (hlead : hallForm RationalFunction f (schur RationalFunction μ) = macdonaldC μ)
    (hlower : ∀ ν : Nat.Partition n,
      hallForm RationalFunction f (schur RationalFunction ν) ≠ 0 → partitionDominanceLE ν μ)
    (hupper : ∀ ν : Nat.Partition n, hallForm RationalFunction (macdonaldScale f)
      (schur RationalFunction ν) ≠ 0 → partitionDominanceLE μ ν) :
    f = macdonaldJ μ := by
  apply macdonaldJ_unique_of_schur μ ⟨f,hf⟩
  · rw [← hallForm_schur_eq_schurCoeff, (hallForm_isSymm RationalFunction).eq]
    exact hlead
  · intro ν hν
    rw [← hallForm_schur_eq_schurCoeff, (hallForm_isSymm RationalFunction).eq] at hν
    exact hlower ν hν
  · intro ν hν
    rw [← hallForm_schur_eq_schurCoeff, (hallForm_isSymm RationalFunction).eq] at hν
    exact hupper ν hν

end LeanSF.CoefficientField
