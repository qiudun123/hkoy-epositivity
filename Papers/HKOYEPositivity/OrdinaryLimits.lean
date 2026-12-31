module

public import Papers.HKOYEPositivity.OrdinarySpecializations
public import Papers.HKOYEPositivity.OrdinaryDefinition
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Ordinary Macdonald specializations via the integral lift

The Kostka alphabet supplies the division by (1−t)X before any parameter
is specialized. This keeps the orthogonality calculation polynomial. The
Hall–Littlewood family below is characterized by its own power-sum pairing
and unitriangularity.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Finset
open scoped Classical

variable {n : ℕ}

/-- On pairs of homogeneous vectors, the Hall pairing commutes with a
coefficient homomorphism, including noninjective polynomial evaluations. -/
theorem map_hall_homogeneous {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (φ : R →+* S) {f g : SymmetricFunction R}
    (hf : IsHomogeneous f n) (hg : IsHomogeneous g n) :
    φ (hallForm R f g) =
      hallForm S (mapCoefficients φ f) (mapCoefficients φ g) := by
  have expand (p : SymmetricFunction R) (hp : IsHomogeneous p n) :
      p = ∑ μ : Nat.Partition n, (schurBasis R n).repr ⟨p,hp⟩ μ • schur R μ := by
    have h := congrArg (fun v : homogeneousSubmodule R n => v.val)
      ((schurBasis R n).sum_repr ⟨p,hp⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, schurBasis_coe] at h
    exact h.symm
  rw [expand f hf, expand g hg]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, map_mul, mapCoefficients_smul, mapCoefficients_schur, hallForm_schur_schur,
    apply_ite φ, map_one, map_zero]

/-- The polynomial hook product can be evaluated before any division takes place. -/
theorem eval_hook_product (μ : Nat.Partition n) (x y : RationalFunction) :
    let D := YoungDiagram.ofPartition μ
    evalParameters x y (∏ u ∈ D.cells,
      hookFactor (MvPolynomial.X 0) (MvPolynomial.X 1) D u) = hookProductAt μ x y := by
  simp only [hookFactor, hookProductAt, map_prod, map_sub, map_mul, map_pow, map_one,
    evalParameters_X]
  rfl

/-- The specialized integral form has leading Schur coefficient equal to the
specialized hook product. -/
theorem macdonaldJAt_schur_diagonal (μ : Nat.Partition n) (x y : RationalFunction) :
    hallForm RationalFunction (schur RationalFunction μ) (macdonaldJAt μ x y) =
      hookProductAt μ x y := by
  let D := YoungDiagram.ofPartition μ
  have hp : hallForm ParameterPolynomial (schur ParameterPolynomial μ) (macdonaldJPolynomial μ) =
      ∏ u ∈ D.cells, hookFactor (MvPolynomial.X 0) (MvPolynomial.X 1) D u := by
    apply polynomialEmbedding_injective
    rw [← evalParameters_independent, map_hall_homogeneous _
      (schur_isHomogeneous _ μ) (macdonaldJPolynomial_homogeneous μ),
      mapCoefficients_schur, eval_hook_product, hookProductAt_independent]
    change hallForm _ _ (macdonaldJAt μ q t) = _
    rw [macdonaldJAt_parameters, (hallForm_isSymm RationalFunction).eq, macdonaldJ_schur_diagonal]
  have he := congrArg (evalParameters x y) hp
  rw [map_hall_homogeneous _ (schur_isHomogeneous _ μ) (macdonaldJPolynomial_homogeneous μ),
      mapCoefficients_schur, eval_hook_product] at he
  exact he

/-- No specialization introduces a Schur coefficient outside the lower dominance ideal. -/
theorem macdonaldJAt_schur_zero (μ ν : Nat.Partition n) (x y : RationalFunction)
    (h : ¬ partitionDominanceLE ν μ) :
    hallForm RationalFunction (schur RationalFunction ν) (macdonaldJAt μ x y) = 0 := by
  have hp : hallForm ParameterPolynomial (schur ParameterPolynomial ν) (macdonaldJPolynomial μ) =
      0 := by
    apply polynomialEmbedding_injective
    rw [map_hall_homogeneous _ (schur_isHomogeneous _ ν) (macdonaldJPolynomial_homogeneous μ),
      mapCoefficients_schur, macdonaldJPolynomial_spec, map_zero, macdonaldJ, map_smul]
    have hs := (monomial_schur_lower_iff μ (homogeneousMacdonaldP μ)).mp
      (macdonaldP_dominance μ)
    change _ • hallForm RationalFunction _ (homogeneousMacdonaldP μ).val = 0
    rw [hallForm_schur_eq_schurCoeff, not_not.mp (mt (hs ν) h), smul_zero]
  have he := congrArg (evalParameters x y) hp
  rw [map_hall_homogeneous _ (schur_isHomogeneous _ ν) (macdonaldJPolynomial_homogeneous μ),
    mapCoefficients_schur, map_zero] at he
  exact he

/-- The specialized P vector with its degree retained. -/
noncomputable def ordinaryAt (μ : Nat.Partition n) (x : RationalFunction)
    (h : hookProductAt μ x t ≠ 0) : homogeneousSubmodule RationalFunction n :=
  ⟨macdonaldPAt μ x t h,
    (homogeneousSubmodule RationalFunction n).smul_mem _ (macdonaldJAt_homogeneous μ x t)⟩

/-- The normalized specialization is unitriangular in Schur coordinates. -/
theorem ordinaryAt_triangle (μ : Nat.Partition n) (x : RationalFunction)
    (h : hookProductAt μ x t ≠ 0) :
    (schurBasis RationalFunction n).repr (ordinaryAt μ x h) μ = 1 ∧
    ∀ ν, (schurBasis RationalFunction n).repr (ordinaryAt μ x h) ν ≠ 0 →
      partitionDominanceLE ν μ := by
  constructor
  · rw [← hallForm_schur_eq_schurCoeff]
    change hallForm _ _ ((hookProductAt μ x t)⁻¹ • macdonaldJAt μ x t) = 1
    rw [map_smul, smul_eq_mul, macdonaldJAt_schur_diagonal, inv_mul_cancel₀ h]
  intro ν hn
  by_contra he
  apply hn
  rw [← hallForm_schur_eq_schurCoeff]
  change hallForm _ _ ((hookProductAt μ x t)⁻¹ • macdonaldJAt μ x t) = 0
  rw [map_smul, macdonaldJAt_schur_zero μ ν x t he, smul_zero]

/-- The companion lift replaces the alphabet (1−t)X by (1−q)X before evaluation. -/
noncomputable def companionLift (μ : Nat.Partition n) : SymmetricFunction ParameterPolynomial :=
  differenceAlphabet ParameterPolynomial (MvPolynomial.X 0)
    (∑ τ : Nat.Partition n, ordinaryKostkaPolynomial τ μ • schur ParameterPolynomial τ)

/-- This second lift is homogeneous in the same symmetric-function degree. -/
theorem companionLift_homogeneous (μ : Nat.Partition n) : IsHomogeneous (companionLift μ) n := by
  unfold companionLift
  apply powerScale_isHomogeneous
  exact (homogeneousSubmodule ParameterPolynomial n).sum_mem fun τ _ =>
    (homogeneousSubmodule ParameterPolynomial n).smul_mem _ (schur_isHomogeneous _ τ)

/-- Specialization of the companion lift is polynomial in both parameters. -/
theorem companionLift_at (μ : Nat.Partition n) (x y : RationalFunction) :
    mapCoefficients (evalParameters x y) (companionLift μ) =
      differenceAlphabet RationalFunction x (∑ τ : Nat.Partition n,
        evalParameters x y (ordinaryKostkaPolynomial τ μ) • schur RationalFunction τ) := by
  rw [companionLift, mapCoefficients_differenceAlphabet, evalParameters_X, map_sum]
  simp only [mapCoefficients_smul, mapCoefficients_schur]
  rfl

/-- At independent parameters the companion lift is the first argument
of the ordinary Macdonald form on J, expressed in the Hall form. -/
theorem companionLift_parameters (μ : Nat.Partition n) :
    mapCoefficients (evalParameters q t) (companionLift μ) = macdonaldScale (macdonaldJ μ) := by
  rw [companionLift_at, ← macdonaldJAt_parameters, macdonaldJAt_ordinary]
  let f := ∑ τ : Nat.Partition n,
    evalParameters q t (ordinaryKostkaPolynomial τ μ) • schur RationalFunction τ
  exact (show differenceAlphabet RationalFunction q f =
      macdonaldScale (differenceAlphabet RationalFunction t f) by
    rw [show differenceAlphabet RationalFunction q = (oneMinusParameter 0).toAlgHom from
          (oneMinusParameter_eq_differenceAlphabet 0).symm,
        show differenceAlphabet RationalFunction t = (oneMinusParameter 1).toAlgHom from
          (oneMinusParameter_eq_differenceAlphabet 1).symm,
        AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, macdonaldScale_oneMinusT])

/-- Orthogonality after clearing denominators is an identity in the polynomial ring. -/
theorem companionLift_orthogonal {μ ν : Nat.Partition n} (hne : μ ≠ ν) :
    hallForm ParameterPolynomial (companionLift μ) (macdonaldJPolynomial ν) = 0 := by
  apply polynomialEmbedding_injective
  rw [← evalParameters_independent, map_zero, map_hall_homogeneous _
    (companionLift_homogeneous μ) (macdonaldJPolynomial_homogeneous ν),
    companionLift_parameters]
  change macdonaldForm (macdonaldJ μ) (macdonaldJAt ν q t) = _
  rw [macdonaldJAt_parameters, macdonaldJ, macdonaldJ, map_smul, map_smul,
    LinearMap.smul_apply, macdonaldP_orthogonal hne, smul_zero, smul_zero]

/-- Specializing the cleared identity requires no nonvanishing assumption. -/
theorem companionLift_orthogonal_at {μ ν : Nat.Partition n} (hne : μ ≠ ν)
    (x y : RationalFunction) :
    hallForm RationalFunction (mapCoefficients (evalParameters x y) (companionLift μ))
      (macdonaldJAt ν x y) = 0 := by
  have h := congrArg (evalParameters x y) (companionLift_orthogonal hne)
  rw [map_hall_homogeneous _ (companionLift_homogeneous μ)
    (macdonaldJPolynomial_homogeneous ν), map_zero] at h
  exact h

/-- At equal parameters the two lifts coincide. Every hook contains a positive
power of the formal parameter. -/
theorem hookProductAt_diagonal_ne_zero (μ : Nat.Partition n) : hookProductAt μ t t ≠ 0 := by
  refine prod_ne_zero_iff.mpr ?_
  intro u hu
  rw [hookFactor, ← pow_add]
  exact one_sub_parameter_pow_ne_zero 1 _ (Nat.add_pos_right _ (cellHeight_pos hu))

/-- At q=0 a hook is either 1 or 1−t^L with L positive. -/
theorem hookProductAt_zero_ne_zero (μ : Nat.Partition n) : hookProductAt μ 0 t ≠ 0 := by
  refine prod_ne_zero_iff.mpr ?_
  intro u hu
  unfold hookFactor
  by_cases he : cellArm (YoungDiagram.ofPartition μ) u = 0
  · rw [he, pow_zero, one_mul]
    exact one_sub_parameter_pow_ne_zero 1 _ (cellHeight_pos hu)
  · rw [zero_pow he, zero_mul, sub_zero]
    exact one_ne_zero

/-- On the diagonal the ordinary family is orthogonal for the Hall form. -/
theorem ordinaryAt_diagonal_orthogonal {μ ν : Nat.Partition n} (hne : μ ≠ ν) :
    hallForm RationalFunction (ordinaryAt μ t (hookProductAt_diagonal_ne_zero μ)).val
      (ordinaryAt ν t (hookProductAt_diagonal_ne_zero ν)).val = 0 := by
  have h := companionLift_orthogonal_at hne t t
  rw [companionLift_at, ← macdonaldJAt_ordinary] at h
  simp only [ordinaryAt, macdonaldPAt, map_smul, LinearMap.smul_apply, h, smul_zero]

/-- A Schur-unitriangular vector is monic in the monomial basis, with
only strictly smaller partitions in the remainder. -/
theorem triangle_of_schur (μ : Nat.Partition n) (v : homogeneousSubmodule RationalFunction n)
    (hl : (schurBasis RationalFunction n).repr v μ = 1)
    (hs : ∀ ν, (schurBasis RationalFunction n).repr v ν ≠ 0 → partitionDominanceLE ν μ) :
    OrdinaryTriangle μ v.val := by
  have hm := (monomial_schur_lower_iff μ v).mpr hs
  rw [monomial_schur_lower_leading μ v hm] at hl
  refine ⟨(monomialBasis RationalFunction n).repr v, ?_⟩
  have h := congrArg (fun f : homogeneousSubmodule RationalFunction n => f.val)
    ((monomialBasis RationalFunction n).sum_repr v)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, monomialBasis_coe] at h
  refine h.symm.trans ?_
  rw [← add_sum_erase _ _ (mem_univ μ), hl, one_smul]
  congr 1
  have he : univ.filter (fun ν => partitionDominanceLE ν μ ∧ ν ≠ μ) =
      (univ.erase μ).filter (fun ν => partitionDominanceLE ν μ) := by
    ext ν
    simp only [mem_filter, mem_erase, mem_univ, true_and, and_comm]
  rw [he, sum_filter_of_ne]
  intro ν _ hν
  exact hm ν fun e => hν (by rw [e, zero_smul])

/-- Triangularity on a homogeneous family, measured in Schur coordinates. -/
def SchurUnitriangular (f : Nat.Partition n → homogeneousSubmodule RationalFunction n) : Prop :=
  ∀ μ, (schurBasis RationalFunction n).repr (f μ) μ = 1 ∧
    ∀ ν, (schurBasis RationalFunction n).repr (f μ) ν ≠ 0 → partitionDominanceLE ν μ

/-- A linear functional that vanishes on the indicated lower ideal of a
unitriangular family vanishes on the entire corresponding Schur span. -/
theorem SchurUnitriangular.annihilate
    {f : Nat.Partition n → homogeneousSubmodule RationalFunction n}
    (hf : SchurUnitriangular f) (U : Nat.Partition n → Prop)
    (hu : ∀ i j, U i → partitionDominanceLE j i → U j)
    (L : Symmetric →ₗ[RationalFunction] RationalFunction)
    (hz : ∀ i, U i → L (f i).val = 0) (v : homogeneousSubmodule RationalFunction n)
    (hv : ∀ i, (schurBasis RationalFunction n).repr v i ≠ 0 → U i) : L v.val = 0 := by
  let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
  let b := schurBasis RationalFunction n
  have expand (w : homogeneousSubmodule RationalFunction n) :
      ∑ i, b.repr w i * L (b i).val = L w.val := by
    have hw := congrArg (fun a : homogeneousSubmodule RationalFunction n => L a.val)
      (b.sum_repr w)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      smul_eq_mul] using hw
  have hs (i : Nat.Partition n) (hi : U i) : L (b i).val = 0 := by
    let bad := univ.filter (fun j => U j ∧ L (b j).val ≠ 0)
    by_contra h
    obtain ⟨j,hj⟩ := bad.exists_minimal ⟨i,mem_filter.mpr ⟨mem_univ _,hi,h⟩⟩
    obtain ⟨huj,hn⟩ := (mem_filter.mp hj.1).2
    have he := (expand (f j)).trans (hz j huj)
    rw [sum_eq_single_of_mem j (mem_univ _), show b.repr (f j) j = 1 from (hf j).1, one_mul] at he
    · exact hn he
    intro l _ hlj
    by_cases h0 : b.repr (f j) l = 0
    · rw [h0, zero_mul]
    have hl : l ≤ j := (hf j).2 l h0
    have hu' : U l := hu _ _ huj hl
    by_cases hl0 : L (b l).val = 0
    · rw [hl0, mul_zero]
    exact (hlj (le_antisymm hl (hj.2 (mem_filter.mpr ⟨mem_univ _,hu',hl0⟩) hl))).elim
  rw [← expand v]
  apply sum_eq_zero
  intro i _
  by_cases h : b.repr v i = 0
  · rw [h, zero_mul]
  rw [hs i (hv i h), mul_zero]

/-- Unitriangular orthogonal families agree for every bilinear form
with trivial left kernel on the homogeneous component. -/
theorem SchurUnitriangular.orthogonal_unique
    {f g : Nat.Partition n → homogeneousSubmodule RationalFunction n}
    (hf : SchurUnitriangular f) (hg : SchurUnitriangular g)
    (B : LinearMap.BilinForm RationalFunction Symmetric)
    (hB : ∀ v : homogeneousSubmodule RationalFunction n,
      (∀ w : homogeneousSubmodule RationalFunction n, B v.val w.val = 0) → v = 0)
    (of' : ∀ i j, i ≠ j → B (f i).val (f j).val = 0)
    (og : ∀ i j, i ≠ j → B (g i).val (g j).val = 0) : f = g := by
  let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
  let bad := univ.filter (fun i => f i ≠ g i)
  funext μ
  by_contra h
  obtain ⟨i,hi⟩ := bad.exists_minimal ⟨μ,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  apply (mem_filter.mp hi.1).2
  apply sub_eq_zero.mp
  apply hB
  intro w
  apply hg.annihilate (fun _ => True) (by simp) _ _ w (by simp)
  intro j _
  by_cases hj : j < i
  · have he : f j = g j := by
      by_contra hn
      exact hj.not_ge (hi.2 (mem_filter.mpr ⟨mem_univ _,hn⟩) hj.le)
    rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, og _ _ hj.ne',
      ← he, of' _ _ hj.ne', sub_zero]
  refine hg.annihilate (fun l => l < i) (fun _ _ h₁ h₂ => lt_of_le_of_lt h₂ h₁)
    (B.flip (g j).val) (fun l hl => og l j (by rintro rfl; contradiction)) (f i - g i) ?_
  intro l hl
  rw [map_sub, Finsupp.sub_apply] at hl
  have hne : l ≠ i := by
    rintro rfl
    exact hl (by rw [(hf _).1, (hg _).1, sub_self])
  apply lt_of_le_of_ne _ hne
  by_contra hn
  have hf0 := not_not.mp (mt ((hf i).2 l) hn)
  have hg0 := not_not.mp (mt ((hg i).2 l) hn)
  exact hl (by rw [hf0,hg0,sub_self])

/-- At equal parameters every ordinary Macdonald polynomial is the
Schur function of the same partition. -/
theorem macdonaldPAt_diagonal (μ : Nat.Partition n) :
    macdonaldPAt μ t t (hookProductAt_diagonal_ne_zero μ) = schur RationalFunction μ := by
  let f (ν : Nat.Partition n) := ordinaryAt ν t (hookProductAt_diagonal_ne_zero ν)
  have hf : SchurUnitriangular f := fun ν => ordinaryAt_triangle ν t _
  have hg : SchurUnitriangular (schurBasis RationalFunction n) := by
    intro i
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    refine ⟨ite_eq_left trivial, fun j hj => ?_⟩
    by_cases h : i = j
    · subst j
      exact partitionDominanceLE_refl _
    · exact (hj (ite_eq_right h)).elim
  have he := hf.orthogonal_unique hg (hallForm RationalFunction)
    (fun v hv => (hallPairing_nondegenerate n).1 v fun w =>
      (hallForm_homogeneous n v w).symm.trans (hv w))
    (fun _ _ => ordinaryAt_diagonal_orthogonal)
    (fun i j h => by rw [schurBasis_coe, schurBasis_coe, hallForm_schur_schur, ite_eq_right h])
  exact (congrArg Subtype.val (congrFun he μ)).trans (schurBasis_coe _ _ _)

/-- The Hall–Littlewood scalar product. The first argument is evaluated
at X/(1−t), where t is a formal parameter. -/
noncomputable def hallLittlewoodForm : LinearMap.BilinForm RationalFunction Symmetric :=
  (hallForm RationalFunction).compl₁₂ (inverseOneMinusParameter 1).toLinearEquiv.toLinearMap
    LinearMap.id

/-- Ordinary Hall pairing after the inverse alphabet substitution. -/
theorem hallLittlewoodForm_apply (f g : Symmetric) :
    hallLittlewoodForm f g = hallForm RationalFunction (inverseOneMinusParameter 1 f) g := rfl

/-- The Hall–Littlewood power sums are orthogonal with squared norms
z_μ times the product of 1/(1−tⁱ) over the parts i of μ. -/
theorem hallLittlewoodForm_powerProduct (μ ν : Nat.Partition n) :
    hallLittlewoodForm (powerProduct RationalFunction μ) (powerProduct RationalFunction ν) =
      if μ = ν then (partitionZ μ : RationalFunction) *
        (μ.parts.map (fun i => (1 - t ^ i)⁻¹)).prod else 0 := by
  have hs : inverseOneMinusParameter 1 (powerProduct RationalFunction μ) =
      (μ.parts.map (fun i => (1 - t ^ i)⁻¹)).prod • powerProduct RationalFunction μ :=
    powerScale_powerProduct_of_nat RationalFunction
      (fun j => (((oneMinusParameterUnit 1 j)⁻¹ : RationalFunctionˣ) : RationalFunction))
      (fun i => (1 - t ^ i)⁻¹) (fun _ => rfl) μ
  rw [hallLittlewoodForm_apply, hs, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hallForm_powerProduct, hallNorm, mul_ite, mul_zero, mul_comm]

/-- Different degrees are orthogonal for the same scalar product. -/
theorem hallLittlewoodForm_of_degree {m : ℕ} (h : n ≠ m)
    (v : homogeneousSubmodule RationalFunction n)
    (w : homogeneousSubmodule RationalFunction m) :
    hallLittlewoodForm v.val w.val = 0 := by
  let u := (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 1) n).symm v
  exact hallForm_homogeneous_orthogonal RationalFunction h u w

/-- The Hall–Littlewood form has zero left kernel in each degree. -/
theorem hallLittlewoodForm_left_kernel (v : homogeneousSubmodule RationalFunction n)
    (h : ∀ w : homogeneousSubmodule RationalFunction n, hallLittlewoodForm v.val w.val = 0) :
    v = 0 := by
  let e := (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 1) n).symm
  apply e.injective
  rw [map_zero]
  exact (hallPairing_nondegenerate n).1 (e v) fun w =>
    (hallForm_homogeneous n (e v) w).symm.trans (h w)

/-- At the first parameter zero the companion lift undoes the factor (1−t)X. -/
theorem companionLift_zero (μ : Nat.Partition n) :
    mapCoefficients (evalParameters 0 t) (companionLift μ) =
      inverseOneMinusParameter 1 (macdonaldJAt μ 0 t) := by
  have h0 : differenceAlphabet RationalFunction 0 = AlgHom.id RationalFunction Symmetric := by
    apply power_algHom_ext
    intro j
    rw [differenceAlphabet_powerSum, zero_pow (show (j : ℕ) ≠ 0 from j.property.ne'), sub_zero, one_smul,
      AlgHom.id_apply]
  rw [companionLift_at, h0, AlgHom.id_apply, macdonaldJAt_ordinary,
    show differenceAlphabet RationalFunction t = (oneMinusParameter 1).toAlgHom from
      (oneMinusParameter_eq_differenceAlphabet 1).symm, AlgEquiv.coe_toAlgHom,
    inverseOneMinusParameter, AlgEquiv.symm_apply_apply]

/-- The specialized ordinary polynomials are orthogonal for the Hall–Littlewood form. -/
theorem ordinaryAt_zero_orthogonal {μ ν : Nat.Partition n} (hne : μ ≠ ν) :
    hallLittlewoodForm (ordinaryAt μ 0 (hookProductAt_zero_ne_zero μ)).val
      (ordinaryAt ν 0 (hookProductAt_zero_ne_zero ν)).val = 0 := by
  have h := companionLift_orthogonal_at hne 0 t
  rw [companionLift_zero, ← hallLittlewoodForm_apply] at h
  simp only [ordinaryAt, macdonaldPAt, map_smul, LinearMap.smul_apply, h, smul_zero]

/-- The defining conditions of the monic Hall–Littlewood P family, expressed
without Macdonald polynomials. -/
def IsHallLittlewood (f : Nat.Partition n → Symmetric) : Prop :=
  (∀ μ, OrdinaryTriangle μ (f μ)) ∧
  (∀ μ ν, μ ≠ ν → hallLittlewoodForm (f μ) (f ν) = 0)

/-- The nonsingular integral specialization at q=0 satisfies these two conditions. -/
theorem macdonaldPAt_zero_conditions (n : ℕ) :
    IsHallLittlewood (fun μ : Nat.Partition n => macdonaldPAt μ 0 t (hookProductAt_zero_ne_zero μ)) :=
  ⟨fun μ => triangle_of_schur μ (ordinaryAt μ 0 (hookProductAt_zero_ne_zero μ))
    (ordinaryAt_triangle μ 0 _).1 (ordinaryAt_triangle μ 0 _).2,
    fun _ _ => ordinaryAt_zero_orthogonal⟩

/-- The Hall–Littlewood conditions determine a unique family in each degree. -/
theorem hallLittlewood_existsUnique (n : ℕ) :
    ∃! f : Nat.Partition n → Symmetric, IsHallLittlewood f := by
  refine ⟨_, macdonaldPAt_zero_conditions n, ?_⟩
  rintro f ⟨ht,ho⟩
  choose v hv hl hs using (fun μ => (ht μ).coordinates)
  have hv' : SchurUnitriangular v := fun μ =>
    ⟨(monomial_schur_lower_leading μ (v μ) (hs μ)).trans (hl μ),
      (monomial_schur_lower_iff μ (v μ)).mp (hs μ)⟩
  let w (μ : Nat.Partition n) := ordinaryAt μ 0 (hookProductAt_zero_ne_zero μ)
  have hw : SchurUnitriangular w := fun μ => ordinaryAt_triangle μ 0 _
  have he := hv'.orthogonal_unique hw hallLittlewoodForm hallLittlewoodForm_left_kernel
    (fun i j h => by rw [hv, hv]; exact ho i j h)
    (fun _ _ => ordinaryAt_zero_orthogonal)
  funext μ
  exact (hv μ).symm.trans (congrArg Subtype.val (congrFun he μ))

/-- Monic Hall–Littlewood polynomials, selected by their own existence
and uniqueness theorem. -/
noncomputable def hallLittlewoodP : Nat.Partition n → Symmetric :=
  (hallLittlewood_existsUnique n).exists.choose

/-- Characterization by monomial triangularity and Hall–Littlewood orthogonality. -/
theorem hallLittlewood_iff (f : Nat.Partition n → Symmetric) :
    IsHallLittlewood f ↔ f = hallLittlewoodP := by
  have h : IsHallLittlewood (hallLittlewoodP (n := n)) :=
    (hallLittlewood_existsUnique n).exists.choose_spec
  exact ⟨fun hf => (hallLittlewood_existsUnique n).unique hf h, by rintro rfl; exact h⟩

/-- Ordinary P at zero first parameter is Hall–Littlewood P. -/
theorem macdonaldPAt_zero (μ : Nat.Partition n) :
    macdonaldPAt μ 0 t (hookProductAt_zero_ne_zero μ) = hallLittlewoodP μ :=
  congrFun ((hallLittlewood_iff _).mp (macdonaldPAt_zero_conditions n)) μ

end LeanSF.HKOYEPositivity
