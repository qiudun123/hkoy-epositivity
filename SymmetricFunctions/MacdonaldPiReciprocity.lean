module

public import SymmetricFunctions.MacdonaldShiftedReciprocity
public import SymmetricFunctions.PiStarElementaryPowerSum
public import SymmetricFunctions.MacdonaldSingleRowThetaRecurrence
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Macdonald evaluation reciprocity for the diagram alphabet

Reflecting and translating one side of the shifted pairing realizes
evaluation at M Bν. Applying Π to the other side makes the two positive
degree arguments interchangeable. The diagonal mode and multiplication
by e₁ are adjoint after taking the complement of the diagonal mode.
These identities and the one-box spectrum determine the pairing.
-/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Multiplication by e₁ on the right of the shifted pairing gives the
negative-index neighbor on the left after taking the complement. -/
theorem shiftedStarPairing_down (g f : Symmetric) :
    shiftedStarPairing (macdonaldD (-1) g) f =
      shiftedStarPairing g f - shiftedStarPairing g (elementary RationalFunction 1 * f) := by
  rw [shiftedStarPairing_elementary_right, map_sub, LinearMap.sub_apply, sub_sub_cancel]

/-- Adjointness of the two modes follows by taking the commutator of the
neighboring mode with multiplication by the first elementary function. -/
theorem shiftedStarPairing_diagonal (g f : Symmetric) :
    shiftedStarPairing (D0 g) f = -shiftedStarPairing g (macdonaldD 1 f) := by
  have h := macdonaldD_commutator_elementary_one (-1) g
  rw [show (-1 : ℤ)+1=0 by decide] at h
  have h' := macdonaldD_commutator_elementary_one 0 f
  rw [zero_add] at h'
  have h₁ := congrArg (fun x => shiftedStarPairing x f) h
  have h₂ := congrArg (shiftedStarPairing g) h'
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    shiftedStarPairing_down, shiftedStarPairing_elementary_left] at h₁ h₂
  apply mul_left_cancel₀ M_ne_zero
  rw [mul_neg, D0, ← h₁, ← h₂]
  dsimp only [D0]
  ring

/-- The diagram pairing is the reflected shifted pairing weighted by Π. -/
noncomputable def diagramPiPairing :
    Symmetric →ₗ[RationalFunction] Symmetric →ₗ[RationalFunction] RationalFunction :=
  LinearMap.compl₁₂ shiftedStarPairing reflectedOneLetterShift.toLinearMap macdonaldPi.toLinearMap

/-- Formula of the diagram pairing before evaluation on the eigenbasis. -/
theorem diagramPiPairing_apply (g f : Symmetric) :
    diagramPiPairing g f = shiftedStarPairing (reflectedOneLetterShift g) (macdonaldPi f) := rfl

/-- The reflection of the shifted evaluation replaces the spectral alphabet
1 − M B by its complement M B. -/
theorem scalarAlphabet_omega_reflected (a : RationalFunction) (g : Symmetric) :
    scalarAlphabet a (omega RationalFunction (reflectedOneLetterShift g)) =
      scalarAlphabet (1 - a) g := by
  have h : ((scalarAlphabet a).comp (omega RationalFunction).toAlgHom).comp
      reflectedOneLetterShift = scalarAlphabet (1 - a) := by
    apply power_algHom_ext
    intro k
    simp only [reflectedOneLetterShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      oneLetterShift_powerSum, map_add, degreeScale_powerSum, map_one, map_smul,
      omega_powerSum, scalarAlphabet_powerSum, map_sub, smul_eq_mul]
    have hs : (-1 : RationalFunction) ^ (k : ℕ) * (-1) ^ ((k : ℕ)-1) = -1 := by
      have hk : (-1 : RationalFunction) ^ (k : ℕ) = (-1) ^ ((k : ℕ)-1) * (-1) := by
        rw [← pow_succ, show (k : ℕ)-1+1 = k from Nat.sub_add_cancel k.property]
      rw [hk, mul_right_comm, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_mul]
    rw [← mul_assoc, hs]
    ring
  exact DFunLike.congr_fun h g

/-- The eigenbasis formula, valid even for an empty diagram. -/
theorem diagramPiPairing_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) (g : Symmetric) :
    diagramPiPairing g (modifiedMacdonald μ) =
      partitionPi μ * scalarAlphabet (M * partitionB μ) g := by
  rw [diagramPiPairing_apply, macdonaldPi_modifiedMacdonald, map_smul, smul_eq_mul,
    shiftedStarPairing_modifiedMacdonald, scalarAlphabet_omega_reflected]
  change _ * scalarAlphabet (1 - (1 - M * partitionB μ)) _ = _
  rw [sub_sub_cancel]

/-- Multiplication by e₁ on the left becomes the complementary diagonal mode. -/
theorem diagramPiPairing_elementary_left (g f : Symmetric) :
    diagramPiPairing (elementary RationalFunction 1 * g) f = diagramPiPairing g (f - D0 f) := by
  rw [diagramPiPairing_apply, diagramPiPairing_apply, map_mul, reflectedOneLetterShift_elementary,
    sub_mul, one_mul, map_sub, LinearMap.sub_apply, shiftedStarPairing_elementary_left,
    D0_macdonaldPi, map_sub, map_sub]

/-- The mirror identity holds on the positive-degree ideal. -/
theorem diagramPiPairing_elementary_right (g f : Symmetric) (hf : zeroAlphabet RationalFunction f = 0) :
    diagramPiPairing g (elementary RationalFunction 1 * f) = diagramPiPairing (g - D0 g) f := by
  rw [diagramPiPairing_apply, diagramPiPairing_apply, macdonaldPi_elementary_one_intertwining f hf,
    map_add, map_sub, reflectedOneLetterShift_D0, map_sub, LinearMap.sub_apply,
    map_add, LinearMap.add_apply, shiftedStarPairing_diagonal, shiftedStarPairing_down]
  ring

/-- Evaluation on the scalar alphabet M is the ordinary one-letter evaluation
of a function with its alphabet scaled by M. -/
theorem scalarAlphabet_M (f : Symmetric) :
    scalarAlphabet M f = oneAlphabet RationalFunction (multiplyM f) := by
  have h : (oneAlphabet RationalFunction).comp multiplyM.toAlgHom = scalarAlphabet M := by
    apply power_algHom_ext
    intro k
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, multiplyM_powerSum, map_smul, smul_eq_mul,
      scalarAlphabet_powerSum, adams_M, show oneAlphabet RationalFunction
        (powerSum RationalFunction k) = 1 from oneAlphabet_powerSumAux _ _ k.property, mul_one]
  exact DFunLike.congr_fun h.symm f

/-- For a function of degree n, evaluation at M is its star pairing with eₙ. -/
theorem starForm_elementary_eq_scalarAlphabet_M (n : ℕ) (f : Symmetric) (hf : IsHomogeneous f n) :
    starForm (elementary RationalFunction n) f = scalarAlphabet M f := by
  rw [starForm_apply, starScale_elementary, scalarAlphabet_M]
  change hallForm RationalFunction
    (powerScaleEquiv RationalFunction denominatorUnit (complete RationalFunction n)) f = _
  rw [hallForm_powerScaleEquiv_adjoint, (hallForm_isSymm RationalFunction).eq, ← schur_indiscrete]
  exact hallForm_singleRow_eq_oneAlphabet n ⟨_, multiplyM_isHomogeneous hf⟩

/-- On elements of positive degree the one-box evaluation is M Bμ Πμ. -/
theorem scalarAlphabet_M_modifiedMacdonald {n : ℕ} (μ : Nat.Partition (n+1)) :
    scalarAlphabet M (modifiedMacdonald μ) = M * partitionB μ * partitionPi μ := by
  have h := congrArg (fun x => starForm x (modifiedMacdonald μ))
    (D0_macdonaldPi_divideM_elementary_succ n)
  have he : starForm (divideM (elementary RationalFunction (n+1))) (modifiedMacdonald μ) = 1 := by
    rw [starForm_apply, starScale_eq_omega_multiplyM, multiplyM_divideM, omega_elementary,
      ← schur_indiscrete, (hallForm_isSymm RationalFunction).eq]
    exact (hallForm_singleRow_eq_oneAlphabet (n+1)
      ⟨_,modifiedMacdonald_isHomogeneous μ⟩).trans (oneAlphabet_modifiedMacdonald μ)
  rw [map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply,
    D0_star_adjoint, modifiedMacdonald_eigenvalue, map_smul, smul_eq_mul,
    macdonaldPi_star_adjoint, macdonaldPi_modifiedMacdonald, map_smul, smul_eq_mul,
    he, mul_one, starForm_elementary_eq_scalarAlphabet_M _ _ (modifiedMacdonald_isHomogeneous μ)] at h
  change (1-M*partitionB μ)*partitionPi μ-partitionPi μ = -_ at h
  rw [sub_mul, one_mul, sub_right_comm, sub_self, zero_sub, neg_inj] at h
  exact h.symm

/-- The one-box alphabet has one letter of weight 1. -/
theorem diagramPiPairing_oneBox (g : Symmetric) :
    diagramPiPairing g (elementary RationalFunction 1) = scalarAlphabet M g := by
  have hb : partitionB (Nat.Partition.indiscrete 1) = 1 := by
    simp [partitionB, partitionDiagram_indiscrete, diagramB_rectangle]
  have hp : partitionPi (Nat.Partition.indiscrete 1) = 1 := by
    simp [partitionPi, partitionDiagram_indiscrete, diagramPi, rectangleDiagram]
  rw [← modifiedMacdonald_one, diagramPiPairing_modifiedMacdonald, hb, hp, mul_one, one_mul]

/-- The only discrepancy at the one-box label is the constant term of the other argument. -/
theorem diagramPiPairing_elementary_difference (g : Symmetric) :
    diagramPiPairing g (elementary RationalFunction 1) -
      diagramPiPairing (elementary RationalFunction 1) g = zeroAlphabet RationalFunction g := by
  have h : diagramPiPairing.flip (elementary RationalFunction 1) -
      diagramPiPairing (elementary RationalFunction 1) = (zeroAlphabet RationalFunction).toLinearMap := by
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨n,μ⟩
    rw [modifiedMacdonaldGlobalBasis_apply, LinearMap.sub_apply, LinearMap.flip_apply,
      diagramPiPairing_oneBox, diagramPiPairing_modifiedMacdonald, ← powerSum_one RationalFunction,
      scalarAlphabet_powerSum]
    cases n with
    | zero =>
      have hb : partitionB μ = 0 := by
        rw [Subsingleton.elim μ (Nat.Partition.indiscrete 0)]
        simp [partitionB, partitionDiagram_indiscrete, diagramB_rectangle]
      simp only [modifiedMacdonald_zero, map_one, hb, mul_zero, map_zero, sub_zero,
        AlgHom.toLinearMap_apply]
    | succ n =>
      rw [scalarAlphabet_M_modifiedMacdonald, adams_one, AlgHom.id_apply, AlgHom.toLinearMap_apply,
        zeroAlphabet_of_isHomogeneous_pos _ (modifiedMacdonald_isHomogeneous μ) (Nat.succ_pos _)]
      ring
  exact DFunLike.congr_fun h g

/-- The discrepancy of the two orders at a modified eigenvector. Its
domain is the positive-degree ideal, preserved by g ↦ g − e₁g. -/
noncomputable def diagramPiDefect {n : ℕ} (μ : Nat.Partition n)
    (g : {f : Symmetric // zeroAlphabet RationalFunction f = 0}) : RationalFunction :=
  diagramPiPairing g.val (modifiedMacdonald μ) - diagramPiPairing (modifiedMacdonald μ) g.val

/-- The map on the positive-degree ideal that separates the eigenfunction equations. -/
noncomputable def elementaryComplement (g : {f : Symmetric // zeroAlphabet RationalFunction f = 0}) :
    {f : Symmetric // zeroAlphabet RationalFunction f = 0} :=
  ⟨g.val - elementary RationalFunction 1 * g.val, by rw [map_sub, map_mul, g.property, mul_zero, sub_zero]⟩

/-- The two multiplication laws give the same simple spectrum for the discrepancy. -/
theorem diagramPiDefect_eigen {n : ℕ} (μ : Nat.Partition n)
    (g : {f : Symmetric // zeroAlphabet RationalFunction f = 0}) :
    diagramPiDefect μ (elementaryComplement g) =
      partitionCandidateEigenvalue μ * diagramPiDefect μ g := by
  simp only [diagramPiDefect, elementaryComplement, map_sub, LinearMap.sub_apply,
    diagramPiPairing_elementary_left, diagramPiPairing_elementary_right _ _ g.property,
    modifiedMacdonald_eigenvalue, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- If the two orders agree at a shape they agree in the prescribed
weighted sum over all one-box extensions of that shape. -/
theorem diagramPiDefect_up {n : ℕ} (hn : 0 < n) (μ : Nat.Partition n)
    (h : ∀ g, diagramPiDefect μ g = 0)
    (g : {f : Symmetric // zeroAlphabet RationalFunction f = 0}) :
    ∑ ν : Nat.Partition (n+1), modifiedMacdonaldUp μ ν * diagramPiDefect ν g = 0 := by
  have hh : IsHomogeneous (elementary RationalFunction 1 * modifiedMacdonald μ) (n+1) := by
    rw [mul_comm]
    exact (modifiedMacdonald_isHomogeneous μ).mul (elementary_isHomogeneous RationalFunction 1)
  have hd : zeroAlphabet RationalFunction (D0 g.val) = 0 := by
    rw [← starForm_one_left, ← D0_star_adjoint, D0_one, starForm_one_left, g.property]
  have he := h ⟨g.val - D0 g.val, by rw [map_sub, g.property, hd, sub_zero]⟩
  change diagramPiPairing (g.val - D0 g.val) (modifiedMacdonald μ) -
    diagramPiPairing (modifiedMacdonald μ) (g.val - D0 g.val) = 0 at he
  rw [← diagramPiPairing_elementary_left,
    ← diagramPiPairing_elementary_right g.val _ (zeroAlphabet_of_isHomogeneous_pos _
      (modifiedMacdonald_isHomogeneous μ) hn)] at he
  rw [← modifiedMacdonald_sum_repr hh] at he
  simpa only [diagramPiDefect, modifiedMacdonaldUp, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] using he

/-- Distinct eigenvalues separate each one-box extension, starting from
the one-box identity. The positive-degree pairing is therefore symmetric. -/
theorem diagramPiDefect_zero {n : ℕ} (μ : Nat.Partition (n+1)) :
    ∀ g, diagramPiDefect μ g = 0 := by
  induction n with
  | zero =>
    have hμ : μ = Nat.Partition.indiscrete 1 := by
      apply partitionRowPrefix_injective
      rintro (_ | j)
      · simp
      exact (partitionRowPrefix_stable μ ((partitionLength_le_degree μ).trans (by omega))).trans
        (partitionRowPrefix_stable _ ((partitionLength_le_degree _).trans (by omega))).symm
    subst μ
    intro g
    rw [diagramPiDefect, modifiedMacdonald_one, diagramPiPairing_elementary_difference, g.property]
  | succ n ih =>
    obtain ⟨ν,hν⟩ := exists_modifiedMacdonaldUp μ
    exact eigenfunction_sum_separate elementaryComplement partitionCandidateEigenvalue
      (partitionCandidateEigenvalue_injective _) diagramPiDefect diagramPiDefect_eigen
      (modifiedMacdonaldUp ν) (diagramPiDefect_up (Nat.succ_pos _) ν (ih ν)) μ hν

/-- Macdonald reciprocity in the diagram alphabet for arbitrary two
nonempty partitions, with no relation imposed between their degrees. -/
theorem macdonaldPi_evaluation_reciprocity {m n : ℕ} (μ : Nat.Partition m) (ν : Nat.Partition n)
    (hm : 0 < m) (hn : 0 < n) :
    partitionPi ν * scalarAlphabet (M * partitionB ν) (modifiedMacdonald μ) =
      partitionPi μ * scalarAlphabet (M * partitionB μ) (modifiedMacdonald ν) := by
  cases n with
  | zero => omega
  | succ n =>
    have h := diagramPiDefect_zero ν ⟨modifiedMacdonald μ,
      zeroAlphabet_of_isHomogeneous_pos _ (modifiedMacdonald_isHomogeneous μ) hm⟩
    rw [diagramPiDefect, sub_eq_zero, diagramPiPairing_modifiedMacdonald,
      diagramPiPairing_modifiedMacdonald] at h
    exact h

end LeanSF.CoefficientField
