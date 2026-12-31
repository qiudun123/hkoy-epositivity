module

public import SymmetricFunctions.OneLetterShift
public import SymmetricFunctions.MacdonaldNablaMode
public import SymmetricFunctions.MacdonaldPairingEvaluation
public import SymmetricFunctions.StableSchurTail
public import SymmetricFunctions.ModifiedOneOmega
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # The finite shifted star pairing for Macdonald evaluation -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The shifted pairing used to evaluate the Macdonald kernel. Both inputs are
symmetric functions of finite degree, with no completion of the algebra. -/
noncomputable def shiftedStarPairing :
    Symmetric →ₗ[RationalFunction] Symmetric →ₗ[RationalFunction] RationalFunction :=
  LinearMap.compl₁₂ starForm
    ((oneLetterShift RationalFunction).toLinearEquiv.toLinearMap.comp nabla.toLinearMap)
    reflectedOneLetterShift.toLinearMap

/-- The shifted star pairing is the pairing of the translated nabla image
with the reflected translate. -/
theorem shiftedStarPairing_apply (g f : Symmetric) :
    shiftedStarPairing g f = starForm (oneLetterShift RationalFunction (nabla g))
      (reflectedOneLetterShift f) := rfl

/-- In the second variable the vacuum gives the ordinary one-letter omega evaluation. -/
theorem shiftedStarPairing_one_right (g : Symmetric) :
    shiftedStarPairing g 1 = oneAlphabet RationalFunction (omega RationalFunction g) := by
  rw [shiftedStarPairing_apply, map_one reflectedOneLetterShift, starForm_isSymm.eq,
    starForm_one_left, zeroAlphabet_oneLetterShift, oneAlphabet_nabla]

/-- In the first variable the vacuum reads the one-letter normalization. -/
theorem shiftedStarPairing_one_left (f : Symmetric) :
    shiftedStarPairing 1 f = oneAlphabet RationalFunction f := by
  have h : (zeroAlphabet RationalFunction).comp reflectedOneLetterShift =
      oneAlphabet RationalFunction := by
    apply power_algHom_ext
    intro k
    rw [AlgHom.comp_apply, reflectedOneLetterShift, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, oneLetterShift_powerSum, map_add, degreeScale_powerSum,
      map_one, map_add, map_smul, map_one, zeroAlphabet_of_isHomogeneous_pos _
        (powerSum_isHomogeneous _ k) k.property, smul_zero, zero_add]
    exact (oneAlphabet_powerSumAux RationalFunction k k.property).symm
  rw [shiftedStarPairing_apply, nabla_one, map_one (oneLetterShift RationalFunction),
    starForm_one_left]
  exact DFunLike.congr_fun h f

/-- Multiplication by e₁ on the left becomes the diagonal mode on the right. -/
theorem shiftedStarPairing_elementary_left (g f : Symmetric) :
    shiftedStarPairing (elementary RationalFunction 1 * g) f =
      shiftedStarPairing g (D0 f) := by
  rw [shiftedStarPairing_apply, shiftedStarPairing_apply, nabla_elementary_one_intertwining, map_neg,
    oneLetterShift_macdonaldD, neg_sub, map_sub, LinearMap.sub_apply, reflectedOneLetterShift_D0,
    map_add, ← D0_star_adjoint, starForm_isSymm.eq _ (macdonaldD (-1) _),
    macdonaldD_neg_one_adjoint_global, starForm_isSymm.eq _ (macdonaldD 1 _), sub_eq_add_neg]
  rfl

/-- Multiplication by e₁ on the right becomes one minus the negative-index neighbor on the left. -/
theorem shiftedStarPairing_elementary_right (g f : Symmetric) :
    shiftedStarPairing g (elementary RationalFunction 1 * f) =
      shiftedStarPairing (g - macdonaldD (-1) g) f := by
  rw [shiftedStarPairing_apply, shiftedStarPairing_apply, map_mul,
    reflectedOneLetterShift_elementary, sub_mul, one_mul, map_sub, map_sub, map_sub,
    nabla_macdonaldD_neg_one, starPerp_apply, oneLetterShift_perp, map_sub, LinearMap.sub_apply,
    starForm_isSymm.eq _ (elementary RationalFunction 1 * _), starPerp_adjoint,
    starForm_isSymm.eq (reflectedOneLetterShift f), starPerp_apply]

/-- The shifted star pairing with a modified Macdonald function is evaluation
on 1 − M Bμ after applying the omega involution. -/
theorem shiftedStarPairing_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) (g : Symmetric) :
    shiftedStarPairing g (modifiedMacdonald μ) =
      scalarAlphabet (partitionCandidateEigenvalue μ) (omega RationalFunction g) :=
  macdonaldPairing_modifiedMacdonald shiftedStarPairing shiftedStarPairing_elementary_left
    shiftedStarPairing_elementary_right shiftedStarPairing_one_right shiftedStarPairing_one_left μ g

/-- Move the sign of the letters from the reflected shift to the first argument. -/
theorem shiftedStarPairing_hall (g f : Symmetric) :
    shiftedStarPairing g f =
      hallForm RationalFunction
        (negativeAlphabet RationalFunction
          (multiplyM (oneLetterShift RationalFunction (nabla g))))
        (oneLetterShift RationalFunction f) := by
  rw [shiftedStarPairing_apply, starForm_apply, reflectedOneLetterShift, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, degreeScale_eq_powerScale, ← hallForm_powerScale_adjoint,
    ← degreeScale_eq_powerScale, starScale_eq_omega_multiplyM]
  rfl

/-- The standard scalar eigenvalue alphabet arises by applying the affine substitution
X ↦ 1 − M X to a diagram alphabet. -/
theorem scalarAlphabet_affine (a : RationalFunction) (f : Symmetric) :
    scalarAlphabet a (negativeAlphabet RationalFunction
      (multiplyM (oneLetterShift RationalFunction f))) =
      scalarAlphabet (1 - M * a) f := by
  have h : (((scalarAlphabet a).comp (negativeAlphabet RationalFunction)).comp
      multiplyM.toAlgHom).comp (oneLetterShift RationalFunction).toAlgHom =
      scalarAlphabet (1 - M * a) := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, oneLetterShift_powerSum, map_add,
      map_one, multiplyM_powerSum, map_smul, negativeAlphabet_powerSum, scalarAlphabet_powerSum,
      smul_eq_mul, map_sub, map_mul, adams_M]
    ring
  exact DFunLike.congr_fun h f

/-- A single symmetric function, independent of the diagram and its size, whose
evaluation gives the Hall coefficient of a translated modified Macdonald function. -/
noncomputable def macdonaldEvaluationTransform (h : Symmetric) : Symmetric :=
  negativeAlphabet RationalFunction (multiplyM (oneLetterShift RationalFunction
    (omega RationalFunction (nabla.symm ((oneLetterShift RationalFunction).symm
      (divideM (negativeAlphabet RationalFunction h)))))))

/-- Finite Macdonald reciprocity in the form needed for stable Schur coefficients. -/
theorem macdonaldEvaluationTransform_apply {n : ℕ} (μ : Nat.Partition n) (h : Symmetric) :
    scalarAlphabet (partitionB μ) (macdonaldEvaluationTransform h) =
      hallForm RationalFunction h
        (oneLetterShift RationalFunction (modifiedMacdonald μ)) := by
  rw [macdonaldEvaluationTransform, scalarAlphabet_affine]
  change scalarAlphabet (partitionCandidateEigenvalue μ) (omega RationalFunction _) = _
  rw [← shiftedStarPairing_modifiedMacdonald, shiftedStarPairing_hall,
    LinearEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, multiplyM_divideM,
    show negativeAlphabet RationalFunction (negativeAlphabet RationalFunction h) = h from
      DFunLike.congr_fun (negativeAlphabet_comp_self RationalFunction) h]

/-- The stable Schur interpolant of the tail δ, with no size parameter. -/
noncomputable def stableSchurInterpolant {r : ℕ} (δ : Nat.Partition r) : Symmetric :=
  macdonaldEvaluationTransform (schurTail RationalFunction δ)

/-- The Garsia–Tesler evaluation identity in the ambient rational function field.
The same interpolant works for every admissible first row and every diagram. -/
theorem stableSchurInterpolant_apply {r n : ℕ} (δ : Nat.Partition r)
    (hn : r + partitionPaddedRow δ 0 ≤ n) (μ : Nat.Partition n) :
    hallForm RationalFunction (modifiedMacdonald μ)
      (schur RationalFunction (stablePartition δ hn)) =
      scalarAlphabet (partitionB μ) (stableSchurInterpolant δ) := by
  rw [stableSchurInterpolant, macdonaldEvaluationTransform_apply,
    hallForm_schurTail_oneLetterShift RationalFunction δ hn (modifiedMacdonald_isHomogeneous μ)]

/-- For a fixed Schur shape, its coefficient is a single diagram-alphabet evaluation
uniformly over all modified Macdonald functions of that degree. -/
theorem exists_macdonaldSchurCoefficient_alphabet {n : ℕ} (τ : Nat.Partition n) :
    ∃ K : Symmetric, ∀ μ : Nat.Partition n,
      hallForm RationalFunction (modifiedMacdonald μ) (schur RationalFunction τ) =
        scalarAlphabet (partitionB μ) K := by
  obtain ⟨r, δ, hn, rfl, _, _⟩ := exists_stablePartition τ
  exact ⟨stableSchurInterpolant δ, stableSchurInterpolant_apply δ hn⟩

end LeanSF.CoefficientField
