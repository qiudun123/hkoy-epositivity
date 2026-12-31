module

public import SymmetricFunctions.ModifiedOneMinus
public import SymmetricFunctions.NegativeAlphabet
public import Mathlib.Algebra.Polynomial.Roots
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Reflected one-letter evaluation of modified Macdonald functions -/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- Virtual evaluation on 1−u with an indeterminate second letter. -/
noncomputable def oneMinusLetterPolynomial :
    SymmetricFunction K →ₐ[K] Polynomial K :=
  powerEvaluationInto K _ fun j => 1 - Polynomial.X ^ (j : ℕ)

/-- Evaluation of the indeterminate recovers the scalar virtual alphabet. -/
theorem eval_oneMinusLetterPolynomial (f : SymmetricFunction K) (u : K) :
    (oneMinusLetterPolynomial K f).eval u = oneMinusLetter K u f := by
  have h : (Polynomial.aeval u).comp (oneMinusLetterPolynomial K) =
      oneMinusLetter K u := by
    apply power_algHom_ext
    intro j
    rw [AlgHom.comp_apply, oneMinusLetterPolynomial, powerEvaluationInto_powerSum,
      map_sub, map_one, map_pow, Polynomial.aeval_X, oneMinusLetter_powerSum]
  exact (congrFun (Polynomial.coe_aeval_eq_eval u).symm _).trans (DFunLike.congr_fun h f)

/-- Reversing the two virtual letters is the omega involution and a degree factor. -/
theorem oneMinusLetter_omega {n : ℕ} {f : SymmetricFunction K}
    (hf : IsHomogeneous f n) {u : K} (hu : u ≠ 0) :
    oneMinusLetter K u (omega K f) = (-u) ^ n * oneMinusLetter K u⁻¹ f := by
  have h : (oneMinusLetter K u⁻¹).comp ((degreeScale K u).comp (negativeAlphabet K)) =
      oneMinusLetter K u := by
    apply power_algHom_ext
    intro j
    rw [AlgHom.comp_apply, AlgHom.comp_apply, negativeAlphabet_powerSum, neg_one_smul, map_neg,
      degreeScale_powerSum, map_neg, map_smul, smul_eq_mul, oneMinusLetter_powerSum,
      oneMinusLetter_powerSum, inv_pow, mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hu),
      neg_sub]
  have k := DFunLike.congr_fun h (omega K f)
  rw [AlgHom.comp_apply, AlgHom.comp_apply,
    negativeAlphabet_of_isHomogeneous K (omega_isHomogeneous K hf),
    omega_apply_apply, map_smul, degreeScale_of_isHomogeneous _ _ hf, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul] at k
  exact k.symm

end LeanSF.SymmetricFunction

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Reflection of the virtual specialization gives the characteristic polynomial of the
diagram alphabet. The identity includes the value at u = 0. -/
theorem oneMinusLetter_omega_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n)
    (u : RationalFunction) :
    oneMinusLetter RationalFunction u (omega RationalFunction (modifiedMacdonald μ)) =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (cellParameterWeight c - u) := by
  have h : oneMinusLetterPolynomial RationalFunction
      (omega RationalFunction (modifiedMacdonald μ)) =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (Polynomial.C (cellParameterWeight c) -
        Polynomial.X) := by
    let : Infinite RationalFunction :=
      Infinite.of_injective (Nat.cast : ℕ → RationalFunction) Nat.cast_injective
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : RationalFunction))).mono
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    change Polynomial.eval x _ = Polynomial.eval x _
    rw [eval_oneMinusLetterPolynomial,
      oneMinusLetter_omega _ (modifiedMacdonald_isHomogeneous μ) hx0,
      oneMinusLetter_modifiedMacdonald, Polynomial.eval_prod,
      show (-x)^n = ∏ _c ∈ (YoungDiagram.ofPartition μ).cells, (-x) by
        rw [Finset.prod_const, show (YoungDiagram.ofPartition μ).cells.card = n from
          YoungDiagram.card_ofPartition μ],
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro c _
    rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, neg_mul, mul_sub,
      mul_one, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul, neg_sub]
  rw [← eval_oneMinusLetterPolynomial, h, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]

/-- One-letter evaluation after omega reads the full diagram product. -/
theorem oneAlphabet_omega_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) :
    oneAlphabet RationalFunction (omega RationalFunction (modifiedMacdonald μ)) = partitionT μ := by
  rw [← oneMinusLetter_zero, oneMinusLetter_omega_modifiedMacdonald]
  simp only [sub_zero, partitionT, diagramT]

/-- At the one-letter alphabet nabla has the same evaluation as omega. -/
theorem oneAlphabet_nabla (f : Symmetric) :
    oneAlphabet RationalFunction (nabla f) = oneAlphabet RationalFunction (omega RationalFunction f) := by
  have h : (oneAlphabet RationalFunction).toLinearMap.comp nabla.toLinearMap =
      (oneAlphabet RationalFunction).toLinearMap.comp
        (omega RationalFunction).toLinearEquiv.toLinearMap := by
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨n, μ⟩
    rw [modifiedMacdonaldGlobalBasis_apply]
    change oneAlphabet RationalFunction (nabla (modifiedMacdonald μ)) =
      oneAlphabet RationalFunction (omega RationalFunction (modifiedMacdonald μ))
    rw [nabla_modifiedMacdonald, map_smul, oneAlphabet_modifiedMacdonald, smul_eq_mul,
      mul_one, oneAlphabet_omega_modifiedMacdonald]
  exact DFunLike.congr_fun h f

/-- Evaluation at the empty alphabet equals star pairing with the constant function. -/
theorem starForm_one_left (f : Symmetric) :
    starForm 1 f = zeroAlphabet RationalFunction f := by
  have h : starForm 1 = (zeroAlphabet RationalFunction).toLinearMap := by
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨n, μ⟩
    rw [modifiedMacdonaldGlobalBasis_apply, AlgHom.toLinearMap_apply, zeroAlphabet_modifiedMacdonald]
    cases n with
    | zero =>
      rw [modifiedMacdonald_zero, starForm_apply, map_one starScale, hallForm_right_one,
        map_one (powerSumAlgEquiv RationalFunction).symm]
      simp
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      exact starForm_homogeneous_orthogonal (show 0 ≠ n+1 by omega)
        ⟨1, by
          have h := elementary_isHomogeneous RationalFunction 0
          rw [elementary_zero] at h
          exact h⟩
        ⟨_, modifiedMacdonald_isHomogeneous μ⟩
  exact DFunLike.congr_fun h f

end LeanSF.CoefficientField
