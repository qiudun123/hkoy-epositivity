module

public import SymmetricFunctions.ModifiedOneMinus
public import SymmetricFunctions.OmegaHall
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Unit alphabet shift and its action on Macdonald modes -/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Translation by the one-letter alphabet consisting of 1, with its plethystic inverse. -/
noncomputable def oneLetterShift : SymmetricFunction R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofAlgHom
    (powerEvaluationInto R _ (fun k => powerSum R k + 1))
    (powerEvaluationInto R _ (fun k => powerSum R k - 1))
    (by
      apply power_algHom_ext
      intro k
      rw [AlgHom.comp_apply, powerEvaluationInto_powerSum, map_sub, map_one,
        powerEvaluationInto_powerSum, add_sub_cancel_right, AlgHom.id_apply])
    (by
      apply power_algHom_ext
      intro k
      rw [AlgHom.comp_apply, powerEvaluationInto_powerSum, map_add, map_one,
        powerEvaluationInto_powerSum, sub_add_cancel, AlgHom.id_apply])

/-- Translation adds one to each power sum. -/
@[simp] theorem oneLetterShift_powerSum (k : ℕ+) :
    oneLetterShift R (powerSum R k) = powerSum R k + 1 :=
  powerEvaluationInto_powerSum R _ _ k

/-- The inverse translation subtracts one from each power sum. -/
@[simp] theorem oneLetterShift_symm_powerSum (k : ℕ+) :
    (oneLetterShift R).symm (powerSum R k) = powerSum R k - 1 :=
  powerEvaluationInto_powerSum R _ _ k

/-- The translation is evaluation of the auxiliary letter at 1. -/
theorem oneLetterShift_eq_eval (f : SymmetricFunction R) :
    oneLetterShift R f = (addOneAlphabet R f).eval 1 := by
  have h : (oneLetterShift R).toAlgHom =
      ((Polynomial.aeval (1 : SymmetricFunction R)).restrictScalars R).comp
        (addOneAlphabet R) := by
    apply power_algHom_ext
    intro k
    simp
  exact DFunLike.congr_fun h f |>.trans (congrFun (Polynomial.coe_aeval_eq_eval 1) (addOneAlphabet R f))

/-- Finite expansion by complete-function adjoints, allowing any sufficient truncation. -/
theorem oneLetterShift_eq_sum (f : SymmetricFunction R) {n : ℕ}
    (hn : (addOneAlphabet R f).natDegree < n) :
    oneLetterShift R f = ∑ i ∈ Finset.range n, perp R (complete R i) f := by
  rw [oneLetterShift_eq_eval, Polynomial.eval_eq_sum_range' hn]
  simp only [one_pow, mul_one, perp_complete_eq_addOneCoefficient]

/-- Translation commutes with every Hall multiplication adjoint. -/
theorem oneLetterShift_perp (g f : SymmetricFunction R) :
    oneLetterShift R (perp R g f) = perp R g (oneLetterShift R f) := by
  let n := (addOneAlphabet R f).natDegree + (addOneAlphabet R (perp R g f)).natDegree + 1
  rw [oneLetterShift_eq_sum R _ (n := n) (by unfold n; omega),
    oneLetterShift_eq_sum R f (n := n) (by unfold n; omega), map_sum]
  exact Finset.sum_congr rfl fun i _ => perp_commute R (complete R i) g f

/-- Specialization at the empty alphabet after translation evaluates at one. -/
theorem zeroAlphabet_oneLetterShift (f : SymmetricFunction R) :
    zeroAlphabet R (oneLetterShift R f) = oneAlphabet R f := by
  have h : (zeroAlphabet R).comp (oneLetterShift R).toAlgHom = oneAlphabet R := by
    apply power_algHom_ext
    intro k
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, oneLetterShift_powerSum, map_add, map_one,
      zeroAlphabet_of_isHomogeneous_pos R (powerSum_isHomogeneous R k) k.property, zero_add]
    exact (oneAlphabet_powerSumAux R k k.property).symm
  exact DFunLike.congr_fun h f

/-- Translation of an elementary symmetric function has just two terms. -/
theorem oneLetterShift_elementary_succ (m : ℕ) :
    oneLetterShift R (elementary R (m+1)) =
      elementary R (m+1) + elementary R m := by
  let n := (addOneAlphabet R (elementary R (m+1))).natDegree
  rw [oneLetterShift_eq_sum R _ (n := 2+n) (by unfold n; omega), Finset.sum_range_add]
  have hp (i : ℕ) : perp R (complete R i) (elementary R (m+1)) =
      omega R (if i ≤ m+1 then oneAlphabet R (elementary R i) • complete R (m+1-i)
        else 0) := by
    have h := omega_perp R (elementary R i) (complete R (m+1))
    symm
    rwa [omega_elementary, omega_complete, perp_homogeneous_complete R
      (elementary_isHomogeneous R i)] at h
  rw [Finset.sum_eq_zero (s := Finset.range n) (fun i _ => by
    rw [hp, oneAlphabet_elementary_eq_zero R _ (by omega), zero_smul, ite_self, map_zero])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hp, hp]
  rw [oneAlphabet_elementary_one]
  simp [elementary_zero]

/-- Translation subtracts the preceding signed elementary coefficient, also for negative modes. -/
theorem oneLetterShift_signedElementaryInt (k : ℤ) :
    oneLetterShift R (signedElementaryInt R k) =
      signedElementaryInt R k - signedElementaryInt R (k-1) := by
  by_cases hk : k < 0
  · rw [signedElementaryInt_of_neg R hk, signedElementaryInt_of_neg R (show k-1 < 0 by omega),
      map_zero, sub_zero]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
  cases m with
  | zero => simp [signedElementaryInt, elementary_zero]
  | succ m =>
    rw [show ((m.succ : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
      signedElementaryInt_natCast, signedElementaryInt_natCast,
      map_smul, oneLetterShift_elementary_succ, smul_add, pow_succ, mul_neg_one, neg_smul,
      neg_smul, sub_eq_add_neg]

end LeanSF.SymmetricFunction

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Shifting a Macdonald mode subtracts its immediate predecessor. -/
theorem oneLetterShift_macdonaldD (k : ℤ) (f : Symmetric) :
    oneLetterShift RationalFunction (macdonaldD k f) =
      macdonaldD k (oneLetterShift RationalFunction f) -
        macdonaldD (k-1) (oneLetterShift RationalFunction f) := by
  obtain ⟨p, rfl⟩ := (powerSumAlgEquiv RationalFunction).surjective f
  induction p using MvPolynomial.induction_on generalizing k with
  | C c =>
    rw [powerSumAlgEquiv_C, MvPolynomial.C_eq_smul_one]
    simp only [map_smul, map_one, macdonaldD_one, oneLetterShift_signedElementaryInt, smul_sub]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    abel
  | mul_X p i hp =>
    let a : ℕ+ := ⟨i+1, i.succ_pos⟩
    have hd (j : ℤ) (g : Symmetric) := sub_eq_iff_eq_add.mp
      (macdonaldD_commutator_powerSum j a g)
    rw [map_mul, powerSumAlgEquiv_X, show powerSumAux RationalFunction (i+1) = powerSum RationalFunction a by rfl,
      mul_comm, hd, map_add, map_smul, map_mul, map_mul,
      oneLetterShift_powerSum, hp, hp, add_mul, one_mul, add_mul, one_mul, map_add, map_add, hd, hd,
      show k-1 + ((a : ℕ) : ℤ) = k + ((a : ℕ) : ℤ) - 1 by omega, smul_sub,
      mul_sub]
    abel

/-- Reflection of all letters after translation by 1. -/
noncomputable def reflectedOneLetterShift : Symmetric →ₐ[RationalFunction] Symmetric :=
  (degreeScale RationalFunction (-1)).comp (oneLetterShift RationalFunction).toAlgHom

/-- The first elementary function becomes its complement under the reflected shift. -/
theorem reflectedOneLetterShift_elementary :
    reflectedOneLetterShift (elementary RationalFunction 1) =
      1 - elementary RationalFunction 1 := by
  rw [reflectedOneLetterShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    oneLetterShift_elementary_succ, elementary_zero, map_add, degreeScale_elementary, map_one,
    pow_one, neg_one_smul, add_comm, sub_eq_add_neg]

/-- The reflected shift conjugates the diagonal mode to the sum of modes 0 and −1. -/
theorem reflectedOneLetterShift_D0 (f : Symmetric) :
    reflectedOneLetterShift (D0 f) =
      D0 (reflectedOneLetterShift f) + macdonaldD (-1) (reflectedOneLetterShift f) := by
  let b := degreeScale RationalFunction (-1)
  have h : b.toLinearMap.comp (D0 - macdonaldD (-1)) =
      (D0 + macdonaldD (-1)).comp b.toLinearMap := by
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨n, μ⟩
    have hμ := modifiedMacdonald_isHomogeneous μ
    have h₀ : IsHomogeneous (D0 (modifiedMacdonald μ)) n := by
      have h := macdonaldD_isHomogeneous 0 hμ
      rw [add_zero, Int.toNat_natCast] at h
      exact h
    rw [modifiedMacdonaldGlobalBasis_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      map_sub, degreeScale_of_isHomogeneous _ _ h₀, degreeScale_of_isHomogeneous _ _ hμ,
      map_smul, map_smul]
    cases n with
    | zero =>
      rw [macdonaldD_eq_zero_of_degree_lt _ hμ (by omega), map_zero, smul_zero, sub_zero, add_zero]
    | succ n =>
      have hm : IsHomogeneous (macdonaldD (-1) (modifiedMacdonald μ)) n := by
        convert macdonaldD_isHomogeneous (-1) hμ using 1
        omega
      rw [degreeScale_of_isHomogeneous _ _ hm, pow_succ, mul_neg_one, neg_smul, neg_smul,
        sub_eq_add_neg]
  have hs := DFunLike.congr_fun h (oneLetterShift RationalFunction f)
  change b (oneLetterShift RationalFunction (macdonaldD 0 f)) = _
  rw [oneLetterShift_macdonaldD]
  exact hs

end LeanSF.CoefficientField
