module

public import SymmetricFunctions.ThetaElementaryD1Convolution
public import SymmetricFunctions.MacdonaldDegreeOne
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.LinearCombination

/-! Pi applied to a positive divided elementary function is a divided power
sum. The proof uses the actual D0 equation and separation from degree zero. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem macdonaldPi_elementary_one :
    macdonaldPi (elementary RationalFunction 1) = elementary RationalFunction 1 := by
  have hp : partitionPi (Nat.Partition.indiscrete 1) = 1 := by
    simp [partitionPi, partitionDiagram_indiscrete, diagramPi, rectangleDiagram]
  simpa only [modifiedMacdonald_one, hp, one_smul] using
    macdonaldPi_modifiedMacdonald (Nat.Partition.indiscrete 1)

theorem D0_macdonaldPi_divideM_elementary_succ (n : ℕ) :
    D0 (macdonaldPi (divideM (elementary RationalFunction (n + 1)))) -
        macdonaldPi (divideM (elementary RationalFunction (n + 1))) =
      -elementary RationalFunction (n + 1) := by
  let : CommRing Symmetric := inferInstance
  have hD := D0_mul_divideM_elementary_succ n (1 : Symmetric)
  have h1 : macdonaldD 1 (1 : Symmetric) = -elementary RationalFunction 1 := by
    simpa only [Nat.cast_one, pow_one, neg_one_smul] using macdonaldD_one_nat 1
  rw [D0_one, mul_one, h1, mul_neg] at hD
  have hi : macdonaldPi.symm (elementary RationalFunction 1) =
      elementary RationalFunction 1 := by
    apply macdonaldPi.injective
    rw [LinearEquiv.apply_symm_apply, macdonaldPi_elementary_one]
  have ht : macdonaldPi (divideM (elementary RationalFunction n) *
      elementary RationalFunction 1) = elementary RationalFunction (n + 1) := by
    have h := theta_of_isHomogeneous_pos (elementary RationalFunction n)
      (elementary_isHomogeneous RationalFunction 1) (by decide : 0 < 1)
    rw [hi] at h
    exact h.symm.trans (thetaElementary_elementary_one n)
  rw [D0_macdonaldPi, ← map_sub, hD, map_neg, ht]

theorem D0_powerSum (n : ℕ+) :
    D0 (powerSum RationalFunction n) = powerSum RationalFunction n +
      plethysticDenominator n •
        ((-1 : RationalFunction) ^ (n : ℕ) • elementary RationalFunction n) := by
  change polynomialCoefficientContract RationalFunction Symmetric
    (fun r => signedElementaryInt RationalFunction (0 + r))
      (addMAlphabet (powerSum RationalFunction n)) = _
  rw [addMAlphabet_powerSum, map_add, polynomialCoefficientContract_C, map_smul,
    Polynomial.X_pow_eq_monomial, polynomialCoefficientContract_monomial]
  simp only [zero_add, signedElementaryInt_natCast, pow_zero, elementary_zero,
    one_smul, one_mul, mul_one]

theorem macdonaldPi_divideM_elementary (n : ℕ+) :
    macdonaldPi (divideM (elementary RationalFunction (n : ℕ))) =
      ((-1 : RationalFunction) ^ ((n : ℕ) - 1) / plethysticDenominator n) •
        powerSum RationalFunction n := by
  let : CommRing Symmetric := inferInstance
  have hg := macdonaldPi_isHomogeneous
    (divideM_isHomogeneous (elementary_isHomogeneous RationalFunction (n : ℕ)))
  have hh : IsHomogeneous
      (((-1 : RationalFunction) ^ ((n : ℕ) - 1) / plethysticDenominator n) •
        powerSum RationalFunction n) (n : ℕ) :=
    (homogeneousSubmodule RationalFunction (n : ℕ)).smul_mem _
      (powerSum_isHomogeneous RationalFunction n)
  have hsign : (-1 : RationalFunction) ^ ((n : ℕ) - 1) * (-1) ^ (n : ℕ) = -1 := by
    have hn : (-1 : RationalFunction) ^ (n : ℕ) =
        (-1) ^ ((n : ℕ) - 1) * (-1) := by
      rw [← pow_succ]
      exact congrArg (fun m : ℕ => (-1 : RationalFunction) ^ m)
        (Nat.sub_add_cancel n.property).symm
    rw [hn, ← mul_assoc, ← mul_pow]
    norm_num
  have hs : (((-1 : RationalFunction) ^ ((n : ℕ) - 1) / plethysticDenominator n) *
      plethysticDenominator n) * (-1) ^ (n : ℕ) = -1 := by
    rw [div_mul_cancel₀ _ (plethysticDenominator_ne_zero n), hsign]
  have hp : D0
      (((-1 : RationalFunction) ^ ((n : ℕ) - 1) / plethysticDenominator n) •
        powerSum RationalFunction n) -
      ((-1 : RationalFunction) ^ ((n : ℕ) - 1) / plethysticDenominator n) •
        powerSum RationalFunction n = -elementary RationalFunction (n : ℕ) := by
    rw [map_smul, D0_powerSum, smul_add, add_sub_cancel_left, smul_smul, smul_smul,
      hs, neg_one_smul]
  have he : partitionCandidateEigenvalue (Nat.Partition.indiscrete 0) = 1 := by
    rw [partitionCandidateEigenvalue_indiscrete]
    change t + (1 - t) * q ^ 0 = 1
    ring
  have hi := shiftedD0_injOn_of_degree_ne (n := (n : ℕ)) (m := 0)
    (Nat.ne_of_gt n.property) (Nat.Partition.indiscrete 0)
  rw [he] at hi
  apply hi hg hh
  simp only [one_smul]
  have h := D0_macdonaldPi_divideM_elementary_succ ((n : ℕ) - 1)
  rw [show (n : ℕ) - 1 + 1 = (n : ℕ) from Nat.sub_add_cancel n.property] at h
  exact h.trans hp.symm

theorem plethysticDenominator_smul_macdonaldPi_divideM_elementary (n : ℕ+) :
    plethysticDenominator n •
        macdonaldPi (divideM (elementary RationalFunction (n : ℕ))) =
      (-1 : RationalFunction) ^ ((n : ℕ) - 1) • powerSum RationalFunction n := by
  rw [macdonaldPi_divideM_elementary, smul_smul]
  congr 1
  exact mul_div_cancel₀ _ (plethysticDenominator_ne_zero n)

end LeanSF.CoefficientField
