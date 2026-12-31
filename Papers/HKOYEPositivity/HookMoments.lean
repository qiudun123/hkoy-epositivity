module

public import Papers.HKOYEPositivity.HookEvaluation
public import Papers.HKOYEPositivity.HookResidues
public import SymmetricFunctions.Models.MacdonaldModes
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Two evaluations of the hook moments

Macdonald reciprocity is used with a genuine row shape in arbitrary
positive degree. Each positive moment is both a sum over hook coordinates
and a sum of first-row residues. Distinct powers of q identify each term.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Hook

open CoefficientField SymmetricFunction

/-- The Π eigenvalue on a nonempty row omits the last factor of the
geometric complete denominator. -/
theorem pi_row (d : ℕ) :
    partitionPi (Nat.Partition.indiscrete (d+1)) = geometricCompleteDenominator RationalFunction q d := by
  induction d with
  | zero =>
    simp [partitionPi, partitionDiagram_indiscrete, diagramPi, rectangleDiagram,
      geometricCompleteDenominator]
  | succ d ih =>
    rw [partitionPi_indiscrete_succ _ (Nat.succ_pos d), ih, geometricCompleteDenominator,
      geometricCompleteDenominator, Finset.prod_range_succ, mul_comm]

/-- Cancel the 1−q in the denominator of the row eigenfunction. -/
theorem row_function (a : RationalFunction) (d : ℕ) :
    scalarAlphabet (M*a) (parameterComplete 0 d) =
      scalarAlphabet ((1-t)*a) (complete RationalFunction d) := by
  have h : (scalarAlphabet (M*a)).comp (inverseOneMinusParameter 0).toAlgHom =
      scalarAlphabet ((1-t)*a) := by
    apply power_algHom_ext
    intro j
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, inverseOneMinusParameter_powerSum,
      map_smul, smul_eq_mul, scalarAlphabet_powerSum, map_mul, adams_M,
      scalarAlphabet_powerSum, map_mul, map_sub, map_one, adams_t]
    change (1-q^(j:ℕ))⁻¹ * ((1-q^(j:ℕ))*(1-t^(j:ℕ))*_) = _
    rw [mul_assoc (1-q^_), inv_mul_cancel_left₀
      (show 1-q^(j:ℕ) ≠ 0 from one_sub_parameter_pow_ne_zero 0 j j.property)]
  exact DFunLike.congr_fun h (complete RationalFunction d)

/-- Row reciprocity reduces the modified evaluation to one complete coordinate. -/
theorem row_moment {n : ℕ} (μ : Nat.Partition n) (hn : 0 < n) (d : ℕ) (hd : 0 < d) :
    scalarAlphabet (M * partitionB (Nat.Partition.indiscrete d)) (modifiedMacdonald μ) =
      (1-q^d) * (partitionPi μ * moment μ d) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply mul_left_cancel₀ (partitionPi_ne_zero (Nat.Partition.indiscrete (r+1)))
  rw [macdonaldPi_evaluation_reciprocity _ _ hn hd, modifiedMacdonald_indiscrete, map_smul,
    smul_eq_mul, row_function, moment, pi_row, geometricCompleteDenominator,
    geometricCompleteDenominator, Finset.prod_range_succ]
  simp only [Nat.succ_eq_add_one]
  ring

/-- Positive moments of the hook coordinates, over the independent parameters. -/
theorem weight_moments {n : ℕ} (μ : Nat.Partition n) (hn : 0 < n) (d : ℕ) (hd : 0 < d) :
    (∑ j : Fin n, weight μ j * (q^j.val)^d) =
      ∑ j : Fin n, (partitionPi μ * residue μ j) * (q^j.val)^d := by
  have h := (row_hook_sum μ hn d).symm.trans (row_moment μ hn d hd)
  rw [moment_residues μ d hd, Finset.mul_sum (a := partitionPi μ)] at h
  simpa only [mul_assoc] using mul_left_cancel₀
    (show 1-q^d ≠ 0 from one_sub_parameter_pow_ne_zero 0 d hd) h

/-- Each normalized integral hook coordinate is the corresponding residue
times the diagram Π eigenvalue. -/
theorem weight_eq_residue {n : ℕ} (μ : Nat.Partition n) (j : Fin n) :
    weight μ j = partitionPi μ * residue μ j :=
  separate (weight μ) (fun i => partitionPi μ * residue μ i)
    (weight_moments μ (Nat.zero_lt_of_lt j.isLt)) j

end LeanSF.HKOYEPositivity.Hook
