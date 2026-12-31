module

public import Papers.HKOYEPositivity.GarsiaTesler
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # The stable interpolant for a column tail

Large diagrams determine a symmetric function over the parameter field uniquely.
For a column of length r this identifies the actual stable interpolant with eᵣ[X−1]. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- Evaluation on sufficiently large partitions separates symmetric functions. -/
theorem eq_of_partitionB_evaluations (b : ℕ) (f g : Symmetric)
    (h : ∀ n : ℕ, b ≤ n → ∀ μ : Nat.Partition n,
      scalarAlphabet (partitionB μ) f = scalarAlphabet (partitionB μ) g) : f = g := by
  have hq : Function.Injective fun m : ℕ => q^m :=
    powers_injective_of_one_sub_pow_ne_zero _ _ (parameter_ne_zero 0)
      (fun j => one_sub_parameter_pow_ne_zero 0 j j.property)
  apply sub_eq_zero.mp
  apply diagramEvaluation_dense q t hq (parameter_ne_zero 1) b
  intro D hD
  rw [map_sub, sub_eq_zero, diagramEvaluation_eq_diagramAlphabet]
  have he := h D.card hD (D.toPartition rfl)
  rw [partitionB, YoungDiagram.ofPartition_toPartition] at he
  exact he

/-- Subtracting one letter before evaluating on a diagram removes the origin. -/
theorem partitionB_inverse_shift {n : ℕ} (μ : Nat.Partition n) (f : Symmetric) :
    scalarAlphabet (partitionB μ) ((oneLetterShift RationalFunction).symm f) =
      diagramPrimeAlphabet (YoungDiagram.ofPartition μ) f := by
  have he : (diagramAlphabet (YoungDiagram.ofPartition μ)).comp
      (oneLetterShift RationalFunction).symm.toAlgHom =
      diagramPrimeAlphabet (YoungDiagram.ofPartition μ) := by
    apply power_algHom_ext
    intro j
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, oneLetterShift_symm_powerSum, map_sub,
      map_one, diagramAlphabet_powerSum, diagramPrimeAlphabet_powerSum]
  exact DFunLike.congr_fun he f

/-- A column of size r has exactly r rows, also at r=0. -/
theorem single_column_length (r : ℕ) :
    partitionLength (Nat.Partition.indiscrete r).conjugate = r := by
  rw [partitionLength, partitionDiagram_conjugate_indiscrete]
  have h (i : ℕ) : i < (rectangleDiagram r 1).colLen 0 ↔ i < r := by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_rectangleDiagram]
    simp
  exact le_antisymm (not_lt.mp fun hh => (lt_irrefl _ ((h r).mp hh))) <|
    not_lt.mp fun hh => lt_irrefl _ ((h _).mpr hh)

/-- The nonempty rows of a single column all have length one. -/
theorem single_column_row {r i : ℕ} (hi : i < r) :
    partitionPaddedRow (Nat.Partition.indiscrete r).conjugate i = 1 := by
  rw [partitionPaddedRow, partitionDiagram_conjugate_indiscrete]
  have h (j : ℕ) : j < (rectangleDiagram r 1).rowLen i ↔ j < 1 := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_rectangleDiagram]
    exact and_iff_right hi
  exact le_antisymm (not_lt.mp fun hh => (lt_irrefl _ ((h 1).mp hh))) <|
    not_lt.mp fun hh => lt_irrefl _ ((h _).mpr hh)

/-- The stable-size condition is automatic in the hook range. -/
theorem single_column_stable {r n : ℕ} (hr : r < n) :
    r + partitionPaddedRow (Nat.Partition.indiscrete r).conjugate 0 ≤ n := by
  cases r with
  | zero =>
    rw [partitionPaddedRow_eq_zero _ (single_column_length 0).le]
    omega
  | succ r =>
    rw [single_column_row (Nat.succ_pos r)]
    exact hr

/-- Prefixing the row n−r to the column (1ʳ) gives the usual hook. -/
theorem stablePartition_single_column {r n : ℕ} (hr : r < n) :
    stablePartition (Nat.Partition.indiscrete r).conjugate (single_column_stable hr) =
      hookPartition n r hr := by
  let δ := (Nat.Partition.indiscrete r).conjugate
  let hn := single_column_stable hr
  have hlen : partitionLength δ = r := single_column_length r
  have hh : partitionLength (hookPartition n r hr) = partitionLength δ + 1 := by
    rw [hlen, partitionLength_hookPartition]
  have he : List.ofFn (prefixRows δ (n-r)) = List.ofFn (partitionRow (hookPartition n r hr)) := by
    rw [hookPartition_rows, List.ofFn_succ]
    simp only [prefixRows, Fin.cons_zero, Fin.cons_succ]
    have h : partitionRow δ = fun _ => 1 :=
      funext fun i => single_column_row (i.isLt.trans_eq hlen)
    rw [h, List.ofFn_const, hlen]
  rw [List.ofFn_congr hh] at he
  apply partitionPaddedRow_injective _ _ (stablePartition_length δ hn) hh.le
  intro i
  rw [stablePartition_row, List.ofFn_injective he]
  rfl

/-- The actual interpolant constructed in the general theorem is eᵣ[X−1] for the
tail (1ʳ), as an identity of symmetric functions before evaluating on diagrams. -/
theorem stableSchurInterpolant_single_column (r : ℕ) :
    stableSchurInterpolant (Nat.Partition.indiscrete r).conjugate =
      (oneLetterShift RationalFunction).symm (elementary RationalFunction r) := by
  apply eq_of_partitionB_evaluations (r+1)
  intro n hr μ
  rw [← stableSchurInterpolant_apply _ (single_column_stable hr),
    stablePartition_single_column hr, modifiedMacdonald_hook_coefficient, partitionB_inverse_shift]

/-- The hook interpolant is an admissible integral Laurent representative. -/
theorem hook_interpolant_integral (r : ℕ) :
    HasIntegralLaurentCoefficients
      ((oneLetterShift RationalFunction).symm (elementary RationalFunction r)) := by
  rw [← stableSchurInterpolant_single_column]
  exact stableSchurInterpolant_integral _

/-- The hook example in stable indexing, including the empty-tail case at size zero. -/
theorem garsiaTesler_single_column {r n : ℕ}
    (hn : r + partitionPaddedRow (Nat.Partition.indiscrete r).conjugate 0 ≤ n)
    (μ : Nat.Partition n) :
    hallForm RationalFunction (modifiedMacdonald μ)
      (schur RationalFunction (stablePartition (Nat.Partition.indiscrete r).conjugate hn)) =
      scalarAlphabet (partitionB μ)
        ((oneLetterShift RationalFunction).symm (elementary RationalFunction r)) := by
  rw [stableSchurInterpolant_apply, stableSchurInterpolant_single_column]

end LeanSF.HKOYEPositivity
