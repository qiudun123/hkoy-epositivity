module

public import SymmetricFunctions.MacdonaldIntegralForm

import all Mathlib.RingTheory.OreLocalization.Basic

/-! # A row telescoping formula for the ordinary hook product -/

@[expose] public section

namespace LeanSF.CoefficientField.HookRatio

open SymmetricFunction

variable {N w m n : ℕ}

/-- A q-product at fixed leg length. -/
noncomputable def run (l d : ℕ) : RationalFunction :=
  ∏ a ∈ Finset.range d, (1-q^a*t^(l+1))

/-- Every factor has positive t-exponent. -/
theorem run_ne (l d : ℕ) : run l d ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro a _
  exact sub_ne_zero.mpr (Ne.symm (cellParameterWeight_ne_one
    (show (l+1,a) ≠ (0,0) from by simp)))

/-- The quotient indexed by a pair of rows. It equals one for j ≤ i. -/
noncomputable def pair (μ : Nat.Partition n) (i j : ℕ) : RationalFunction :=
  let d := partitionPaddedRow μ i - partitionPaddedRow μ j
  run (j-i-1) d / run (j-i) d

/-- Hook product on a suffix of row i, expressed in increasing order of arms. -/
noncomputable def row (μ : Nat.Partition n) (i d : ℕ) : RationalFunction :=
  let D := YoungDiagram.ofPartition μ
  ∏ a ∈ Finset.range d, (1 - q^a*t^(diagramLeg D (i, partitionPaddedRow μ i - 1 - a)+1))

/-- The cells added when the lower cutoff moves from i+k to i+k+1
have leg exactly k. -/
theorem leg_interval (μ : Nat.Partition n) (i k a : ℕ)
    (h1 : partitionPaddedRow μ i - partitionPaddedRow μ (i+k) ≤ a)
    (h2 : a < partitionPaddedRow μ i - partitionPaddedRow μ (i+(k+1))) :
    diagramLeg (YoungDiagram.ofPartition μ) (i, partitionPaddedRow μ i - 1 - a) = k := by
  let j := partitionPaddedRow μ i - 1 - a
  let D := YoungDiagram.ofPartition μ
  have hm : (i+k,j) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (by
    change j < partitionPaddedRow μ (i+k)
    dsimp [j]
    omega)
  have hm' : (i+(k+1),j) ∉ D := by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    change ¬j < partitionPaddedRow μ (i+(k+1))
    dsimp [j]
    omega
  rw [YoungDiagram.mem_iff_lt_colLen] at hm hm'
  change D.colLen j - i - 1 = k
  omega

/-- Increasing the number of available rows adds one complete interval of arms. -/
theorem row_step (μ : Nat.Partition n) (i k : ℕ) :
    row μ i (partitionPaddedRow μ i - partitionPaddedRow μ (i+(k+1))) *
      run k (partitionPaddedRow μ i - partitionPaddedRow μ (i+k)) =
    row μ i (partitionPaddedRow μ i - partitionPaddedRow μ (i+k)) *
      run k (partitionPaddedRow μ i - partitionPaddedRow μ (i+(k+1))) := by
  let d := partitionPaddedRow μ i - partitionPaddedRow μ (i+k)
  let e := partitionPaddedRow μ i - partitionPaddedRow μ (i+(k+1))
  have hde : d ≤ e := Nat.sub_le_sub_left (partitionPaddedRow_antitone μ (by omega)) _
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hde
  change row μ i e * run k d = row μ i d * run k e
  rw [ha, row, row, run, run, Finset.prod_range_add, Finset.prod_range_add, mul_assoc,
    mul_comm _ (∏ _ ∈ Finset.range d, _)]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  have he : d+j < e := by rw [ha]; exact Nat.add_lt_add_left (Finset.mem_range.mp hj) d
  rw [leg_interval μ i k (d+j) (by dsimp [d]; omega) he]

/-- Telescoping through k successive row gaps leaves one terminal run. -/
theorem row_telescope (μ : Nat.Partition n) (i k : ℕ) :
    row μ i (partitionPaddedRow μ i - partitionPaddedRow μ (i+k)) =
      run (k-1) (partitionPaddedRow μ i - partitionPaddedRow μ (i+k)) *
        ∏ j ∈ Finset.range k, pair μ i (i+j) := by
  induction k with
  | zero => simp [row,run]
  | succ k ih =>
    apply mul_right_cancel₀ (run_ne k (partitionPaddedRow μ i - partitionPaddedRow μ (i+k)))
    rw [row_step, ih, Finset.prod_range_succ, pair, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel]
    field_simp [run_ne]

/-- Full row formula with the pair product extended by trivial factors. -/
theorem row_full (μ : Nat.Partition n) (hl : partitionLength μ ≤ N) (i : ℕ) (hi : i < N) :
    row μ i (partitionPaddedRow μ i) =
      run (N-i-1) (partitionPaddedRow μ i) * ∏ j ∈ Finset.range N, pair μ i j := by
  have hh := row_telescope μ i (N-i)
  rw [Nat.add_sub_of_le hi.le, partitionPaddedRow_eq_zero μ hl, Nat.sub_zero] at hh
  rw [hh]
  congr 1
  have he : ∏ j ∈ Finset.range i, pair μ i j = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hu := partitionPaddedRow_antitone μ (Finset.mem_range.mp hj).le
    simp [pair, Nat.sub_eq_zero_of_le hu, run]
  conv_rhs => rw [← Nat.add_sub_of_le hi.le, Finset.prod_range_add, he, one_mul]

/-- Reversing the row order of cells changes the column index to the arm. -/
theorem row_prod (μ : Nat.Partition n) (i : ℕ) :
    let D := YoungDiagram.ofPartition μ
    ∏ j ∈ Finset.range (D.rowLen i), (1 - q ^ diagramArm D (i,j) * t ^ (diagramLeg D (i,j)+1)) =
      row μ i (partitionPaddedRow μ i) := by
  intro D
  rw [← Finset.prod_range_reflect]
  unfold row
  apply Finset.prod_congr rfl
  intro j hj
  have hh := Finset.mem_range.mp hj
  rw [show diagramArm D (i,D.rowLen i-1-j) = j from by
    change D.rowLen i - (D.rowLen i-1-j) - 1 = j
    omega]
  rfl

/-- Product over the terminal runs and the symmetric collection of row pairs. -/
theorem product (μ : Nat.Partition n) (hl : partitionLength μ ≤ N) :
    macdonaldC μ =
      (∏ i : Fin N, run (N-i.val-1) (partitionPaddedRow μ i)) *
        ∏ i : Fin N, ∏ j : Fin N, pair μ i j := by
  rw [macdonaldC, prod_diagram_rows _ N hl, ← Fin.prod_univ_eq_prod_range]
  simp only [row_prod, row_full μ hl _ (Fin.isLt _), Fin.prod_univ_eq_prod_range]
  rw [Finset.prod_mul_distrib]

end LeanSF.CoefficientField.HookRatio
