module

public import SymmetricFunctions.Core.SchurCharacters
public import SymmetricFunctions.Core.Macdonald
public import Papers.HKOYEPositivity.BlockSummary

/-! # A branching check for the character columns

A part equal to one lowers a single row by one. We reuse a previously
checked smaller table for these columns. Other cycle types are checked
by the integer Hall recursion, whose depth is then at most half the degree.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate

open SymmetricFunction PowerCharacter CoefficientField

/-- Shifted Jacobi–Trudi indices, with zero padding to the indicated size. -/
def offsets (d : ℕ) (μ : Shape) (i : Fin d) : ℤ :=
  ((μ[i.val]?.getD 0 : ℕ) : ℤ) - i.val

/-- Candidate partition after removing an end cell in row i. -/
def predecessor (μ : Shape) (i : Fin μ.length) : Shape :=
  (μ.set i.val (μ.get i - 1)).filter (· ≠ 0)

/-- The lower determinant must vanish or agree with a padded partition
in the preceding degree. -/
def checkLower (n : ℕ) (μ : Shape) (i : Fin μ.length) : Bool :=
  let a := lower (offsets μ.length μ) 1 i
  let ν := predecessor μ i
  !viable a || (decide (ν ∈ partitionLists (n-1)) && decide (ν.length ≤ μ.length) &&
    (List.ofFn a == List.ofFn (offsets μ.length ν)))

/-- Integer contribution of one possible predecessor. -/
def branch (n : ℕ) (ρ μ : Shape) (i : Fin μ.length) : ℤ :=
  if viable (lower (offsets μ.length μ) 1 i) then
    (tableByDegree (n-1)).chi (ρ.erase 1) (predecessor μ i) else 0

/-- Reuse lower-degree entries only for cycle types containing a fixed point. -/
def candidateCharacter (n : ℕ) (ρ μ : Shape) : ℤ :=
  if 1 ∈ ρ then (List.ofFn (branch n ρ μ)).sum else character ρ μ

/-- Check all row changes, removals of a part, and the integer values. -/
def checkDegree (n : ℕ) : Bool :=
  let S := (tableByDegree n).shapes
  (S.all fun μ => (List.ofFn (checkLower n μ)).all id) &&
  S.all fun ρ =>
    (!(decide (1 ∈ ρ)) || (decide (0 < n) && decide (ρ.erase 1 ∈ partitionLists (n-1)))) &&
    S.all fun μ => (tableByDegree n).chi ρ μ == candidateCharacter n ρ μ

/-- Padding a list of row lengths recovers the full row function. -/
theorem offsets_partition {n : ℕ} (d : ℕ) (μ : Nat.Partition n) (i : Fin d) :
    offsets d (partitionRows μ) i = (partitionPaddedRow μ i : ℤ) - i.val := by
  unfold offsets partitionRows
  by_cases hi : i.val < (YoungDiagram.ofPartition μ).rowLens.length
  · rw [List.getElem?_eq_getElem hi, YoungDiagram.get_rowLens]
    rfl
  · rw [List.getElem?_eq_none (le_of_not_gt hi), YoungDiagram.length_rowLens] at *
    rw [partitionPaddedRow_eq_zero μ (le_of_not_gt hi)]
    rfl

/-- Evaluate a list of parts as a product of power sums. -/
noncomputable def powers (ρ : Shape) : SymmetricFunction RationalFunction :=
  (ρ.map (powerSumAux RationalFunction)).prod

theorem powers_eq {n : ℕ} (ρ : Nat.Partition n) :
    powers (partitionRows ρ) = powerProduct RationalFunction ρ := by
  rw [partitionRows, ← partitionRow_ofFn, powerProduct, ← partitionRow_multiset ρ]
  rfl

theorem det_offsets {n : ℕ} (μ : Nat.Partition n) (d : ℕ)
    (hd : (partitionRows μ).length ≤ d) :
    (rows RationalFunction (offsets d (partitionRows μ))).det = schur RationalFunction μ := by
  rw [partitionRows, YoungDiagram.length_rowLens] at hd
  rw [← det_jacobiTrudiMatrixAt RationalFunction μ d hd]
  congr 1
  apply Matrix.ext
  intro i j
  change completeInt RationalFunction (offsets d (partitionRows μ) i + j.val) = _
  rw [offsets_partition]
  rfl

/-- A verified entry computes the Hall pairing even when its Jacobi–Trudi
determinant has been padded by extra zero rows in the partition. -/
def CharactersCorrect (n : ℕ) : Prop :=
  ∀ ρ ∈ partitionLists n, ∀ μ : Nat.Partition n,
    hallForm RationalFunction (powers ρ) (schur RationalFunction μ) =
      ((tableByDegree n).chi ρ (partitionRows μ) : RationalFunction)

theorem checkDegree_lower {n : ℕ} (hc : checkDegree n = true) {μ : Shape}
    (hm : μ ∈ (tableByDegree n).shapes) (i : Fin μ.length) :
    checkLower n μ i = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 μ hm
  exact List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem branch_eq {n : ℕ} {μ ρ : Shape} (i : Fin μ.length)
    (hc : checkLower n μ i = true) (hr : ρ.erase 1 ∈ partitionLists (n-1))
    (ih : CharactersCorrect (n-1)) :
    hallForm RationalFunction (powers (ρ.erase 1))
      (rows RationalFunction (lower (offsets μ.length μ) 1 i)).det =
        (branch n ρ μ i : RationalFunction) := by
  unfold branch
  split
  next hv =>
    simp only [checkLower, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨hh, hl⟩, he⟩ := hc
    obtain ⟨ν, hn⟩ := exists_partitionRows hh
    rw [List.ofFn_injective he, ← hn, det_offsets ν _ (by rwa [hn])]
    exact ih _ hr ν
  next hv => rw [det_zero _ _ hv, map_zero, Int.cast_zero]

/-- The verified branching relations imply the Hall formula by induction
on the degree. The integer recursion handles every cycle type without a one. -/
theorem characters_step {n : ℕ} (hn : n ≤ 9) (hc : checkDegree n = true)
    (ih : 0 < n → CharactersCorrect (n-1)) : CharactersCorrect n := by
  intro ρ hρ μ
  have hr : ρ ∈ (tableByDegree n).shapes := by rwa [table_shapes hn]
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 ρ hr)
  have hm := table_mem hn μ
  rw [eq_of_beq (List.all_eq_true.mp h2 _ hm), candidateCharacter]
  split
  next h =>
    simp only [h, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    have hp : powers ρ = powerSumAux RationalFunction (0+1) * powers (ρ.erase 1) := by
      rw [powers, ((List.perm_cons_erase h).map _).prod_eq, List.map_cons, List.prod_cons]
      rfl
    rw [hp, perp_adjoint, ← det_offsets μ _ le_rfl, perp_rows, map_sum, List.sum_ofFn, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => branch_eq i (checkDegree_lower hc hm i) h1.2 (ih h1.1)
  next =>
    obtain ⟨ν, rfl⟩ := exists_partitionRows hρ
    rw [powers_eq]
    exact hall_power_schur _ ν μ

/-- The ten exact branching checks, including the empty partition. -/
theorem checkDegree_through_nine {n : ℕ} (hn : n ≤ 9) : checkDegree n = true := by
  have h : (List.range 10).all checkDegree = true := by decide +kernel
  exact List.all_eq_true.mp h n (List.mem_range.mpr (by omega))

/-- The verified entries at all degrees through nine. -/
theorem characters_correct {n : ℕ} (hn : n ≤ 9) : CharactersCorrect n := by
  induction n with
  | zero => exact characters_step hn (checkDegree_through_nine hn) (by omega)
  | succ n ih =>
    exact characters_step hn (checkDegree_through_nine hn) (fun _ => ih (by omega))

/-- The integer used in the certificate is the actual power–Schur transition
coefficient over the independent-parameter field. -/
theorem chi_eq_hall {n : ℕ} (hn : n ≤ 9) (ρ μ : Nat.Partition n) :
    ((tableByDegree n).chi (partitionRows ρ) (partitionRows μ) : RationalFunction) =
      hallForm RationalFunction (powerProduct RationalFunction ρ) (schur RationalFunction μ) := by
  rw [← powers_eq]
  exact (characters_correct hn _ (partitionRows_mem ρ) μ).symm

end LeanSF.HKOYEPositivity.Certificate
