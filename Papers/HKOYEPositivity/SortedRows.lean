module

public import SymmetricFunctions.Core.Macdonald
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Sorting the shifted rows of a partition

The tuple has length n+1 even for the empty diagram. The final coordinate
is the maximum both before and after sorting. This boundary value and
a gap estimate guarantee exact subtraction of k times the row index.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open Finset

/-- The tuple y of Lemma 5.2, with zero-based row numbers. -/
def shifted {n : ℕ} (μ : Nat.Partition n) (k : ℕ) (i : Fin (n+1)) : ℕ :=
  partitionPaddedRow μ i + k * i.val

/-- The increasing rearrangement of the shifted rows. -/
noncomputable def ordered {n : ℕ} (μ : Nat.Partition n) (k : ℕ) : Fin (n+1) → ℕ :=
  shifted μ k ∘ Tuple.sort (shifted μ k)

theorem ordered_monotone {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    Monotone (ordered μ k) := Tuple.monotone_sort _

/-- A positive row costs at least one cell in every preceding row. -/
theorem paddedRow_bound {n : ℕ} (μ : Nat.Partition n) (i : ℕ) :
    partitionPaddedRow μ i ≤ n - i := by
  by_cases hi : partitionPaddedRow μ i = 0
  · simp [hi]
  have hsum : i ≤ partitionRowPrefix μ i := by
    calc
      i = ∑ _ ∈ range i, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        exact (Nat.one_le_iff_ne_zero.mpr hi).trans
          (partitionPaddedRow_antitone μ (mem_range.mp hj).le)
  have hle : partitionRowPrefix μ (i+1) ≤ n := by
    have h := partitionRowPrefix_stable μ
      (show partitionLength μ ≤ i+1+n by have := partitionLength_le_degree μ; omega)
    refine le_trans ?_ h.le
    unfold partitionRowPrefix
    exact sum_le_sum_of_subset (range_mono (by omega))
  rw [partitionRowPrefix_succ] at hle
  omega

theorem shifted_last {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    shifted μ k (Fin.last n) = k * n := by
  rw [shifted, Fin.val_last, partitionPaddedRow_eq_zero μ (partitionLength_le_degree μ), zero_add]

theorem shifted_le {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) (i : Fin (n+1)) :
    shifted μ k i ≤ k * n := by
  have h := Nat.le_mul_of_pos_left (n - i.val) hk
  have he : k * (n - i.val) + k * i.val = k * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  unfold shifted
  have := paddedRow_bound μ i
  omega

theorem ordered_last {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    ordered μ k (Fin.last n) = k * n := by
  apply Nat.le_antisymm (shifted_le μ hk _)
  let e := Tuple.sort (shifted μ k)
  have h := ordered_monotone μ k (Fin.le_last (e.symm (Fin.last n)))
  change shifted μ k (e (e.symm (Fin.last n))) ≤ _ at h
  rwa [e.apply_symm_apply, shifted_last] at h

/-- Consecutive original values increase by at most k. -/
theorem shifted_gap {n : ℕ} (μ : Nat.Partition n) (k : ℕ) (i : Fin n) :
    shifted μ k i.succ ≤ shifted μ k i.castSucc + k := by
  simp only [shifted, Fin.val_succ, Fin.val_castSucc, Nat.mul_succ]
  have := partitionPaddedRow_antitone μ (show i.val ≤ i.val + 1 by omega)
  omega

/-- Sorting preserves the upper bound on upward jumps because the final
entry of the unsorted tuple is a maximum. -/
theorem ordered_gap {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) (i : Fin n) :
    ordered μ k i.succ ≤ ordered μ k i.castSucc + k := by
  let y := shifted μ k
  let z := ordered μ k
  let e := Tuple.sort y
  let S : Finset (Fin (n+1)) := univ.filter fun j => y j ≤ z i.castSucc
  have hS : S.Nonempty := ⟨e i.castSucc, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  have hsmall : y (S.max' hS) ≤ z i.castSucc := (mem_filter.mp (S.max'_mem hS)).2
  by_cases h : z i.succ ≤ z i.castSucc
  · exact h.trans (Nat.le_add_right _ _)
  have hlast : z i.succ ≤ y (Fin.last n) := by
    change shifted μ k _ ≤ shifted μ k _
    rw [shifted_last]
    exact shifted_le μ hk _
  have hne : S.max' hS ≠ Fin.last n := by
    intro he
    rw [he] at hsmall
    exact h (hlast.trans hsmall)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, S.max' hS = j.castSucc := by
    have hl : (S.max' hS).val < n := lt_of_le_of_ne (Fin.le_last _) (fun he => hne (Fin.ext he))
    exact ⟨⟨_, hl⟩, rfl⟩
  rw [hj] at hsmall
  have hbig : z i.castSucc < y j.succ := by
    by_contra! he
    have hm := S.le_max' j.succ (mem_filter.mpr ⟨mem_univ _, he⟩)
    rw [hj] at hm
    exact (Nat.not_succ_le_self j.val) hm
  have hs : z (e.symm j.succ) = y j.succ := by
    change y (e (e.symm _)) = _
    rw [e.apply_symm_apply]
  have hidx : i.succ ≤ e.symm j.succ := by
    by_contra! hlt
    have hle : e.symm j.succ ≤ i.castSucc := Nat.le_of_lt_succ hlt
    have hz : z (e.symm j.succ) ≤ z i.castSucc := ordered_monotone μ k hle
    rw [hs] at hz
    exact hbig.not_ge hz
  have hz : z i.succ ≤ z (e.symm j.succ) := ordered_monotone μ k hidx
  rw [hs] at hz
  exact hz.trans ((shifted_gap μ k j).trans (Nat.add_le_add_right hsmall k))

/-- Unshifted sorted rows. The natural subtraction is exact for k positive. -/
noncomputable def sortedRow {n : ℕ} (μ : Nat.Partition n) (k : ℕ) (i : Fin (n+1)) : ℕ :=
  ordered μ k i - k * i.val

theorem sortedRow_antitone {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    Antitone (sortedRow μ k) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  have h := ordered_gap μ hk i
  simp only [sortedRow, Fin.val_succ, Fin.val_castSucc, Nat.mul_succ]
  omega

theorem ordered_lower {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) (i : Fin (n+1)) :
    k * i.val ≤ ordered μ k i := by
  have h : Antitone (fun j : Fin (n+1) => (ordered μ k j : ℤ) - ↑(k * j.val)) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro j
    have := ordered_gap μ hk j
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.mul_succ]
    omega
  have hl := h (Fin.le_last i)
  simp only [Fin.val_last, ordered_last μ hk, sub_self] at hl
  omega

theorem sortedRow_shift {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) (i : Fin (n+1)) :
    sortedRow μ k i + k * i.val = ordered μ k i :=
  Nat.sub_add_cancel (ordered_lower μ hk i)

theorem sortedRow_last {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    sortedRow μ k (Fin.last n) = 0 := by
  rw [sortedRow, ordered_last μ hk, Fin.val_last, Nat.sub_self]

theorem sortedRow_gap {n : ℕ} (μ : Nat.Partition n) (k : ℕ) (i : Fin n) :
    sortedRow μ k i.castSucc ≤ sortedRow μ k i.succ + k := by
  have h := ordered_monotone μ k (show i.castSucc ≤ i.succ from Nat.le_succ _)
  simp only [sortedRow, Fin.val_succ, Fin.val_castSucc, Nat.mul_succ]
  omega

theorem sortedRow_sum {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    ∑ i, sortedRow μ k i = n := by
  have h : ∑ i : Fin (n+1), partitionPaddedRow μ i = n := by
    rw [Fin.sum_univ_eq_sum_range]
    exact partitionRowPrefix_stable μ ((partitionLength_le_degree μ).trans (Nat.le_succ _))
  have hs : (∑ i : Fin (n+1), (sortedRow μ k i + k * i.val)) =
      ∑ i : Fin (n+1), (partitionPaddedRow μ i + k * i.val) := by
    simp only [sortedRow_shift μ hk]
    exact Equiv.sum_comp (Tuple.sort (shifted μ k)) (shifted μ k)
  rw [sum_add_distrib, sum_add_distrib, h] at hs
  exact Nat.add_right_cancel hs

/-- Diagram with the n+1 sorted and unshifted rows. Trailing zeros are harmless. -/
noncomputable def sortedDiagram {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn (sortedRow μ k)) (sortedRow_antitone μ hk).sortedGE_ofFn

theorem sortedDiagram_row {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k)
    (i : Fin (n+1)) : (sortedDiagram μ hk).rowLen i = sortedRow μ k i := by
  have h : i.val < (List.ofFn (sortedRow μ k)).length := by
    rw [List.length_ofFn]
    exact i.isLt
  unfold sortedDiagram
  rw [YoungDiagram.rowLen_ofRowLens (w := List.ofFn (sortedRow μ k))
    (hw := (sortedRow_antitone μ hk).sortedGE_ofFn) ⟨i.val, h⟩]
  change (List.ofFn (sortedRow μ k))[i.val]'h = _
  rw [List.getElem_ofFn]

theorem sortedDiagram_card {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    (sortedDiagram μ hk).card = n := by
  let D := sortedDiagram μ hk
  have hc : D.cells.filter (fun c => c.1 < n+1) = D.cells := by
    apply filter_true_of_mem
    intro c h
    have h' : c ∈ sortedDiagram μ hk := h
    obtain ⟨hi, _⟩ := YoungDiagram.mem_ofRowLens.mp h'
    simpa using hi
  have hf := diagramRowPrefix_card D (n+1)
  rw [hc, ← Fin.sum_univ_eq_sum_range] at hf
  refine hf.trans ?_
  simp only [D, sortedDiagram_row, sortedRow_sum μ hk]

/-- The partition σ(μ,k) of Lemma 5.2. -/
noncomputable def sigma {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) : Nat.Partition n :=
  (sortedDiagram μ hk).toPartition (sortedDiagram_card μ hk)

theorem sigma_row {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) (i : Fin (n+1)) :
    partitionPaddedRow (sigma μ hk) i = sortedRow μ k i := by
  rw [partitionPaddedRow, sigma, YoungDiagram.ofPartition_toPartition, sortedDiagram_row]

theorem sigma_shifted {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    shifted (sigma μ hk) k = ordered μ k := by
  funext i
  rw [shifted, sigma_row, sortedRow_shift μ hk]

/-- Includes the comparison with every zero row below the diagram. -/
theorem sigma_gap {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) (i : ℕ) :
    partitionPaddedRow (sigma μ hk) i ≤ partitionPaddedRow (sigma μ hk) (i+1) + k := by
  by_cases hi : i < n
  · let j : Fin n := ⟨i, hi⟩
    change partitionPaddedRow (sigma μ hk) j.castSucc ≤ partitionPaddedRow (sigma μ hk) j.succ + k
    rw [sigma_row, sigma_row]
    exact sortedRow_gap μ k j
  · rw [partitionPaddedRow_eq_zero _ ((partitionLength_le_degree _).trans (by omega))]
    exact Nat.zero_le _

/-- Sorting fixes a partition with all consecutive differences bounded by k. -/
theorem sigma_fixed {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k)
    (hgap : ∀ i : ℕ, partitionPaddedRow μ i ≤ partitionPaddedRow μ (i+1) + k) :
    sigma μ hk = μ := by
  have h : Monotone (shifted μ k) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    simp only [shifted, Fin.val_castSucc, Fin.val_succ, Nat.mul_succ]
    have := hgap i.val
    omega
  apply partitionPaddedRow_injective _ _ (N := n+1)
    ((partitionLength_le_degree _).trans (Nat.le_succ _))
    ((partitionLength_le_degree _).trans (Nat.le_succ _))
  intro i
  have hp := congrFun (sigma_shifted μ hk) i
  rw [ordered, Tuple.sort_eq_refl_iff_monotone.mpr h, Function.comp_apply,
    Equiv.refl_apply, shifted, shifted] at hp
  exact Nat.add_right_cancel hp

/-- Telescoping the bound on the difference of adjacent rows. -/
theorem row_difference_bound (D : YoungDiagram) {k : ℕ}
    (h : ∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) (i d : ℕ) :
    D.rowLen i ≤ D.rowLen (i+d) + k*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := h (i+d)
    rw [← Nat.add_assoc, Nat.mul_succ]
    omega

/-- From row gaps to cell bounds in Lemma 5.3. The first row below a column has length at most the
column index. Thus the arm, excluding the cell, is strictly shorter
than k times the inclusive leg length. -/
theorem arm_lt_mul_leg (D : YoungDiagram) {k : ℕ}
    (h : ∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) (u : ℕ × ℕ) (hu : u ∈ D) :
    D.rowLen u.1 - u.2 - 1 < k * (D.colLen u.2 - u.1) := by
  have hc : u.1 < D.colLen u.2 := YoungDiagram.mem_iff_lt_colLen.mp hu
  have hr : u.2 < D.rowLen u.1 := YoungDiagram.mem_iff_lt_rowLen.mp hu
  have hl : D.rowLen (D.colLen u.2) ≤ u.2 := by
    by_contra! he
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr he))
  have hd := row_difference_bound D h u.1 (D.colLen u.2 - u.1)
  rw [Nat.add_sub_of_le hc.le] at hd
  omega

/-- Every cell of the sorted partition contributes a positive q-integer
when it is outside the step set. -/
theorem sigma_arm_lt {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) (u : ℕ × ℕ)
    (hu : u ∈ YoungDiagram.ofPartition (sigma μ hk)) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    D.rowLen u.1 - u.2 - 1 < k * (D.colLen u.2 - u.1) :=
  arm_lt_mul_leg _ (sigma_gap μ hk) u hu

/-- Clearing the geometric denominator gives precisely the shifted row
exponents in the second sum. No cancellation assumptions are needed here. -/
theorem diagram_specialization_rows {R : Type*} [CommRing R] (q : R) (k : ℕ)
    {n : ℕ} (μ : Nat.Partition n) :
    (1 - q) * diagramWeightSum R q (q ^ k) (YoungDiagram.ofPartition μ) =
      (∑ i : Fin (n+1), q ^ (k * i.val)) - ∑ i : Fin (n+1), q ^ shifted μ k i := by
  rw [diagramWeightSum_rows R q (q ^ k) _ (n+1)
    ((partitionLength_le_degree μ).trans (Nat.le_succ _)), ← Fin.sum_univ_eq_sum_range,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← mul_assoc, mul_neg_geom_sum, ← pow_mul, sub_mul, one_mul, shifted, pow_add]
  rfl

/-- Permutation argument in Lemma 5.1. The specialized diagram weight sum
agrees whenever the two tuples differ by a permutation. -/
theorem shifted_diagram_eq {R : Type*} [CommRing R] [IsDomain R] (q : R)
    {n k : ℕ} (μ ν : Nat.Partition n) (e : Equiv.Perm (Fin (n+1)))
    (he : shifted ν k = shifted μ k ∘ e) :
    diagramWeightSum R q (q ^ k) (YoungDiagram.ofPartition μ) =
    diagramWeightSum R q (q ^ k) (YoungDiagram.ofPartition ν) := by
  by_cases h : q = 1
  · subst q
    simp only [one_pow, diagramWeightSum, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hμ : (YoungDiagram.ofPartition μ).cells.card = n := YoungDiagram.card_ofPartition μ
    have hν : (YoungDiagram.ofPartition ν).cells.card = n := YoungDiagram.card_ofPartition ν
    rw [hμ, hν]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
  rw [diagram_specialization_rows, diagram_specialization_rows, he]
  exact congrArg (_ - ·) (Equiv.sum_comp e (fun i => q ^ shifted μ k i)).symm

/-- All specialized Adams transforms of the diagram alphabet are unchanged
by sorting. In particular take q to be the polynomial variable. -/
theorem sigma_diagram_power {R : Type*} [CommRing R] [IsDomain R] (q : R) (j : ℕ)
    {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    diagramWeightSum R (q ^ j) ((q ^ k) ^ j) (YoungDiagram.ofPartition μ) =
    diagramWeightSum R (q ^ j) ((q ^ k) ^ j) (YoungDiagram.ofPartition (sigma μ hk)) := by
  rw [← pow_mul, Nat.mul_comm k j, pow_mul]
  exact shifted_diagram_eq _ μ _ (Tuple.sort (shifted μ k)) (sigma_shifted μ hk)

/-- The complete combinatorial output of sorting, before applying any
Macdonald specialization. The last coordinate is retained explicitly. -/
theorem sigma_spec {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    shifted (sigma μ hk) k = shifted μ k ∘ Tuple.sort (shifted μ k) ∧
    partitionPaddedRow (sigma μ hk) n = 0 ∧
    (∀ i : ℕ, partitionPaddedRow (sigma μ hk) i ≤ partitionPaddedRow (sigma μ hk) (i+1) + k) ∧
    (∀ i : ℕ, partitionPaddedRow (sigma μ hk) (i+1) ≤ partitionPaddedRow (sigma μ hk) i) :=
  ⟨sigma_shifted μ hk, partitionPaddedRow_eq_zero _ (partitionLength_le_degree _),
    sigma_gap μ hk, fun i => partitionPaddedRow_antitone _ (Nat.le_succ i)⟩

end LeanSF.HKOYEPositivity
