module

public import SymmetricFunctions.MacdonaldCorners

/-! # Rotated rectangle complements of partitions -/

@[expose] public section

namespace LeanSF

open CoefficientField

variable {n m N w : ℕ} {μ : Nat.Partition n} {ν : Nat.Partition m}

/-- Two partitions fill a rectangle when the second is rotated by 180 degrees. -/
def RectangleComplement (N w : ℕ) (μ : Nat.Partition n) (ν : Nat.Partition m) : Prop :=
  partitionLength μ ≤ N ∧ partitionLength ν ≤ N ∧
    ∀ i : Fin N, partitionPaddedRow μ i + partitionPaddedRow ν i.rev = w

/-- Reflection is an involution. -/
theorem RectangleComplement.symm (h : RectangleComplement N w μ ν) :
    RectangleComplement N w ν μ := by
  refine ⟨h.2.1,h.1,fun i => ?_⟩
  rw [add_comm]
  simpa only [Fin.rev_rev] using h.2.2 i.rev

/-- Every padded row lies in the rectangle. -/
theorem RectangleComplement.width (h : RectangleComplement N w μ ν) (i : ℕ) :
    partitionPaddedRow μ i ≤ w := by
  by_cases hi : i < N
  · exact (Nat.le_add_right _ _).trans_eq (h.2.2 ⟨i,hi⟩)
  rw [partitionPaddedRow_eq_zero μ (by have := h.1; omega)]
  exact Nat.zero_le _

/-- Reversing a padded finite row sum does not change it. -/
theorem sum_rev_padded_row (N : ℕ) (μ : Nat.Partition n) :
    ∑ i : Fin N, partitionPaddedRow μ i.rev = ∑ i : Fin N, partitionPaddedRow μ i :=
  Equiv.sum_comp (Fin.revPerm (n := N)) (fun i => partitionPaddedRow μ i)

/-- The area of a rectangle is the sum of the two sizes. -/
theorem RectangleComplement.area (h : RectangleComplement N w μ ν) : n + m = N*w := by
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h.2.2 i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    sum_rev_padded_row N ν,
    Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range,
    ← partitionRowPrefix, ← partitionRowPrefix, partitionRowPrefix_stable μ h.1,
    partitionRowPrefix_stable ν h.2.1] at hh
  exact hh

/-- The complement has a unique label in a fixed degree. -/
theorem RectangleComplement.unique {tau : Nat.Partition m} (h : RectangleComplement N w μ ν)
    (h' : RectangleComplement N w μ tau) : ν = tau := by
  apply partitionPaddedRow_injective ν tau h.2.1 h'.2.1
  intro i
  exact Nat.add_right_cancel ((h.symm.2.2 i).trans (h'.symm.2.2 i).symm)

/-- Existence of the complement with the specified remaining area. -/
theorem exists_rectangleComplement (μ : Nat.Partition n)
    (hl : partitionLength μ ≤ N) (hw : partitionPaddedRow μ 0 ≤ w) (ha : n+m=N*w) :
    ∃ ν : Nat.Partition m, RectangleComplement N w μ ν := by
  let x (i : ℕ) := if i < N then w - partitionPaddedRow μ (N-(i+1)) else 0
  have hx : Antitone x := by
    intro i j hij
    dsimp [x]
    split_ifs
    · exact Nat.sub_le_sub_left (partitionPaddedRow_antitone μ (by omega)) _
    all_goals omega
  have he (i : Fin N) : partitionPaddedRow μ i.rev + x i.val = w := by
    dsimp [x]
    rw [ite_eq_left i.isLt]
    apply Nat.add_sub_of_le
    exact (partitionPaddedRow_antitone μ (Nat.zero_le _)).trans hw
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, sum_rev_padded_row N μ,
    Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, ← partitionRowPrefix,
    partitionRowPrefix_stable μ hl] at hs
  have hz (i : ℕ) (hi : N ≤ i) : x i = 0 := ite_eq_right (by omega)
  obtain ⟨ν,hν⟩ := exists_partitionPaddedRows x hx (Nat.add_left_cancel (hs.trans ha.symm)) hz
  refine ⟨ν,hl,?_,?_⟩
  · by_contra! hh
    have ht : 0 < partitionPaddedRow ν N := partitionRow_pos ν ⟨N,hh⟩
    rw [hν, hz N le_rfl] at ht
    omega
  · intro i
    rw [hν]
    simpa only [Fin.rev_rev] using he i.rev

/-- Prefixes of one part are complementary to suffixes of the other. -/
theorem RectangleComplement.weight (h : RectangleComplement N w μ ν) (k : ℕ) (hk : k ≤ N) :
    partitionRowPrefix ν k + n = k*w + partitionRowPrefix μ (N-k) := by
  have he (i : Fin k) : partitionPaddedRow ν i.rev + partitionPaddedRow μ (N-k+i) = w := by
    let j : Fin N := Fin.castLE hk i.rev
    have hh := h.symm.2.2 j
    have hv : j.rev.val = N-k+i := by simp only [j, Fin.val_castLE, Fin.rev]; omega
    rw [hv] at hh
    exact hh
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, sum_rev_padded_row k ν, Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun i => partitionPaddedRow μ (N-k+i)) k,
    ← partitionRowPrefix] at hs
  have hu := partitionRowPrefix_stable μ (k := N-k+k) (by rw [Nat.sub_add_cancel hk]; exact h.1)
  rw [partitionRowPrefix, Finset.sum_range_add, ← partitionRowPrefix] at hu
  omega

/-- Transposition commutes with taking a rotated rectangle complement. -/
theorem RectangleComplement.conjugate (h : RectangleComplement N w μ ν) :
    RectangleComplement w N μ.conjugate ν.conjugate := by
  refine ⟨by rw [partitionLength_conjugate]; exact h.width 0,
    by rw [partitionLength_conjugate]; exact h.symm.width 0, ?_⟩
  intro j
  rw [partitionPaddedRow_conjugate, partitionPaddedRow_conjugate]
  have hu : (YoungDiagram.ofPartition μ).colLen j ≤ N :=
    ((YoungDiagram.ofPartition μ).colLen_anti _ _ (Nat.zero_le _)).trans h.1
  have hv : (YoungDiagram.ofPartition ν).colLen j.rev ≤ N :=
    ((YoungDiagram.ofPartition ν).colLen_anti _ _ (Nat.zero_le _)).trans h.2.1
  have hf (i : Fin N) : i.val < (YoungDiagram.ofPartition μ).colLen j ↔
      (YoungDiagram.ofPartition ν).colLen j.rev ≤ i.rev.val := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    change j.val < partitionPaddedRow μ i ↔ ¬ j.rev.val < partitionPaddedRow ν i.rev
    have hh := h.2.2 i
    simp only [Fin.rev, Fin.val_mk] at *
    omega
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · have hh := hf ⟨_,show (YoungDiagram.ofPartition μ).colLen j < N from by omega⟩
    simp only [Fin.rev, Fin.val_mk] at hh hl hv
    omega
  · let a := (YoungDiagram.ofPartition μ).colLen j
    have hh := hf ⟨a-1,by dsimp [a]; omega⟩
    simp only [Fin.rev, Fin.val_mk, a] at hh hl hv
    omega

end LeanSF
