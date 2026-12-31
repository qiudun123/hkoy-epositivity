module

public import Papers.HKOYEPositivity.KostkaCorner
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Block reductions by simultaneous complements -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Certificate

variable {n m p r w : ℕ}

variable {μ ν : Nat.Partition n} {x y : Nat.Partition m}

/-- The full ordinary product of unused hooks extends a certified expansion. -/
theorem BlockCase.complement (h : RectangleComplement r w μ x)
    (h' : RectangleComplement r w ν y)
    (hsub : ∀ i : Fin r, partitionPaddedRow x i ≤ partitionPaddedRow μ i)
    (hxy : BlockCase x y) : BlockCase μ ν := by
  let d (i : Fin r) := partitionPaddedRow μ i - partitionPaddedRow x i
  let f (i : Fin r) (j : ℕ) := 1-q^(partitionPaddedRow x i+j)*t^(r-i.val-1+1)
  have hi (i : Fin r) : BlockValue (d i) (∏ j ∈ Finset.range (d i), f i j) := by
    simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] using
      BlockValue.prod (Finset.range (d i)) (f i) (fun _ => 1)
        (fun j _ => BlockValue.simple _ _ (Nat.succ_pos _))
  have hb := BlockValue.mul hxy (BlockValue.prod Finset.univ
    (fun i => ∏ j ∈ Finset.range (d i), f i j) d (fun i _ => hi i))
  have hd : m + (∑ i, d i) = n := HookRatio.nested_degree h hsub
  rw [hd] at hb
  change BlockValue n (hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν))
  rw [macdonaldJ_complement_schur h h' hsub]
  exact hb

/-- Every pair of distinct rows fits into the total size. -/
theorem Kostka.two_rows_le (x : Nat.Partition m) (h : partitionLength x ≤ r) (i j : Fin r)
    (hne : i ≠ j) : partitionPaddedRow x i + partitionPaddedRow x j ≤ m := by
  have hh : ∑ k : Fin r, partitionPaddedRow x k = m := by
    rw [Fin.sum_univ_eq_sum_range]; exact partitionRowPrefix_stable x h
  have he := Finset.sum_le_sum_of_subset (f := fun k : Fin r => partitionPaddedRow x k)
    (Finset.subset_univ ({i,j} : Finset (Fin r)))
  rw [Finset.sum_pair hne, hh] at he
  exact he

/-- A partition with total size equal to the rectangle width fits in the
complement of its own rotation, except possibly in height one. -/
theorem Kostka.nested (h : RectangleComplement r m μ x) (hr : 1 < r) :
    ∀ i : Fin r, partitionPaddedRow x i ≤ partitionPaddedRow μ i := by
  intro i
  have hh := h.2.2 i
  by_cases hi : i ≠ i.rev
  · have hs := two_rows_le x h.2.1 i i.rev hi
    omega
  · have hi' : i = i.rev := not_not.mp hi
    let j : Fin r := ⟨0,by omega⟩
    have hne : i ≠ j := by
      intro he
      have h0 := congrArg Fin.val hi'
      simp only [he, j, Fin.rev, Fin.val_mk] at h0
      omega
    have hs := two_rows_le x h.2.1 i j hne
    have hj := partitionPaddedRow_antitone x (show j.val ≤ i.val from Nat.zero_le _)
    rw [← hi'] at hh
    omega

/-- Cell containment is preserved by transposition. -/
theorem Kostka.nested_conjugate (h : RectangleComplement r m μ x) (hr : 1 < r) :
    ∀ j : Fin m, partitionPaddedRow x.conjugate j ≤ partitionPaddedRow μ.conjugate j := by
  intro j
  rw [partitionPaddedRow_conjugate, partitionPaddedRow_conjugate]
  by_contra! hh
  let i := (YoungDiagram.ofPartition μ).colLen j
  have hx : (i,j.val) ∈ YoungDiagram.ofPartition x :=
    YoungDiagram.mem_iff_lt_colLen.mpr hh
  have hi : i < r := lt_of_lt_of_le
    (YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.ofPartition x).up_left_mem le_rfl
      (Nat.zero_le _) hx)) h.2.1
  have hx' : j.val < partitionPaddedRow x i := YoungDiagram.mem_iff_lt_rowLen.mp hx
  have hm : (i,j.val) ∈ YoungDiagram.ofPartition μ :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (hx'.trans_le (nested h hr ⟨i,hi⟩))
  exact (lt_irrefl i) (YoungDiagram.mem_iff_lt_colLen.mp hm)

end LeanSF.HKOYEPositivity
