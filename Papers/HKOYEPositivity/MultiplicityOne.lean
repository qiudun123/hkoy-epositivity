module

public import Papers.HKOYEPositivity.ComplementBlocks
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Supplementary proofs for both multiplicity-one families in the earlier draft -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Certificate

variable {n m p r w : ℕ}

/-- A constant-width shape has the obvious rectangular area. -/
theorem Kostka.Rectangle.area (μ : Nat.Partition n) (h : Rectangle μ) :
    n = partitionLength μ * partitionPaddedRow μ 0 := by
  have hh := partitionRowPrefix_at_length μ
  rw [partitionRowPrefix, Finset.sum_congr (s₂ := Finset.range (partitionLength μ)) rfl
    (fun i hi => h i (Finset.mem_range.mp hi)), Finset.sum_const, Finset.card_range,
    smul_eq_mul] at hh
  exact hh.symm

/-- The complement of an h-row rectangle in h+1 rows is the single row. -/
theorem Kostka.Rectangle.row (μ : Nat.Partition n) (h : Rectangle μ) :
    RectangleComplement (partitionLength μ + 1) (partitionPaddedRow μ 0) μ
      (Nat.Partition.indiscrete (partitionPaddedRow μ 0)) := by
  have he := h.area μ
  obtain ⟨x,hx⟩ := exists_rectangleComplement μ (Nat.le_succ _) le_rfl
    (show n + partitionPaddedRow μ 0 = (partitionLength μ + 1) * partitionPaddedRow μ 0 from
      by rw [Nat.succ_mul]; exact congrArg (· + _) he)
  have hl : partitionLength x ≤ 1 := by
    by_contra! ht
    let i : Fin (partitionLength μ + 1) := ⟨1,lt_of_lt_of_le ht hx.2.1⟩
    have hi : i.rev.val < partitionLength μ := by
      have hh := hx.2.1
      simp only [i, Fin.rev, Fin.val_mk]
      omega
    have hh := hx.symm.2.2 i
    rw [h _ hi] at hh
    have hp : 0 < partitionPaddedRow x i := partitionRow_pos x ⟨_,ht⟩
    omega
  rwa [← row_of_length_le_one x hl]

/-- The rectangle case reduces to a single row in the first orientation,
and to a single-column Schur coordinate in the second orientation. -/
theorem Kostka.rectangle_cases (μ ν : Nat.Partition n) (h : Rectangle μ)
    (hl : 1 < partitionLength μ) (hs : partitionLength μ + 1 = partitionLength ν)
    (hd : partitionDominanceLE ν μ) : BothCases μ ν := by
  let w := partitionPaddedRow μ 0
  have hw : partitionPaddedRow ν 0 ≤ w := by
    have hh := hd 1
    simpa only [partitionRowPrefix_succ, partitionRowPrefix_zero, zero_add] using hh
  have hμ := h.row μ
  have he : partitionLength ν ≤ partitionLength μ + 1 := hs.ge
  obtain ⟨y,hy⟩ := exists_rectangleComplement ν he hw hμ.area
  exact ⟨BlockCase.complement hμ hy (nested hμ (by omega)) (BlockCase.row y),
    BlockCase.complement hy.conjugate hμ.conjugate (nested_conjugate hy (by omega))
      (BlockCase.column y.conjugate)⟩

/-- The earlier draft's block conjecture holds when the ordinary Kostka number K(μ,ν)
equals one. -/
theorem BlockCase.kostka_one (μ ν : Nat.Partition n) (h : kostkaNumber μ ν = 1) :
    BlockCase μ ν :=
  (Kostka.induction Kostka.rectangle_cases μ ν h).1

/-- The second family uses the reversed pair of conjugate labels. -/
theorem BlockCase.kostka_dual_one (μ ν : Nat.Partition n)
    (h : kostkaNumber ν.conjugate μ.conjugate = 1) : BlockCase μ ν := by
  simpa only [Nat.Partition.conjugate_conjugate] using
    (Kostka.induction Kostka.rectangle_cases ν.conjugate μ.conjugate h).2

/-- Both multiplicity-one hypotheses imply Haglund positivity for every
positive integral power, with no condition on total degree. -/
theorem HaglundCase.kostka_one (μ ν : Nat.Partition n)
    (h : kostkaNumber μ ν = 1 ∨ kostkaNumber ν.conjugate μ.conjugate = 1)
    (k : ℕ) (hk : 1 ≤ k) : HaglundCase μ ν k := by
  rcases h with h|h
  · exact (BlockCase.kostka_one μ ν h).haglund k hk
  · exact (BlockCase.kostka_dual_one μ ν h).haglund k hk

end LeanSF.HKOYEPositivity
