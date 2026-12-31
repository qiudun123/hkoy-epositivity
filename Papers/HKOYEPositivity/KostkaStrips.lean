module

public import Papers.HKOYEPositivity.KostkaBranching
public import SymmetricFunctions.Core.MacdonaldEvaluation

/-! # Horizontal strips with prescribed prefix losses -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Kostka

open CoefficientField QtKostka
open scoped Classical

variable {n N m k : ℕ} {μ : Nat.Partition n} {ν : Nat.Partition N}

/-- Cumulative losses of boxes when removing a horizontal strip. -/
def Losses (μ : Nat.Partition n) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ ∀ i, f i ≤ f (i+1) ∧
    f (i+1) + partitionPaddedRow μ (i+1) ≤ f i + partitionPaddedRow μ i

/-- Valid cumulative losses give a horizontal strip, with all partial sums
specified, even beyond the last positive row. -/
theorem Losses.strip {f : ℕ → ℕ} (h : Losses μ f)
    (hl : partitionLength μ ≤ k) (hm : m + f k = n) :
    ∃ τ : Nat.Partition m, HorizontalStrip τ μ ∧
      ∀ i, partitionRowPrefix τ i + f i = partitionRowPrefix μ i := by
  let x (i : ℕ) := partitionPaddedRow μ i + f i - f (i+1)
  have hx (i : ℕ) : x i ≤ partitionPaddedRow μ i ∧ partitionPaddedRow μ (i+1) ≤ x i ∧
      x i + f (i+1) = partitionPaddedRow μ i + f i := by
    obtain ⟨ha, hb⟩ := h.2 i
    dsimp [x]
    omega
  have ha : Antitone x := antitone_nat_of_succ_le fun i =>
    (hx (i+1)).1.trans (hx i).2.1
  have hs (i : ℕ) : (∑ j ∈ Finset.range i, x j) + f i = partitionRowPrefix μ i := by
    induction i with
    | zero => simp [h.1]
    | succ i ih =>
      rw [Finset.sum_range_succ, partitionRowPrefix_succ]
      have hb := (hx i).2.2
      omega
  have hw := hs k
  rw [partitionRowPrefix_stable μ hl] at hw
  have hz (i : ℕ) (hi : k ≤ i) : x i = 0 := by
    have hh := (hx i).1
    rw [partitionPaddedRow_eq_zero μ (by omega)] at hh
    exact Nat.eq_zero_of_le_zero hh
  obtain ⟨τ, ht⟩ := exists_partitionPaddedRows x ha (Nat.add_right_cancel (hw.trans hm.symm)) hz
  refine ⟨τ, fun i => ?_, fun i => ?_⟩
  · rw [ht]
    exact ⟨(hx i).1, (hx i).2.1⟩
  · rw [partitionRowPrefix, ht]
    exact hs i

/-- Remove a strip of size a, starting at the bottom of μ. -/
def greedy (μ : Nat.Partition n) (a i : ℕ) : ℕ :=
  a - partitionPaddedRow μ i

/-- The last letter fits in the first row. -/
theorem Covers.head (h : Covers μ ν (k+1)) : partitionPaddedRow ν k ≤ partitionPaddedRow μ 0 := by
  have hh := h 1 (by omega)
  simp only [partitionRowPrefix_succ, partitionRowPrefix_zero, zero_add] at hh
  exact (partitionPaddedRow_antitone ν (Nat.zero_le k)).trans hh

/-- The bottom-first rule respects the two interlacing inequalities. -/
theorem Covers.losses (h : Covers μ ν (k+1)) : Losses μ (greedy μ (partitionPaddedRow ν k)) := by
  refine ⟨Nat.sub_eq_zero_of_le h.head, fun i => ?_⟩
  have hh := partitionPaddedRow_antitone μ (Nat.le_succ i)
  exact ⟨Nat.sub_le_sub_left hh _, by
    dsimp [greedy]
    rw [Nat.sub_add_eq_max, Nat.sub_add_eq_max]
    exact max_le_max_left _ hh⟩

/-- Existence of the inner shape for bottom-first removal. -/
theorem Covers.strip (h : Covers μ ν (k+1)) (hn : partitionRowPrefix ν (k+1) = n) :
    ∃ τ : Nat.Partition (partitionRowPrefix ν k), HorizontalStrip τ μ ∧
      ∀ i, partitionRowPrefix τ i + greedy μ (partitionPaddedRow ν k) i =
        partitionRowPrefix μ i := by
  have hl := h.length hn
  apply h.losses.strip (k := k+1) hl
  rw [greedy, partitionPaddedRow_eq_zero μ hl, Nat.sub_zero, ← partitionRowPrefix_succ, hn]

/-- Greedy removal preserves the weak prefix inequalities. -/
theorem Covers.greedy (h : Covers μ ν (k+1)) {τ : Nat.Partition m}
    (he : ∀ i, partitionRowPrefix τ i + greedy μ (partitionPaddedRow ν k) i =
      partitionRowPrefix μ i) : Covers τ ν k := by
  intro i hi
  have ha := h i (by omega)
  have hb := h (i+1) (by omega)
  rw [partitionRowPrefix_succ, partitionRowPrefix_succ] at hb
  have hc := partitionPaddedRow_antitone ν hi
  have hd := he i
  dsimp [Kostka.greedy] at hd
  omega

/-- Greedy removal preserves strict inequalities at interior prefixes. -/
theorem Strict.greedy (h : Strict μ ν (k+1)) {τ : Nat.Partition m}
    (he : ∀ i, partitionRowPrefix τ i + greedy μ (partitionPaddedRow ν k) i =
      partitionRowPrefix μ i) : Strict τ ν k := by
  intro i hi hik
  have ha := h i hi (by omega)
  have hb := h (i+1) (by omega) (by omega)
  rw [partitionRowPrefix_succ, partitionRowPrefix_succ] at hb
  have hc := partitionPaddedRow_antitone ν hik.le
  have hd := he i
  dsimp [Kostka.greedy] at hd
  omega

end LeanSF.HKOYEPositivity.Kostka
