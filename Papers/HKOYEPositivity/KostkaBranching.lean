module

public import Papers.HKOYEPositivity.SchurKostka

/-! # Counting tableaux for an initial segment of the content -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Kostka

open CoefficientField QtKostka
open scoped Classical

variable {n N m k : ℕ} {μ : Nat.Partition n} {ν : Nat.Partition N}

/-- Number of tableaux when the content is the first k rows of ν. -/
noncomputable def count (μ : Nat.Partition n) (ν : Nat.Partition N) (k : ℕ) : ℕ :=
  kostkaCount μ (fun i : Fin k => partitionPaddedRow ν i)

/-- Prefix dominance through the indicated cut, for labels of possibly
different total degrees. -/
def Covers (μ : Nat.Partition n) (ν : Nat.Partition N) (k : ℕ) : Prop :=
  ∀ i, i ≤ k → partitionRowPrefix ν i ≤ partitionRowPrefix μ i

/-- Strict inequalities on all interior prefixes. -/
def Strict (μ : Nat.Partition n) (ν : Nat.Partition N) (k : ℕ) : Prop :=
  ∀ i, 0 < i → i < k → partitionRowPrefix ν i < partitionRowPrefix μ i

/-- The full content recovers the usual Kostka number. -/
theorem count_full (μ ν : Nat.Partition n) :
    count μ ν (partitionLength ν) = kostkaNumber μ ν := rfl

/-- Branching at the last letter with the degree of the inner shape
determined by the shorter prefix of the content. -/
theorem count_branch (hn : partitionRowPrefix ν (k+1) = n) (μ : Nat.Partition n) :
    count μ ν (k+1) = ∑ τ : Nat.Partition (partitionRowPrefix ν k),
      if HorizontalStrip τ μ then count τ ν k else 0 := by
  have hc : IsWeakComposition n (fun i : Fin (k+1) => partitionPaddedRow ν i) := by
    rw [IsWeakComposition, Fin.sum_univ_eq_sum_range]
    exact hn
  exact kostkaCount_branch μ hc ((partitionRowPrefix_succ ν k).symm.trans hn)

/-- The empty alphabet contributes exactly one tableau. -/
theorem count_zero (hn : partitionRowPrefix ν 0 = n) (μ : Nat.Partition n) :
    count μ ν 0 = 1 := by
  rw [partitionRowPrefix_zero] at hn
  subst n
  exact kostkaCount_empty μ (by simp [IsWeakComposition])

/-- A dominating shape has no rows beyond the last retained letter. -/
theorem Covers.length (h : Covers μ ν k) (hn : partitionRowPrefix ν k = n) :
    partitionLength μ ≤ k := by
  by_contra! hk
  have hs := h k le_rfl
  rw [hn] at hs
  exact (partitionRowPrefix_lt_degree μ k hk).not_ge hs

/-- Nonzero tableaux enforce all prefix inequalities. -/
theorem covers_of_count_pos (hn : partitionRowPrefix ν k = n) (hc : 0 < count μ ν k) :
    Covers μ ν k := by
  induction k generalizing n with
  | zero => intro i hi; simp [Nat.eq_zero_of_le_zero hi]
  | succ k ih =>
    rw [count_branch hn] at hc
    obtain ⟨τ, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc.ne'
    split_ifs at ht with hs
    · have hh := ih rfl (Nat.pos_of_ne_zero ht)
      intro i hi
      rcases eq_or_lt_of_le hi with rfl|hi
      · have hl := hh.length rfl
        have hlen : partitionLength μ ≤ k+1 := by
          by_contra! h
          have he : 0 < partitionPaddedRow μ (k+1) := partitionRow_pos μ ⟨_,h⟩
          have he' := (hs k).2
          rw [partitionPaddedRow_eq_zero τ hl] at he'
          omega
        rw [hn, partitionRowPrefix_stable μ hlen]
      · exact (hh i (by omega)).trans (Finset.sum_le_sum fun j _ => (hs j).1)
    · exact False.elim (ht rfl)

/-- Dominance is necessary for nonzero ordinary Kostka numbers. -/
theorem dominance (μ ν : Nat.Partition n) (hc : 0 < kostkaNumber μ ν) :
    partitionDominanceLE ν μ := by
  rw [← count_full] at hc
  have hh := covers_of_count_pos (partitionRowPrefix_at_length ν) hc
  intro i
  by_cases hi : i ≤ partitionLength ν
  · exact hh i hi
  · have hl := hh.length (partitionRowPrefix_at_length ν)
    rw [partitionRowPrefix_stable μ (by omega)]
    exact partitionRowPrefix_le_degree ν i

end LeanSF.HKOYEPositivity.Kostka
