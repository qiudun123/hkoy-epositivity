module

public import Papers.HKOYEPositivity.KostkaStrips

/-! # Positivity and uniqueness in Kostka branching -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Kostka

open CoefficientField QtKostka
open scoped Classical

variable {n N m k : ℕ} {μ : Nat.Partition n} {ν : Nat.Partition N}

/-- A single horizontal strip gives a lower bound on the number of tableaux. -/
theorem count_le_of_strip (hn : partitionRowPrefix ν (k+1) = n)
    {τ : Nat.Partition (partitionRowPrefix ν k)} (hs : HorizontalStrip τ μ) :
    count τ ν k ≤ count μ ν (k+1) := by
  rw [count_branch hn]
  exact le_trans (le_of_eq (ite_eq_left hs).symm)
    (Finset.single_le_sum (f := fun t => if HorizontalStrip t μ then count t ν k else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ))

/-- Prefix dominance is sufficient, by successive greedy strip removal. -/
theorem Covers.pos (h : Covers μ ν k) (hn : partitionRowPrefix ν k = n) :
    0 < count μ ν k := by
  induction k generalizing n with
  | zero => rw [count_zero hn]; exact Nat.one_pos
  | succ k ih =>
    obtain ⟨τ, hs, he⟩ := h.strip hn
    exact lt_of_lt_of_le (ih (h.greedy he) rfl) (count_le_of_strip hn hs)

/-- When the total count is one, each allowed inner shape also has count one. -/
theorem count_eq_one_of_strip (hn : partitionRowPrefix ν (k+1) = n)
    (hc : count μ ν (k+1) = 1) {τ : Nat.Partition (partitionRowPrefix ν k)}
    (hs : HorizontalStrip τ μ) (h : Covers τ ν k) : count τ ν k = 1 :=
  le_antisymm ((count_le_of_strip hn hs).trans_eq hc) (h.pos rfl)

/-- At multiplicity one, two inner shapes satisfying the prefix inequalities
must agree. This implication uses actual tableau counts. -/
theorem strip_unique (hn : partitionRowPrefix ν (k+1) = n) (hc : count μ ν (k+1) = 1)
    {τ σ : Nat.Partition (partitionRowPrefix ν k)}
    (hs : HorizontalStrip τ μ) (h : Covers τ ν k)
    (ht : HorizontalStrip σ μ) (hh : Covers σ ν k) : τ = σ := by
  by_contra hne
  have he := count_eq_one_of_strip hn hc hs h
  rw [count_branch hn, ← Finset.add_sum_erase _ _ (Finset.mem_univ τ),
    ite_eq_left hs, he, Nat.add_eq_left] at hc
  have hm : σ ∈ (Finset.univ.erase τ) := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
  have hl := Finset.single_le_sum (f := fun t => if HorizontalStrip t μ then count t ν k else 0)
    (fun _ _ => Nat.zero_le _) hm
  rw [ite_eq_left ht, hc] at hl
  exact (hh.pos rfl).not_ge hl

/-- Strict dominance at the first prefix leaves space above the bottom
letter. -/
theorem Strict.head (h : Strict μ ν (k+1)) (hk : 0 < k) :
    partitionPaddedRow ν k < partitionPaddedRow μ 0 := by
  have hh := h 1 Nat.one_pos (by omega)
  simp only [partitionRowPrefix_succ, partitionRowPrefix_zero, zero_add] at hh
  exact lt_of_le_of_lt (partitionPaddedRow_antitone ν (Nat.zero_le k)) hh

/-- Two witnesses with different cumulative losses contradict multiplicity one. -/
theorem losses_unique (hn : partitionRowPrefix ν (k+1) = n) (hc : count μ ν (k+1) = 1)
    {f g : ℕ → ℕ} (hf : Losses μ f) (hg : Losses μ g)
    (he : f (k+1) = partitionPaddedRow ν k) (he' : g (k+1) = partitionPaddedRow ν k)
    (hf' : ∀ i, i ≤ k → partitionRowPrefix ν i + f i ≤ partitionRowPrefix μ i)
    (hg' : ∀ i, i ≤ k → partitionRowPrefix ν i + g i ≤ partitionRowPrefix μ i) : f = g := by
  have hl := (covers_of_count_pos hn (by omega : 0 < count μ ν (k+1))).length hn
  have hm := (partitionRowPrefix_succ ν k).symm.trans hn
  obtain ⟨τ, hs, hτ⟩ := hf.strip hl (he.symm ▸ hm : partitionRowPrefix ν k + f (k+1) = n)
  obtain ⟨σ, ht, hσ⟩ := hg.strip hl (he'.symm ▸ hm : partitionRowPrefix ν k + g (k+1) = n)
  have hτ' : Covers τ ν k := by
    intro i hi
    exact Nat.le_of_add_le_add_right ((hf' i hi).trans_eq (hτ i).symm)
  have hσ' : Covers σ ν k := by
    intro i hi
    exact Nat.le_of_add_le_add_right ((hg' i hi).trans_eq (hσ i).symm)
  obtain rfl := strip_unique hn hc hs hτ' ht hσ'
  exact funext fun i => Nat.add_left_cancel ((hτ i).trans (hσ i).symm)

end LeanSF.HKOYEPositivity.Kostka
