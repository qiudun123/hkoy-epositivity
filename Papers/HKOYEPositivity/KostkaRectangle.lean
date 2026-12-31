module

public import Papers.HKOYEPositivity.KostkaPrimitive

/-! # The rectangular alternatives for primitive multiplicity one -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Kostka

open CoefficientField QtKostka
open scoped Classical

variable {n N m k : ℕ} {μ : Nat.Partition n} {ν : Nat.Partition N}

/-- A horizontal strip is contained in the outer diagram. -/
theorem length_le_of_strip {τ : Nat.Partition m} (hs : HorizontalStrip τ μ) :
    partitionLength τ ≤ partitionLength μ := by
  by_contra! hn
  have he : 0 < partitionPaddedRow τ (partitionLength μ) := partitionRow_pos τ ⟨_,hn⟩
  have hh := (hs (partitionLength μ)).1
  rw [partitionPaddedRow_eq_zero μ le_rfl] at hh
  omega

/-- Greedy removal from a nontrivial rectangle with more than one row
produces a nonrectangular shape, provided the strip is shorter than a row. -/
theorem Rectangle.not_rectangle_after_strip (h : Rectangle μ) (hl : 1 < partitionLength μ)
    {a : ℕ} (ha : 0 < a) (ha' : a < partitionPaddedRow μ 0)
    {τ : Nat.Partition m} (hs : HorizontalStrip τ μ)
    (he : ∀ i, partitionRowPrefix τ i + greedy μ a i = partitionRowPrefix μ i) :
    ¬ Rectangle τ := by
  have h0 : partitionPaddedRow τ 0 = partitionPaddedRow μ 0 :=
    le_antisymm (hs 0).1 ((h 1 hl).symm.le.trans (hs 0).2)
  let b := partitionLength μ - 1
  have hb : b < partitionLength μ := by dsimp [b]; omega
  have hb' : partitionLength μ ≤ b+1 := by dsimp [b]; omega
  have hi := he b
  have hj := he (b+1)
  rw [greedy, h b hb, Nat.sub_eq_zero_of_le ha'.le, add_zero] at hi
  rw [greedy, partitionPaddedRow_eq_zero μ hb', Nat.sub_zero, partitionRowPrefix_succ,
    partitionRowPrefix_succ, h b hb, hi, add_assoc, Nat.add_right_inj] at hj
  have hl' : b < partitionLength τ := by
    by_contra! hh
    rw [partitionPaddedRow_eq_zero τ hh] at hj
    omega
  intro ht
  rw [ht b hl', h0] at hj
  omega

/-- In a strictly dominating pair with the top shape shorter than the
content, multiplicity one forces a row or a rectangle one row short. -/
theorem Strict.classify (h : Strict μ ν (k+1)) (hn : partitionRowPrefix ν (k+1) = n)
    (hc : count μ ν (k+1) = 1) (hk : k < partitionLength ν)
    (hl : partitionLength μ ≤ k) : partitionLength μ ≤ 1 ∨
      (Rectangle μ ∧ partitionLength μ = k) := by
  by_cases h1 : partitionLength μ ≤ 1
  · exact Or.inl h1
  have hr := h.rectangle hn hc hk hl
  refine Or.inr ⟨hr, ?_⟩
  by_contra hne
  have hi := covers_of_count_pos hn (by omega : 0 < count μ ν (k+1))
  obtain ⟨τ, hs, he⟩ := hi.strip hn
  have hh := count_eq_one_of_strip hn hc hs (hi.greedy he)
  have hstrict := h.greedy he
  have hl' := length_le_of_strip hs
  apply hr.not_rectangle_after_strip (by omega)
    (show 0 < partitionPaddedRow ν k from partitionRow_pos ν ⟨_,hk⟩) (h.head (by omega)) hs he
  cases k with
  | zero => omega
  | succ j => exact hstrict.rectangle rfl hh (by omega) (by omega)

/-- The strictly dominating, reduced pair in the multiplicity-one theorem. -/
theorem classify (μ ν : Nat.Partition n) (hc : kostkaNumber μ ν = 1)
    (h : Strict μ ν (partitionLength ν)) (hl : partitionLength μ < partitionLength ν) :
    partitionLength μ ≤ 1 ∨ (Rectangle μ ∧ partitionLength μ + 1 = partitionLength ν) := by
  have hn := partitionRowPrefix_at_length ν
  rw [← count_full] at hc
  generalize he : partitionLength ν = k at h hn hl hc ⊢
  cases k with
  | zero => omega
  | succ j =>
    rcases h.classify hn hc (by omega) (by omega) with h'|⟨h', hh⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h',by omega⟩

end LeanSF.HKOYEPositivity.Kostka
