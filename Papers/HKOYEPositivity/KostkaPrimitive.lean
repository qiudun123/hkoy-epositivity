module

public import Papers.HKOYEPositivity.KostkaUniqueness

/-! # Perturbing a greedy horizontal strip at a pair of corners -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Kostka

open CoefficientField QtKostka
open scoped Classical

variable {n N m k : ℕ} {μ : Nat.Partition n} {ν : Nat.Partition N}

/-- Move one box of a removal from row b to row a, with a < b. -/
def move (f : ℕ → ℕ) (a b i : ℕ) : ℕ :=
  f i + if a < i ∧ i ≤ b then 1 else 0

/-- A strict unused slot at a and a removed box at b make the move possible. -/
theorem Losses.move {f : ℕ → ℕ} {a b : ℕ} (h : Losses μ f) (hab : a < b)
    (ha : f (a+1) + partitionPaddedRow μ (a+1) < f a + partitionPaddedRow μ a)
    (hb : f b < f (b+1)) : Losses μ (move f a b) := by
  refine ⟨by simp [Kostka.move, h.1], fun i => ?_⟩
  obtain ⟨hi, hi'⟩ := h.2 i
  by_cases he : i = a
  · subst i
    simp only [Kostka.move, Nat.lt_add_one, Nat.succ_le_iff.mpr hab, and_self, ite_true,
      lt_self_iff_false, false_and, ite_false]
    omega
  by_cases he' : i = b
  · subst i
    simp only [Kostka.move, hab, le_refl, and_self, ite_true, Nat.not_succ_le_self,
      and_false, ite_false]
    omega
  · have heq : (a < i+1 ∧ i+1 ≤ b) ↔ (a < i ∧ i ≤ b) := by omega
    simp only [Kostka.move, heq]
    omega

/-- Multiplicity one rules out two separated corners in a strictly
dominating shape with fewer rows than positive letters. -/
theorem Strict.no_corners (h : Strict μ ν (k+1)) (hn : partitionRowPrefix ν (k+1) = n)
    (hc : count μ ν (k+1) = 1) (hk : k < partitionLength ν)
    {a b : ℕ} (hab : a < b) (hb : b < k)
    (ha : partitionPaddedRow μ a = partitionPaddedRow μ 0)
    (ha' : partitionPaddedRow μ (a+1) < partitionPaddedRow μ a)
    (hb' : 0 < partitionPaddedRow μ b) (hb'' : partitionPaddedRow μ (b+1) = 0) : False := by
  let f := Kostka.greedy μ (partitionPaddedRow ν k)
  have hcov := covers_of_count_pos hn (by omega : 0 < count μ ν (k+1))
  have hl := hcov.length hn
  have hs : Losses μ f := hcov.losses
  have hu : f (a+1) + partitionPaddedRow μ (a+1) < f a + partitionPaddedRow μ a := by
    have ht := h.head (by omega)
    dsimp [f, Kostka.greedy]
    rw [Nat.sub_add_eq_max, Nat.sub_add_eq_max]
    apply lt_of_lt_of_le _ (le_max_right _ _)
    exact max_lt (ht.trans_eq ha.symm) ha'
  have hd : f b < f (b+1) := by
    have ht : 0 < partitionPaddedRow ν k := partitionRow_pos ν ⟨k,hk⟩
    dsimp [f, Kostka.greedy]
    rw [hb'', Nat.sub_zero]
    exact Nat.sub_lt ht hb'
  have he : f (k+1) = partitionPaddedRow ν k := by
    dsimp [f, Kostka.greedy]
    rw [partitionPaddedRow_eq_zero μ hl, Nat.sub_zero]
  have he' : move f a b (k+1) = partitionPaddedRow ν k := by
    rw [move, ite_eq_right (by omega), Nat.add_zero, he]
  obtain ⟨τ, _, hτ⟩ := hcov.strip hn
  have hg (i : ℕ) (hi : i ≤ k) : partitionRowPrefix ν i + f i ≤ partitionRowPrefix μ i :=
    (Nat.add_le_add_right (hcov.greedy hτ i hi) (f i)).trans_eq (hτ i)
  have hg' (i : ℕ) (hi : i ≤ k) :
      partitionRowPrefix ν i + move f a b i ≤ partitionRowPrefix μ i := by
    rw [move]
    split_ifs with hm
    · have ht := h.greedy hτ i (by omega) (by omega)
      have hu' : partitionRowPrefix τ i + f i = partitionRowPrefix μ i := hτ i
      omega
    · simpa only [add_zero] using hg i hi
  have heq := losses_unique hn hc hs (hs.move hab hu hd) he he' hg hg'
  have hv := congrFun heq b
  simp [move, hab] at hv

/-- Constant positive part of the padded row sequence. -/
def Rectangle (μ : Nat.Partition n) : Prop :=
  ∀ i, i < partitionLength μ → partitionPaddedRow μ i = partitionPaddedRow μ 0

/-- Every positive row has the first row's width, since an earlier drop
would permit the preceding move. -/
theorem Strict.rectangle (h : Strict μ ν (k+1)) (hn : partitionRowPrefix ν (k+1) = n)
    (hc : count μ ν (k+1) = 1) (hk : k < partitionLength ν)
    (hl : partitionLength μ ≤ k) : Rectangle μ := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := ih (by omega)
    by_contra hne
    have hh := partitionPaddedRow_antitone μ (Nat.le_succ i)
    let b := partitionLength μ - 1
    have hb : b < partitionLength μ := by dsimp [b]; omega
    have hb' : partitionLength μ ≤ b+1 := by dsimp [b]; omega
    have h' : partitionPaddedRow μ (i+1) < partitionPaddedRow μ i :=
      lt_of_le_of_ne hh (fun het => hne (het.trans he))
    exact h.no_corners hn hc hk (b := b) (by dsimp [b]; omega) (by omega) he h'
      (partitionRow_pos μ ⟨b,hb⟩) (partitionPaddedRow_eq_zero μ hb')

end LeanSF.HKOYEPositivity.Kostka
