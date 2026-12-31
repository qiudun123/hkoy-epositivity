module

public import Papers.HKOYEPositivity.BlockProducts
public import Papers.HKOYEPositivity.KostkaRectangle
public import Papers.HKOYEPositivity.TwoColumns
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # The two multiplicity-one orientations at a common corner -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Certificate

variable {n m p r w : ℕ}

variable {μ ν : Nat.Partition n} {u x : Nat.Partition m} {v y : Nat.Partition p}

/-- In both the primal and dual problems a common rectangle produces
one ordinary length-one block per cell. -/
theorem BlockCase.corner (h : PartitionCorner r w μ u v) (h' : PartitionCorner r w ν x y)
    (hu : BlockCase u x) (hv : BlockCase v y) : BlockCase μ ν := by
  let D := YoungDiagram.ofPartition μ
  let f (i j : ℕ) := 1 - q ^ diagramArm D (i,j) * t ^ (diagramLeg D (i,j)+1)
  have hc : BlockValue (r*w) (∏ i ∈ Finset.range r, ∏ j ∈ Finset.range w, f i j) := by
    have hi (i : ℕ) : BlockValue w (∏ j ∈ Finset.range w, f i j) := by
      simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] using
        BlockValue.prod (Finset.range w) (f i) (fun _ => 1)
          (fun j _ => BlockValue.simple _ _ (Nat.succ_pos _))
    simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using
      BlockValue.prod (Finset.range r) (fun i => ∏ j ∈ Finset.range w, f i j)
        (fun _ => w) (fun i _ => hi i)
  change BlockValue n (hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν))
  rw [macdonaldJ_corner_schur h h']
  have he : m+p+r*w = n := by rw [add_right_comm]; exact h.degree
  have hb := BlockValue.mul (BlockValue.mul hu hv) hc
  rw [he] at hb
  exact hb

/-- At a common rectangular corner the two tableau counts multiply. -/
theorem kostkaNumber_corner (h : PartitionCorner r w μ u v) (h' : PartitionCorner r w ν x y) :
    kostkaNumber μ ν = kostkaNumber u x * kostkaNumber v y := by
  have he := complete_schur_corner h h'
  rw [hall_complete_schur, hall_complete_schur, hall_complete_schur] at he
  apply Nat.cast_injective (R := RationalFunction)
  rw [Nat.cast_mul]
  exact he

/-- The two orientations in the multiplicity-one result. -/
def BothCases (μ ν : Nat.Partition n) : Prop :=
  BlockCase μ ν ∧ BlockCase ν.conjugate μ.conjugate

/-- Transpose the two pieces in reverse order for the second orientation. -/
theorem BothCases.corner (h : PartitionCorner r w μ u v) (h' : PartitionCorner r w ν x y)
    (hu : BothCases u x) (hv : BothCases v y) : BothCases μ ν :=
  ⟨BlockCase.corner h h' hu.1 hv.1,
    BlockCase.corner h'.conjugate h.conjugate hv.2 hu.2⟩

/-- A positive row follows from a nonzero total degree. -/
theorem length_pos_of_degree (μ : Nat.Partition n) (hn : 0 < n) : 0 < partitionLength μ := by
  by_contra! hz
  have he := partitionRowPrefix_stable μ hz
  rw [partitionRowPrefix_zero] at he
  omega

/-- A reducible pair at multiplicity one falls into two strictly smaller
pairs, each still at multiplicity one. -/
theorem Kostka.reduce (hc : kostkaNumber μ ν = 1)
    (he : partitionRowPrefix ν (r+1) = partitionRowPrefix μ (r+1))
    (hr : r < partitionLength μ)
    (ih : ∀ k, k < n → ∀ a b : Nat.Partition k, kostkaNumber a b = 1 → BothCases a b) :
    BothCases μ ν := by
  have hd := dominance μ ν (by omega)
  obtain ⟨m,p,u,x,v,y,hu,hx,hm,hp⟩ := (containsCorner_last μ r).common hd he
    (Nat.succ_pos _) (partitionRow_pos μ ⟨r,hr⟩)
  rw [kostkaNumber_corner hu hx] at hc
  have h1 := Nat.eq_one_of_dvd_one (show kostkaNumber u x ∣ 1 from ⟨_,hc.symm⟩)
  rw [h1, one_mul] at hc
  exact BothCases.corner hu hx (ih m hm _ _ h1) (ih p hp _ _ hc)

/-- For a single row both claims follow from the extreme Schur formulas. -/
theorem BothCases.row (μ ν : Nat.Partition n) (hμ : partitionLength μ ≤ 1) :
    BothCases μ ν := by
  rw [row_of_length_le_one μ hμ]
  exact ⟨BlockCase.row ν, BlockCase.column ν.conjugate⟩

/-- Induction for both multiplicity-one cases. Every step except a one-row
deficit rectangle is elementary or genuinely of smaller degree. -/
theorem Kostka.induction
    (base : ∀ {k : ℕ} (a b : Nat.Partition k), Rectangle a →
      1 < partitionLength a → partitionLength a + 1 = partitionLength b →
      partitionDominanceLE b a → BothCases a b)
    (μ ν : Nat.Partition n) (hc : kostkaNumber μ ν = 1) : BothCases μ ν := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hμ : partitionLength μ ≤ 1
    · exact BothCases.row μ ν hμ
    have hd := dominance μ ν (by omega)
    have hl := partitionDominanceLE_length ν μ hd
    rcases lt_or_eq_of_le hl with hlt|he
    · by_cases hs : Strict μ ν (partitionLength ν)
      · rcases classify μ ν hc hs hlt with hrow|⟨ha,hb⟩
        · exact BothCases.row μ ν hrow
        · exact base μ ν ha (by omega) hb hd
      · unfold Strict at hs
        push Not at hs
        obtain ⟨i,hi,hi',hle⟩ := hs
        have he := le_antisymm (hd i) hle
        have hr : i < partitionLength μ := by
          by_contra! hr
          rw [partitionRowPrefix_stable μ hr] at he
          exact (partitionRowPrefix_lt_degree ν i hi').ne he
        cases i with
        | zero => omega
        | succ r => exact reduce hc he (by omega) ih
    · let r := partitionLength μ - 1
      have hr : partitionLength μ = r+1 := by dsimp [r]; omega
      exact reduce (r := r) hc (by rw [partitionRowPrefix_stable ν (by omega),
        partitionRowPrefix_stable μ (by omega)]) (by omega) ih

end LeanSF.HKOYEPositivity
