module

public import SymmetricFunctions.MacdonaldCorners

/-! # Constructing rectangular cuts at a common prefix -/

@[expose] public section

namespace LeanSF

open CoefficientField

variable {n m p r w : ℕ} {μ ν : Nat.Partition n} {u x : Nat.Partition m} {v y : Nat.Partition p}

/-- Criterion for a rectangular corner at the cut after r rows. -/
def ContainsCorner (r w : ℕ) (μ : Nat.Partition n) : Prop :=
  (∀ i, i < r → w ≤ partitionPaddedRow μ i) ∧ partitionPaddedRow μ r ≤ w

/-- The upper prefix contains all r times w cells of the rectangle. -/
theorem ContainsCorner.area (h : ContainsCorner r w μ) : r*w ≤ partitionRowPrefix μ r := by
  have hh := Finset.sum_le_sum (s := Finset.range r) (f := fun _ => w) (g := partitionPaddedRow μ)
    (fun i hi => h.1 i (Finset.mem_range.mp hi))
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, partitionRowPrefix] using hh

/-- The two residual partitions exist in any prescribed compatible degrees. -/
theorem ContainsCorner.parts (h : ContainsCorner r w μ)
    (hm : partitionRowPrefix μ r = m + r*w) (hn : m + r*w + p = n) :
    ∃ (u : Nat.Partition m) (v : Nat.Partition p), PartitionCorner r w μ u v := by
  obtain ⟨a,v,ha⟩ := exists_partitionRowSplit hm hn
  let b (i : ℕ) := partitionPaddedRow a i - w
  have hb : Antitone b := fun _ _ h' => Nat.sub_le_sub_right (partitionPaddedRow_antitone a h') w
  have hf (i : ℕ) (hi : i < r) : partitionPaddedRow μ i = w + b i := by
    dsimp [b]
    rw [ha.1, ite_eq_left hi, Nat.add_sub_of_le (h.1 i hi)]
  have hs : ∑ i ∈ Finset.range r, b i = m := by
    rw [partitionRowPrefix, Finset.sum_congr (s₂ := Finset.range r) rfl
      (fun i hi => hf i (Finset.mem_range.mp hi)), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul] at hm
    omega
  have hz (i : ℕ) (hi : r ≤ i) : b i = 0 := by
    dsimp [b]
    rw [partitionPaddedRow_eq_zero a (ha.length.trans hi), Nat.zero_sub]
  obtain ⟨u,hu⟩ := exists_partitionPaddedRows b hb hs hz
  refine ⟨u,v,?_,?_,?_,fun i => (ha.2 i).symm⟩
  · by_contra! hr
    have hh : 0 < partitionPaddedRow u r := partitionRow_pos u ⟨_,hr⟩
    rw [hu, hz r le_rfl] at hh
    omega
  · rw [ha.2, Nat.add_zero]
    exact h.2
  · intro i hi
    rw [hu]
    exact hf i hi

/-- The last width above a cut gives a rectangular corner. -/
theorem containsCorner_last (μ : Nat.Partition n) (r : ℕ) :
    ContainsCorner (r+1) (partitionPaddedRow μ r) μ :=
  ⟨fun _ hi => partitionPaddedRow_antitone μ (Nat.le_of_lt_succ hi),
    partitionPaddedRow_antitone μ (Nat.le_succ r)⟩

/-- When the two row sums coincide, every corner of the dominating shape
at this position is also a corner of the dominated shape. -/
theorem ContainsCorner.lower (h : ContainsCorner r w μ) (hd : partitionDominanceLE ν μ)
    (he : partitionRowPrefix ν r = partitionRowPrefix μ r) : ContainsCorner r w ν := by
  constructor
  · intro i hi
    cases r with
    | zero => omega
    | succ r =>
      have h₁ := h.1 r (by omega)
      have h₂ := hd r
      have h₃ := partitionPaddedRow_antitone ν (Nat.le_of_lt_succ hi)
      rw [partitionRowPrefix_succ, partitionRowPrefix_succ] at he
      omega
  · have h₁ := hd (r+1)
    rw [partitionRowPrefix_succ, partitionRowPrefix_succ, he] at h₁
    exact (Nat.le_of_add_le_add_left h₁).trans h.2

/-- For a positive-area cut both pairs have strictly smaller common degree. -/
theorem ContainsCorner.common (h : ContainsCorner r w μ) (hd : partitionDominanceLE ν μ)
    (he : partitionRowPrefix ν r = partitionRowPrefix μ r) (hr : 0 < r) (hw : 0 < w) :
    ∃ (m p : ℕ) (u x : Nat.Partition m) (v y : Nat.Partition p),
      PartitionCorner r w μ u v ∧ PartitionCorner r w ν x y ∧ m < n ∧ p < n := by
  let m := partitionRowPrefix μ r - r*w
  let p := n - partitionRowPrefix μ r
  have h1 := partitionRowPrefix_le_degree μ r
  have h2 := h.area
  have h3 := Nat.mul_pos hr hw
  have hm : partitionRowPrefix μ r = m + r*w := (Nat.sub_add_cancel h2).symm
  have hn : m + r*w + p = n := by dsimp [p]; omega
  obtain ⟨u,v,hu⟩ := h.parts hm hn
  obtain ⟨x,y,hx⟩ := (h.lower hd he).parts (he.trans hm) hn
  exact ⟨m,p,u,x,v,y,hu,hx,by omega,by omega⟩

end LeanSF
