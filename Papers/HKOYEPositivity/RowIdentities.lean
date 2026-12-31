module

public import Papers.HKOYEPositivity.OrdinarySpecializations
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Row and column identities for the two normalizations

The signed adjacent differences are recorded over the integers. A downward
jump of the original shifted rows need not be nonnegative.
-/

@[expose] public section
namespace LeanSF.HKOYEPositivity

open Finset FiniteGeometric CoefficientField SymmetricFunction

variable {n k : ℕ}

/-- Reading the inclusive legs in column j yields all integers from 1
to the height of the column, including the empty-column case. -/
theorem column_heights_image (D : YoungDiagram) (j : ℕ) :
    (D.col j).image (cellHeight D) = Icc 1 (D.colLen j) := by
  rw [YoungDiagram.col_eq_prod]
  ext h
  simp only [mem_image, mem_product, mem_range, mem_singleton, mem_Icc, Prod.exists, cellHeight]
  constructor
  · rintro ⟨i, l, ⟨hi,rfl⟩, rfl⟩
    omega
  · intro he
    refine ⟨D.colLen j - h,j,⟨?_,rfl⟩,?_⟩ <;> omega

/-- Distinct cells of a fixed column have distinct inclusive legs. -/
theorem column_heights_injective (D : YoungDiagram) (j : ℕ) :
    Set.InjOn (cellHeight D) ↑(D.col j) := by
  rw [YoungDiagram.col_eq_prod]
  rintro ⟨i, r⟩ hi ⟨m, s⟩ hm he
  have hr : r = j := mem_singleton.mp (mem_product.mp hi).2
  have hs : s = j := mem_singleton.mp (mem_product.mp hm).2
  subst r s
  have hir : i < D.colLen j := mem_range.mp (mem_product.mp hi).1
  have hmr : m < D.colLen j := mem_range.mp (mem_product.mp hm).1
  simp only [cellHeight] at he
  have : i = m := by omega
  rw [this]

/-- The row expansion of B written with the geometric quotient 1−q.
The final row is padded by zero. -/
theorem partitionB_row_quotient (μ : Nat.Partition n) :
    partitionB μ = ∑ i : Fin (n+1),
      t^i.val * ((1 - q^partitionPaddedRow μ i.val) / (1-q)) := by
  rw [partitionB, diagramB_eq_sum_rows _ (n+1)
    ((partitionLength_le_degree μ).trans (Nat.le_succ _)), ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  change qInteger q (partitionPaddedRow μ i.val) * t^i.val = _
  rw [LowDegree.geometric_fraction q independent_q_ne_one, mul_comm,
    ← neg_div_neg_eq (q^partitionPaddedRow μ i.val - 1) (q-1), neg_sub, neg_sub]

/-- The unsorted tuple has signed difference k minus the unshifted
row decrease, including the possibility of a negative difference. -/
theorem shifted_difference (μ : Nat.Partition n) (k : ℕ) (i : Fin n) :
    (shifted μ k i.succ : ℤ) - shifted μ k i.castSucc =
      (k : ℤ) - ((partitionPaddedRow μ i.val : ℤ) - partitionPaddedRow μ (i.val+1)) := by
  simp only [shifted, Fin.val_succ, Fin.val_castSucc, Nat.mul_succ]
  omega

/-- Exact adjacent-row differences after sorting. The nonnegative
subtractions in sortedRow are justified by the lower bound on z. -/
theorem sortedRow_difference (μ : Nat.Partition n) (hk : 1 ≤ k) (i : Fin n) :
    (sortedRow μ k i.castSucc : ℤ) - sortedRow μ k i.succ =
      (k : ℤ) - ((ordered μ k i.succ : ℤ) - ordered μ k i.castSucc) := by
  rw [← sortedRow_shift μ hk i.succ, ← sortedRow_shift μ hk i.castSucc]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.mul_succ]
  omega

/-- The coefficient of e₁₁ in the degree-two row formula vanishes at k=1.
The rest of the formula equals the degree-two column specialization. -/
theorem degree_two_row_at_one {K : Type} [Field K] [Algebra ℚ K] (x : K)
    (hx : x ≠ 0) (h1 : x ≠ 1) :
    x * qInteger x 1 * qInteger x (1-1) = 0 ∧
    (normalizedF PathExamples.part2 1 x).val = (1+x) • elementary K 2 := by
  constructor
  · rw [Nat.sub_self, qInteger_zero, mul_zero]
  · rw [normalizedF_low _ (by decide), LowDegree.negative_two x hx h1 (by decide)]
    simp [qInteger_succ]

end LeanSF.HKOYEPositivity
