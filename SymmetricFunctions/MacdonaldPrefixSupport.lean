module

public import SymmetricFunctions.MacdonaldPrefixMonomials

/-! # Dominance bounds for a separated product -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K : Type*} [Field K] {N r s m n p : ℕ}

/-- The largest rows among two disjoint pieces are bounded by the initial
rows of the whole partition. -/
theorem add_prefix_le {μ : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}
    (h : PartitionRowSplit r μ u v) {i : ℕ} (hi : i ≤ r) (j : ℕ) :
    partitionRowPrefix u i + partitionRowPrefix v j ≤ partitionRowPrefix μ (i+j) := by
  rw [h.upper hi, partitionRowPrefix, partitionRowPrefix, partitionRowPrefix, Finset.sum_range_add]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro k _
  rw [h.2]
  exact partitionPaddedRow_antitone μ (by omega)

/-- A sum over a subset of a concatenation can be computed on the two blocks. -/
theorem sum_split (S : Finset (Fin (r+s))) (f : Fin (r+s) → ℕ) :
    ∑ i ∈ S, f i = (∑ i ∈ Finset.univ.filter (fun i : Fin r => Fin.castAdd s i ∈ S),
      f (Fin.castAdd s i)) + (∑ j ∈ Finset.univ.filter (fun j : Fin s => Fin.natAdd r j ∈ S),
      f (Fin.natAdd r j)) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Fin.sum_univ_add (fun i => if i ∈ S then f i else 0),
    ← Finset.sum_filter]
  simp

/-- The product of independently dominated polynomials is dominated by the
concatenated label, even without symmetry within each block. -/
theorem Dominated.tensor {μ : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}
    {P : MvPolynomial (Fin r) K} {Q : MvPolynomial (Fin s) K}
    (hp : Dominated u P) (hq : Dominated v Q) (h : PartitionRowSplit r μ u v) :
    Dominated μ (tensor P Q) := by
  intro S
  let A := Finset.univ.filter (fun i : Fin r => Fin.castAdd s i ∈ S)
  let B := Finset.univ.filter (fun i : Fin s => Fin.natAdd r i ∈ S)
  have hc : S.card = A.card + B.card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using sum_split S (fun _ => 1)
  have ha : A.card ≤ r := by simpa only [Fintype.card_fin] using Finset.card_le_univ A
  rw [weightedTotalDegree]
  apply Finset.sup_le_iff.mpr
  intro d hd
  rw [mem_support_iff, coeff_tensor] at hd
  have h1 : Finsupp.weight (subsetWeight A) (fst d) ≤ partitionRowPrefix u A.card :=
    (le_weightedTotalDegree _ (mem_support_iff.mpr (left_ne_zero_of_mul hd))).trans (hp A)
  have h2 : Finsupp.weight (subsetWeight B) (snd d) ≤ partitionRowPrefix v B.card :=
    (le_weightedTotalDegree _ (mem_support_iff.mpr (right_ne_zero_of_mul hd))).trans (hq B)
  rw [weight_subsetWeight] at h1 h2
  rw [weight_subsetWeight, sum_split, hc]
  exact (Nat.add_le_add h1 h2).trans (add_prefix_le h ha B.card)

/-- Removing some terms by taking a component preserves all dominance bounds. -/
theorem Dominated.component {μ : Nat.Partition n} {P : MvPolynomial (Fin N) K}
    (hp : Dominated μ P) (w : Fin N → ℕ) (m : ℕ) :
    Dominated μ (weightedHomogeneousComponent w m P) := by
  intro S
  rw [weightedTotalDegree]
  apply Finset.sup_le_iff.mpr
  intro d hd
  have h : d ∈ P.support := by
    rw [mem_support_iff] at hd ⊢
    intro he
    rw [coeff_weightedHomogeneousComponent, he, ite_self] at hd
    exact hd rfl
  exact (le_weightedTotalDegree _ h).trans (hp S)

/-- The degree of the cut is bounded by the weight of the upper piece. -/
theorem Dominated.cut_degree {μ : Nat.Partition n} {P : MvPolynomial (Fin (r+s)) K}
    (hp : Dominated μ P) : weightedTotalDegree (cut (r+s) r) P ≤ partitionRowPrefix μ r := by
  exact (hp (finitePrefix (r+s) r)).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono (card_finitePrefix_le _ _)))

/-- The dominant exponent has cut weight equal to the size of the prefix. -/
theorem rows_cut (μ : Nat.Partition n) (r s : ℕ) :
    Finsupp.weight (cut (r+s) r) (rows (r+s) μ) = partitionRowPrefix μ r := by
  rw [cut, weight_subsetWeight, finitePrefix, Finset.sum_filter, Fin.sum_univ_add]
  simp only [rows, alphabetExponent_apply, Fin.val_castAdd, Fin.isLt, ite_true, Fin.val_natAdd,
    show ∀ k : ℕ, ¬r+k < r from fun _ => by omega, ite_false, Finset.sum_const_zero, add_zero]
  exact Fin.sum_univ_eq_sum_range (partitionPaddedRow μ) r

/-- A monic eigenfunction with a prescribed bound on the exponent diagram. -/
def Regular (a b : K) (μ : Nat.Partition n) (P : MvPolynomial (Fin N) K) : Prop :=
  Dominated μ P ∧ P.coeff (rows N μ) = 1 ∧
    Equation a (spectrum a b (rows N μ)) (den K N) (wt b) P

/-- The top component in the first r variables is exactly the product of
the two normalized eigenvectors indexed by the cut pieces. -/
theorem Regular.split {a b : K} {μ : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}
    {T : MvPolynomial (Fin (r+s)) K} {P : MvPolynomial (Fin r) K} {Q : MvPolynomial (Fin s) K}
    (ht : Regular a b μ T) (hp : Regular a b u P) (hq : Regular a b v Q)
    (h : PartitionRowSplit r μ u v) (hs : Separates a b (r+s) μ) :
    weightedHomogeneousComponent (cut (r+s) r) m T = tensor P Q := by
  have hh : spectrum a b (rows (r+s) μ) = spectrum a b (rows r u) + b^r * spectrum a b (rows s v) :=
    spectrum_split a b h s
  apply Equation.unique (cut_antitone _ _) hs (ht.1.component _ _) (hp.1.tensor hq.1 h)
    (ht.2.2.initial _ (ht.1.cut_degree.trans_eq h.weight))
  · rw [hh]
    exact hp.2.2.tensor hq.2.2
  · rw [coeff_weightedHomogeneousComponent, rows_cut, h.weight, ite_eq_left rfl, ht.2.1,
      coeff_tensor, fst_rows h, snd_rows h, hp.2.1, hq.2.1, one_mul]

end LeanSF.FiniteKernel.Prefix
