module

public import SymmetricFunctions.MacdonaldPrefixMonic

import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Independent products at a common row cut -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

open CoefficientField SymmetricFunction

variable {N r s m n p : ℕ}

/-- A bound on the full length bounds the lower piece as well. -/
theorem length_lower {μ : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}
    (h : PartitionRowSplit r μ u v) (hl : partitionLength μ ≤ r+s) : partitionLength v ≤ s := by
  by_contra! h'
  have hh : 0 < partitionPaddedRow v s := partitionRow_pos v ⟨s,h'⟩
  rw [h.2, partitionPaddedRow_eq_zero μ hl] at hh
  omega

/-- A pair of pieces determines its original partition. -/
theorem split_injective {μ ν : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}
    (h : PartitionRowSplit r μ u v) (h' : PartitionRowSplit r ν u v) : μ = ν := by
  apply partitionRowPrefix_injective
  intro k
  by_cases hk : k ≤ r
  · exact (h.upper hk).symm.trans (h'.upper hk)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
  exact (h.lower l).trans (h'.lower l).symm

/-- The highest possible component in the first r variables of a Schur polynomial. -/
theorem schur_split {μ : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}
    (h : PartitionRowSplit r μ u v) (s : ℕ) (hl : partitionLength μ ≤ r+s) :
    weightedHomogeneousComponent (cut (r+s) r) m (finiteSchur RationalFunction (r+s) μ) =
      tensor (finiteSchur RationalFunction r u) (finiteSchur RationalFunction s v) :=
  (regular_schur _ _ hl).split (regular_schur _ _ h.length)
    (regular_schur _ _ (length_lower h hl)) h (separates_reciprocal _ μ)

/-- The highest possible component in the first r variables of an ordinary
Macdonald polynomial at independent q,t. -/
theorem macdonald_split {μ : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}
    (h : PartitionRowSplit r μ u v) (s : ℕ) (hl : partitionLength μ ≤ r+s) :
    weightedHomogeneousComponent (cut (r+s) r) m (finiteMacdonaldP (r+s) μ) =
      tensor (finiteMacdonaldP r u) (finiteMacdonaldP s v) :=
  (regular_macdonald _ _ hl).split (regular_macdonald _ _ h.length)
    (regular_macdonald _ _ (length_lower h hl)) h (separates_macdonald _ μ)

/-- A component above a proved row bound vanishes. -/
theorem component_zero {K : Type*} [Field K] {μ : Nat.Partition n}
    {P : MvPolynomial (Fin (r+s)) K} (hp : Dominated μ P) (hm : partitionRowPrefix μ r < m) :
    weightedHomogeneousComponent (cut (r+s) r) m P = 0 := by
  ext d
  rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hd
  · by_contra h
    have hh := (le_weightedTotalDegree (cut (r+s) r) (mem_support_iff.mpr h)).trans hp.cut_degree
    exact hm.not_ge (hd ▸ hh)
  · rfl

/-- The ordinary monomial coefficient of a Schur function can be read in any
alphabet accommodating the exponent. -/
theorem schur_rows (μ ν : Nat.Partition n) (N : ℕ) (hν : partitionLength ν ≤ N) :
    (finiteSchur RationalFunction N μ).coeff (rows N ν) =
      hallForm RationalFunction (completeProduct RationalFunction ν) (schur RationalFunction μ) := by
  rw [← specialize_schur, ← schurBasis_coe]
  change (homogeneousPolynomialSpecialize RationalFunction N n (schurBasis RationalFunction n μ)).coeff
    (rows N ν) = _
  rw [coeff_rows hν]
  generalize schurBasis RationalFunction n μ = f
  have hh := congrArg (fun g : SymmetricFunction.homogeneousSubmodule RationalFunction n =>
    hallForm RationalFunction (completeProduct RationalFunction ν) g.val)
    ((monomialBasis RationalFunction n).sum_repr f)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    monomialBasis_coe, hallForm_completeProduct_monomialSymmetric, smul_eq_mul, mul_ite, mul_zero,
    mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hh

/-- Ordinary monomial coordinates of Schur functions factor at every common cut. -/
theorem complete_schur_split {μ ν : Nat.Partition n} {u x : Nat.Partition m}
    {v y : Nat.Partition p} (h : PartitionRowSplit r μ u v) (h' : PartitionRowSplit r ν x y) :
    hallForm RationalFunction (completeProduct RationalFunction ν) (schur RationalFunction μ) =
    hallForm RationalFunction (completeProduct RationalFunction x) (schur RationalFunction u) *
      hallForm RationalFunction (completeProduct RationalFunction y) (schur RationalFunction v) := by
  have hμ : partitionLength μ ≤ r+n := (LeanSF.partitionLength_le_degree μ).trans (by omega)
  have hν : partitionLength ν ≤ r+n := (LeanSF.partitionLength_le_degree ν).trans (by omega)
  have hh := congrArg (fun P : MvPolynomial (Fin (r+n)) RationalFunction =>
    P.coeff (rows (r+n) ν)) (schur_split h n hμ)
  simpa only [coeff_weightedHomogeneousComponent, rows_cut, h'.weight, ite_true,
    coeff_tensor, fst_rows h', snd_rows h', schur_rows μ ν _ hν, schur_rows u x _ h'.length,
    schur_rows v y _ (length_lower h' hν)] using hh

end LeanSF.FiniteKernel.Prefix
