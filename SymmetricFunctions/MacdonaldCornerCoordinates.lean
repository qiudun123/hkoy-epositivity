module

public import SymmetricFunctions.MacdonaldCorners
public import SymmetricFunctions.MacdonaldPrefixExtraction

import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Schur coordinates around a rectangular corner -/

@[expose] public section

namespace LeanSF

open CoefficientField

variable {n m p r w : ℕ} {μ ν : Nat.Partition n} {u x : Nat.Partition m} {v y : Nat.Partition p}

/-- Apply a full-column invariant to any number of full columns. -/
theorem exists_fullColumns {A : Type*} (F : ∀ {k : ℕ}, Nat.Partition k → Nat.Partition k → A)
    (hF : ∀ {k : ℕ} (a b : Nat.Partition k) (ha : partitionLength a ≤ r)
      (hb : partitionLength b ≤ r),
      F (partitionColumnShift r a ha) (partitionColumnShift r b hb) = F a b)
    (hu : partitionLength u ≤ r) (hx : partitionLength x ≤ r) (w : ℕ) :
    ∃ a b : Nat.Partition (m+r*w), partitionLength a ≤ r ∧ partitionLength b ≤ r ∧
      (∀ i, i < r → partitionPaddedRow a i = w + partitionPaddedRow u i) ∧
      (∀ i, i < r → partitionPaddedRow b i = w + partitionPaddedRow x i) ∧ F a b = F u x := by
  induction w with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero]
    exact ⟨u,x,hu,hx,fun _ _ => (zero_add _).symm,fun _ _ => (zero_add _).symm,rfl⟩
  | succ w ih =>
    obtain ⟨a,b,ha,hb,he,he',hf⟩ := ih
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨partitionColumnShift r a ha, partitionColumnShift r b hb,
      (partitionColumnShift_length _ _ _).le, (partitionColumnShift_length _ _ _).le,
      ?_, ?_, (hF a b ha hb).trans hf⟩
    · intro i hi
      have hh := partitionColumnShift_row r a ha ⟨i,hi⟩
      change partitionPaddedRow _ i = partitionPaddedRow a i + 1 at hh
      rw [hh, he i hi]
      omega
    · intro i hi
      have hh := partitionColumnShift_row r b hb ⟨i,hi⟩
      change partitionPaddedRow _ i = partitionPaddedRow b i + 1 at hh
      rw [hh, he' i hi]
      omega

/-- A row split together with full-column invariance produces a factorization
on the two parts outside the common rectangle. -/
theorem PartitionCorner.reduce {A : Type*} [Mul A]
    (F : ∀ {k : ℕ}, Nat.Partition k → Nat.Partition k → A)
    (hF : ∀ {k : ℕ} (a b : Nat.Partition k) (ha : partitionLength a ≤ r)
      (hb : partitionLength b ≤ r),
      F (partitionColumnShift r a ha) (partitionColumnShift r b hb) = F a b)
    (hs : ∀ a b : Nat.Partition (m+r*w), PartitionRowSplit r μ a v →
      PartitionRowSplit r ν b y → F μ ν = F a b * F v y)
    (h : PartitionCorner r w μ u v) (h' : PartitionCorner r w ν x y) : F μ ν = F u x * F v y := by
  obtain ⟨a,b,ha,hb,he,he',hf⟩ := exists_fullColumns F hF h.1 h'.1 w
  have hu : PartitionRowSplit r μ a v := by
    refine ⟨fun i => ?_, fun i => (h.2.2.2 i).symm⟩
    split_ifs with hi
    · exact (he i hi).trans (h.2.2.1 i hi).symm
    · exact partitionPaddedRow_eq_zero a (by omega)
  have hx : PartitionRowSplit r ν b y := by
    refine ⟨fun i => ?_, fun i => (h'.2.2.2 i).symm⟩
    split_ifs with hi
    · exact (he' i hi).trans (h'.2.2.1 i hi).symm
    · exact partitionPaddedRow_eq_zero b (by omega)
  rw [hs a b hu hx, hf]

namespace CoefficientField

open SymmetricFunction FiniteKernel.Prefix

/-- Full-column invariance for monomial coordinates of Schur functions. -/
theorem complete_schur_fullColumn (N : ℕ) (μ ν : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N) :
    hallForm RationalFunction (completeProduct RationalFunction (partitionColumnShift N ν hν))
      (schur RationalFunction (partitionColumnShift N μ hμ)) =
    hallForm RationalFunction (completeProduct RationalFunction ν) (schur RationalFunction μ) := by
  have he : rows N (partitionColumnShift N ν hν) =
      (∑ i : Fin N, Finsupp.single i 1) + rows N ν := by
    ext i
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (partitionColumnShift_row N ν hν i).trans (add_comm _ _)
  have hx : (∏ i : Fin N, MvPolynomial.X i : MvPolynomial (Fin N) RationalFunction) =
      MvPolynomial.monomial (∑ i : Fin N, Finsupp.single i 1) 1 :=
    (MvPolynomial.monomial_sum_one _ (fun i => Finsupp.single i 1)).symm
  rw [← schur_rows _ _ N (by rw [partitionColumnShift_length]), ← schur_rows _ ν N hν,
    finiteSchur_fullColumn, hx, he, MvPolynomial.coeff_monomial_mul, one_mul]

/-- Factorization of ordinary Kostka coordinates at a common corner. -/
theorem complete_schur_corner (h : PartitionCorner r w μ u v) (h' : PartitionCorner r w ν x y) :
    hallForm RationalFunction (completeProduct RationalFunction ν) (schur RationalFunction μ) =
    hallForm RationalFunction (completeProduct RationalFunction x) (schur RationalFunction u) *
      hallForm RationalFunction (completeProduct RationalFunction y) (schur RationalFunction v) :=
  PartitionCorner.reduce (fun {_} a b =>
    hallForm RationalFunction (completeProduct RationalFunction b) (schur RationalFunction a))
    (fun {_} => complete_schur_fullColumn r) (fun _ _ => complete_schur_split) h h'

/-- Factorization of ordinary P-to-Schur coordinates at a common corner. -/
theorem macdonaldP_corner_schur (h : PartitionCorner r w μ u v) (h' : PartitionCorner r w ν x y) :
    hallForm RationalFunction (macdonaldP μ) (schur RationalFunction ν) =
    hallForm RationalFunction (macdonaldP u) (schur RationalFunction x) *
      hallForm RationalFunction (macdonaldP v) (schur RationalFunction y) :=
  PartitionCorner.reduce (fun {_} a b =>
    hallForm RationalFunction (macdonaldP a) (schur RationalFunction b))
    (fun {_} => macdonaldP_fullColumn_schur r) (fun _ _ => macdonaldP_prefix_schur) h h'

end CoefficientField

end LeanSF
