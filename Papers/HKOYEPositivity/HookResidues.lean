module

public import SymmetricFunctions.Core.MacdonaldEvaluation
public import SymmetricFunctions.Models.MarkedPolynomials
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # The poles visible in the diagram generating function

The complete symmetric functions on (1−t) Bμ generate a geometric ratio
with simple poles at the inverses of the cell weights. Above each first-row
cell, the preceding cell in the same column forces a zero in every residue.
The remaining exponents are exactly the possible horizontal arms of hooks.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Hook

open SymmetricFunction CoefficientField FiniteKernel Finset

/-- The complete coordinate obtained by evaluating one row against a diagram. -/
noncomputable def moment {n : ℕ} (μ : Nat.Partition n) (d : ℕ) : RationalFunction :=
  scalarAlphabet ((1-t)*partitionB μ) (complete RationalFunction d)

/-- The diagram times 1−t is the virtual difference of the cell weights
and the same weights scaled by t. -/
theorem cell_alphabet (D : YoungDiagram) :
    scalarAlphabet ((1-t)*diagramB D) =
      (finiteAlphabetEvaluation RationalFunction RationalFunction D.cells cellParameterWeight).comp
        (differenceAlphabet RationalFunction t) := by
  apply power_algHom_ext
  intro k
  rw [scalarAlphabet_powerSum, map_mul, map_sub, map_one, adams_t, adams_diagramB,
    AlgHom.comp_apply, differenceAlphabet_powerSum, map_smul, smul_eq_mul,
    finiteAlphabetEvaluation_powerSum]

/-- The degree-d moments are the actual coefficients of the geometric ratio. -/
theorem moment_eq_coefficient {n : ℕ} (μ : Nat.Partition n) (d : ℕ) :
    moment μ d = PowerSeries.coeff d (geometricRatio (YoungDiagram.ofPartition μ).cells
      cellParameterWeight t) := by
  have h := congrArg (PowerSeries.coeff d)
    (map_finiteAlphabetEvaluation_difference_completeSeries RationalFunction RationalFunction
      (YoungDiagram.ofPartition μ).cells cellParameterWeight t)
  rw [PowerSeries.coeff_map] at h
  simp only [completeSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [moment, partitionB, cell_alphabet]
  exact h

/-- A cell strictly above its predecessor contributes zero to the partial fractions. -/
theorem residue_vanish {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) (hp : c.1 ≠ 0) :
    differenceWeight D.cells cellParameterWeight t c = 0 := by
  rcases c with ⟨i,j⟩
  cases i with
  | zero => exact (hp rfl).elim
  | succ i =>
    have h : (i,j) ∈ D := D.up_left_mem (Nat.le_succ _) le_rfl hc
    rw [differenceWeight]
    apply prod_eq_zero (mem_erase.mpr ⟨show (i,j) ≠ (i+1,j) by simp, h⟩)
    simp only [cellParameterWeight, pow_succ]
    rw [show q^j * (t^i*t)-t*(q^j*t^i) = 0 by ring, zero_div]

/-- The first-row residue, extended by zero to all arms smaller than the degree. -/
noncomputable def residue {n : ℕ} (μ : Nat.Partition n) (j : Fin n) : RationalFunction := by
  classical
  let D := YoungDiagram.ofPartition μ
  exact if (0,j.val) ∈ D.cells then (1-t)*differenceWeight D.cells cellParameterWeight t (0,j.val)
    else 0

/-- The entire first row fits between exponents zero and n−1. -/
theorem row_bound {n : ℕ} (μ : Nat.Partition n) :
    (YoungDiagram.ofPartition μ).rowLen 0 ≤ n := by
  have h := LeanSF.partitionLength_le_degree μ.conjugate
  rwa [partitionLength, partitionDiagram_conjugate, YoungDiagram.colLen_transpose] at h

/-- Every positive coefficient is a linear combination of the geometric
sequences q^(jd) with weights given by the first-row residues. -/
theorem moment_residues {n : ℕ} (μ : Nat.Partition n) (d : ℕ) (hd : 0 < d) :
    moment μ d = ∑ j : Fin n, residue μ j * (q^j.val)^d := by
  classical
  let D := YoungDiagram.ofPartition μ
  rw [moment_eq_coefficient, geometricRatio_positive_coefficient _ _ _
    cellParameterWeight_injective.injOn (fun c _ => cellParameterWeight_ne_zero c) _ hd]
  rw [← Finset.sum_filter_of_ne (p := fun c : ℕ × ℕ => c.1 = 0) (by
    intro c hc hne
    by_contra hp
    exact hne (by rw [residue_vanish hc hp, mul_zero, zero_mul]))]
  rw [← Finset.sum_filter_of_ne (p := fun j : Fin n => (0,j.val) ∈ D.cells) (by
    intro j _ hne
    by_contra hp
    exact hne (by simp [residue, D] at hp ⊢; simp [hp]))]
  symm
  refine Finset.sum_bij (fun j _ => (0,j.val)) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩
  · intro j _ k _ h
    exact Fin.ext (congrArg Prod.snd h)
  · rintro ⟨i,j⟩ hc
    obtain ⟨h,rfl⟩ := mem_filter.mp hc
    have hj := (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (row_bound μ)
    exact ⟨⟨j,hj⟩, mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  intro j hj
  have h : (0,j.val) ∈ (YoungDiagram.ofPartition μ).cells := (mem_filter.mp hj).2
  simp only [residue, ite_eq_left h, cellParameterWeight, pow_zero, mul_one]

/-- The q-powers are distinct since they are weights of distinct first-row cells. -/
theorem nodes_injective (n : ℕ) : Function.Injective (fun j : Fin n => q^j.val) := by
  intro i j h
  have he : cellParameterWeight (0,i.val) = cellParameterWeight (0,j.val) := by
    simpa only [cellParameterWeight, pow_zero, mul_one] using h
  exact Fin.ext (congrArg Prod.snd (cellParameterWeight_injective he))

/-- The geometric moments in positive degrees determine all their weights,
including the coefficient at the node 1. -/
theorem separate {n : ℕ} (a b : Fin n → RationalFunction)
    (h : ∀ d : ℕ, 0 < d → (∑ j, a j * (q^j.val)^d) = ∑ j, b j * (q^j.val)^d)
    (j : Fin n) : a j = b j := by
  let u := fun i : Fin n => fun d : ℕ => (q^i.val)^(d+1)
  have hu : ∀ (i : Fin n) (d : ℕ), u i d.succ = q^i.val * u i d := fun i d => pow_succ' _ _
  have hs : ∀ d, ∑ i : Fin n, (a i - b i)*u i d = 0 := by
    intro d
    simp only [u, sub_mul, Finset.sum_sub_distrib, h _ (Nat.succ_pos _), sub_self]
  by_contra he
  have hz := eigenfunction_sum_separate Nat.succ _ (nodes_injective n) u hu _ hs j
    (sub_ne_zero.mpr he) 0
  exact pow_ne_zero _ (pow_ne_zero j.val (show q ≠ 0 from parameter_ne_zero 0)) hz

end LeanSF.HKOYEPositivity.Hook
