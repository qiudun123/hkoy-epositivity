module

public import Papers.HKOYEPositivity.HookColumns
public import Papers.HKOYEPositivity.HookMoments
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Cancel the internal factors in a first-row residue

The pole of the term with horizontal arm j is indexed by (0,j). Every
factor for an internal cell occurs in the numerator shifted up by one,
and cancels with a denominator factor for that cell. Distinct monomials
in independent indeterminates guarantee that the cancellation is valid.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Hook

open CoefficientField SymmetricFunction FiniteKernel Finset

/-- The residue with the original cell denominator cleared. -/
theorem clear_residue {n : ℕ} (μ : Nat.Partition n) (j : Fin n)
    (hj : j.val < (YoungDiagram.ofPartition μ).rowLen 0) :
    let D := YoungDiagram.ofPartition μ
    residue μ j * (q^j.val * ∏ c ∈ D.cells.erase (0,j.val),
      (q^j.val - cellParameterWeight c)) =
      ∏ c ∈ D.cells, (q^j.val - t*cellParameterWeight c) := by
  intro D
  have hc : (0,j.val) ∈ D.cells := YoungDiagram.mem_iff_lt_rowLen.mpr hj
  have he : cellParameterWeight (0,j.val) = q^j.val := by simp [cellParameterWeight]
  have hd : (∏ c ∈ D.cells.erase (0,j.val), (q^j.val - cellParameterWeight c)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr ?_
    intro h
    exact (mem_erase.mp hc).1 (cellParameterWeight_injective (h.symm.trans he.symm))
  have hr : residue μ j = (1-t)*differenceWeight D.cells cellParameterWeight t (0,j.val) := by
    exact ite_eq_left hc
  rw [hr, differenceWeight, he, prod_div_distrib,
    ← mul_prod_erase D.cells (fun c => q^j.val - t * cellParameterWeight c) hc, he]
  rw [mul_mul_mul_comm, div_mul_cancel₀ _ hd, sub_mul, one_mul]

/-- Telescoping the columns leaves their upper endpoints as numerator
and the other nodes of the first row as denominator. -/
theorem endpoint_residue {n : ℕ} (μ : Nat.Partition n) (j : Fin n)
    (hj : j.val < (YoungDiagram.ofPartition μ).rowLen 0) :
    let D := YoungDiagram.ofPartition μ
    residue μ j * (q^j.val * ∏ i ∈ (range (D.rowLen 0)).erase j.val, (q^j.val - q^i)) =
      ∏ i ∈ range (D.rowLen 0), (q^j.val - q^i*t^D.colLen i) := by
  intro D
  let f := fun c => q^j.val - cellParameterWeight c
  have hd : (∏ c ∈ internalCells D, f c) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr ?_
    intro h
    have he : cellParameterWeight (0,j.val) = cellParameterWeight c := by
      simpa only [cellParameterWeight, pow_zero, mul_one] using h
    exact (mem_filter.mp hc).2 (congrArg Prod.fst (cellParameterWeight_injective he).symm)
  have hs : (∏ c ∈ D.cells, (q^j.val - t*cellParameterWeight c)) =
      ∏ c ∈ D.cells, f (c.1+1,c.2) := by
    refine prod_congr rfl fun c _ => ?_
    simp only [f, cellParameterWeight, pow_succ]
    ring
  have h := clear_residue μ j hj
  change residue μ j * (q^j.val * ∏ c ∈ D.cells.erase (0,j.val), f c) = _ at h
  rw [hs, product_terminal, product_initial_erase, ← mul_assoc, ← mul_assoc] at h
  have he := mul_right_cancel₀ hd h
  simpa only [f,cellParameterWeight,pow_zero,mul_one,mul_assoc] using he

/-- The Π eigenvalue under the same splitting of the diagram. -/
theorem pi_split {n : ℕ} (μ : Nat.Partition n) (hn : 0 < n) :
    let D := YoungDiagram.ofPartition μ
    partitionPi μ = geometricCompleteDenominator RationalFunction q (D.rowLen 0-1) *
      ∏ c ∈ internalCells D, (1-cellParameterWeight c) := by
  intro D
  have h0 : (0,0) ∈ D.cells := (diagramOrigin_mem_iff D).mpr
    (by rw [show D.card = n from YoungDiagram.card_ofPartition μ]; exact hn)
  have he : 0 < D.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp h0
  change (∏ c ∈ D.cells.erase (0,0), (1-cellParameterWeight c)) = _
  rw [product_initial_erase]
  congr 1
  simp only [cellParameterWeight, pow_zero, mul_one, geometricCompleteDenominator]
  symm
  refine prod_bij (fun i _ => i+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have := mem_range.mp hi
    exact mem_erase.mpr ⟨Nat.succ_ne_zero _, mem_range.mpr (by omega)⟩
  · intro i _ j _ h
    exact Nat.add_right_cancel h
  intro i hi
  obtain ⟨h,hi⟩ := mem_erase.mp hi
  have := mem_range.mp hi
  exact ⟨i-1, mem_range.mpr (by omega), Nat.sub_add_cancel (by omega)⟩

end LeanSF.HKOYEPositivity.Hook
