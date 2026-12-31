module

public import SymmetricFunctions.MacdonaldFullColumn
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Equal first rows of ordinary and integral Macdonald–Schur labels

After applying the fundamental involution, the pairing with ordinary P
depends only on a finite alphabet whose size is the width of the label.
The basis with interchanged parameters is dual to these functionals.
In that basis the column rule gives the first-row rule, even when the
alphabet is smaller than the total degree.
-/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

variable {n : ℕ}

/-- Pairing with the involuted P depends only on the specialization to
any alphabet with at least as many letters as columns of the label. -/
theorem hallForm_omega_macdonaldP_congr (N : ℕ) (μ : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ N) (f g : Symmetric)
    (h : (specialize RationalFunction N f).val = (specialize RationalFunction N g).val) :
    hallForm RationalFunction (omega RationalFunction (macdonaldP μ)) f =
      hallForm RationalFunction (omega RationalFunction (macdonaldP μ)) g := by
  have he := congrArg (fun x : homogeneousSubmodule RationalFunction n => x.val)
    ((schurBasis RationalFunction n).sum_repr (homogeneousMacdonaldP μ))
  simp only [Submodule.coe_sum, Submodule.coe_smul, schurBasis_coe] at he
  change _ = macdonaldP μ at he
  rw [← he, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hv : (schurBasis RationalFunction n).repr (homogeneousMacdonaldP μ) ν = 0
  · rw [hv, zero_smul]
    simp
  have hd := (monomial_schur_lower_iff μ _).mp (macdonaldP_dominance μ) ν hv
  have hl := (partitionDominanceLE_length _ _ (partitionDominanceLE_conjugate hd)).trans hμ
  rw [map_smul, omega_schur, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    hallForm_schur_eq_alternant_coefficient _ _ N hl,
    hallForm_schur_eq_alternant_coefficient _ _ N hl, h]

/-- Exchanging the two parameters preserves the factorization of a full column. -/
theorem finiteSwappedP_fullColumn (N : ℕ) (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    finiteSwappedP N (partitionColumnShift N μ hμ) =
      (∏ j : Fin N, MvPolynomial.X j) * finiteSwappedP N μ := by
  rw [finiteSwappedP_eq_map, finiteSwappedP_eq_map, finiteMacdonaldP_fullColumn,
    map_mul, map_prod]
  simp only [MvPolynomial.map_X]

/-- The swapped basis pairs with ωP by the Kronecker delta at the conjugate label. -/
theorem hallForm_omega_macdonaldP_swapped (μ ν : Nat.Partition n) :
    hallForm RationalFunction (omega RationalFunction (macdonaldP μ))
      (homogeneousSwappedP ν).val = if μ.conjugate = ν then 1 else 0 := by
  have he := hallForm_omega_macdonaldP_swap μ ν.conjugate
  rw [Nat.Partition.conjugate_conjugate] at he
  have hi : μ = ν.conjugate ↔ μ.conjugate = ν := by
    constructor <;> intro h <;> simpa only [Nat.Partition.conjugate_conjugate]
      using congrArg Nat.Partition.conjugate h
  simp only [hi] at he
  exact he

/-- On the swapped P basis, adding a first row to the label of the dual
functional is cancelled by multiplying its input by the top elementary function. -/
theorem hallForm_omega_macdonaldP_firstRow_swapped (N : ℕ) (μ ν : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ N) :
    hallForm RationalFunction (omega RationalFunction (macdonaldP (partitionFirstRowInsert N μ hμ)))
        ((homogeneousSwappedP ν).val * elementary RationalFunction N) =
      hallForm RationalFunction (omega RationalFunction (macdonaldP μ)) (homogeneousSwappedP ν).val := by
  have h := (partitionFirstRowInsert_conjugate_length N μ hμ).le
  have hs : (specialize RationalFunction N
      ((homogeneousSwappedP ν).val * elementary RationalFunction N)).val =
      (∏ j : Fin N, MvPolynomial.X j) * finiteSwappedP N ν := by
    rw [map_mul]
    change finiteSwappedP N ν * (specialize RationalFunction N (elementary RationalFunction N)).val = _
    rw [specialize_elementary_top, mul_comm]
  by_cases hv : partitionLength ν ≤ N
  · rw [hallForm_omega_macdonaldP_congr N _ h _
        (homogeneousSwappedP (partitionColumnShift N ν hv)).val
          (hs.trans (finiteSwappedP_fullColumn N ν hv).symm),
      hallForm_omega_macdonaldP_swapped, hallForm_omega_macdonaldP_swapped,
      partitionFirstRowInsert_conjugate]
    by_cases he : μ.conjugate = ν
    · subst ν
      simp
    rw [ite_eq_right he, ite_eq_right]
    exact fun h => he (partitionColumnShift_injective N _ _ hμ hv h)
  · rw [finiteSwappedP_zero_of_length N ν (lt_of_not_ge hv), mul_zero] at hs
    have hz : (specialize RationalFunction N (0 : Symmetric)).val = 0 := by simp
    rw [hallForm_omega_macdonaldP_congr N _ h _ 0 (hs.trans hz.symm),
      map_zero, hallForm_omega_macdonaldP_swapped, ite_eq_right]
    exact fun he => hv (he ▸ hμ)

/-- A first row on the dual functional cancels a full column on the argument. -/
theorem hallForm_omega_macdonaldP_firstRow (N : ℕ) (μ : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ N) (f : homogeneousSubmodule RationalFunction n) :
    hallForm RationalFunction (omega RationalFunction (macdonaldP (partitionFirstRowInsert N μ hμ)))
        (f.val * elementary RationalFunction N) =
      hallForm RationalFunction (omega RationalFunction (macdonaldP μ)) f.val := by
  rw [homogeneousSwappedP_expansion f]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_mul, smul_mul_assoc,
    map_sum, map_smul, hallForm_omega_macdonaldP_firstRow_swapped]

/-- Adding the same first row to the P and Schur labels preserves the coefficient. -/
theorem macdonaldP_fullRow_schur (N : ℕ) (μ ν : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ N) (hν : partitionLength ν.conjugate ≤ N) :
    hallForm RationalFunction (macdonaldP (partitionFirstRowInsert N μ hμ))
      (schur RationalFunction (partitionFirstRowInsert N ν hν)) =
    hallForm RationalFunction (macdonaldP μ) (schur RationalFunction ν) := by
  have hs : (specialize RationalFunction N (schur RationalFunction
      (partitionColumnShift N ν.conjugate hν))).val =
      (specialize RationalFunction N
        (schur RationalFunction ν.conjugate * elementary RationalFunction N)).val := by
    rw [specialize_schur, finiteSchur_fullColumn, map_mul]
    change _ = (specialize RationalFunction N (schur RationalFunction ν.conjugate)).val *
      (specialize RationalFunction N (elementary RationalFunction N)).val
    rw [specialize_schur, specialize_elementary_top, mul_comm]
  rw [← hallForm_omega_omega, omega_schur, partitionFirstRowInsert_conjugate,
    hallForm_omega_macdonaldP_congr N _ (partitionFirstRowInsert_conjugate_length N μ hμ).le _ _ hs,
    ← hallForm_omega_omega _ (macdonaldP μ), omega_schur]
  exact hallForm_omega_macdonaldP_firstRow N μ hμ (homogeneousSchur RationalFunction ν.conjugate)

/-- Express the integral normalization by arms and legs of the conjugate shape. -/
theorem macdonaldC_conjugate_cells (μ : Nat.Partition n) :
    macdonaldC μ =
      let D := YoungDiagram.ofPartition μ.conjugate
      ∏ u ∈ D.cells, (1 - q ^ diagramLeg D u * t ^ (diagramArm D u + 1)) := by
  rw [macdonaldC, partitionDiagram_conjugate]
  refine Finset.prod_equiv (Equiv.prodComm _ _) ?_ ?_
  · intro a
    change a ∈ YoungDiagram.ofPartition μ ↔ a.swap ∈ (YoungDiagram.ofPartition μ).transpose
    rw [YoungDiagram.mem_transpose, Prod.swap_swap]
  intro a _
  simp only [Equiv.prodComm_apply, diagramArm, diagramLeg, Prod.fst_swap, Prod.snd_swap,
    YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose]

/-- The new first row supplies the missing factors in the integral normalization. -/
theorem macdonaldC_fullRow (N : ℕ) (μ : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ N) :
    macdonaldC (partitionFirstRowInsert N μ hμ) =
      (∏ j ∈ Finset.range N, (1 - q ^ (N-j-1) * t ^ (partitionPaddedRow μ.conjugate j + 1))) *
        macdonaldC μ := by
  rw [macdonaldC_conjugate_cells, partitionFirstRowInsert_conjugate, macdonaldC_conjugate_cells]
  exact partitionColumnShift_arm_leg_product
    (fun a l => 1 - q ^ l * t ^ (a+1)) N μ.conjugate hμ

/-- The integral-form Schur coordinate gains precisely the factors attached
to the new first row. Both empty labels and an empty row are allowed. -/
theorem macdonaldJ_fullRow_schur (N : ℕ) (μ ν : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ N) (hν : partitionLength ν.conjugate ≤ N) :
    hallForm RationalFunction (macdonaldJ (partitionFirstRowInsert N μ hμ))
      (schur RationalFunction (partitionFirstRowInsert N ν hν)) =
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) *
      ∏ j ∈ Finset.range N, (1 - q ^ (N-j-1) * t ^ (partitionPaddedRow μ.conjugate j + 1)) := by
  rw [macdonaldJ, macdonaldJ, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_smul, LinearMap.smul_apply, smul_eq_mul, macdonaldC_fullRow,
    macdonaldP_fullRow_schur, mul_assoc, mul_comm]

end LeanSF.CoefficientField
