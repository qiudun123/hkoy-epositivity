module

public import Papers.HKOYEPositivity.PartitionLists
public import Papers.HKOYEPositivity.CertificateRows
public import Papers.HKOYEPositivity.Cells
public import SymmetricFunctions.Core.MacdonaldEvaluation

/-! # From list shapes to the actual parameter field and hook product -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate

open CoefficientField SymmetricFunction

theorem rowLens_count (D : YoungDiagram) (j : ℕ) :
    (D.rowLens.countP fun x => j < x) = D.colLen j := by
  simpa only [residualHeights, YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose,
    Nat.zero_add, Nat.sub_zero, YoungDiagram.rowLens] using residualHeights_taller D.transpose 0 j

theorem rowLens_head (D : YoungDiagram) : D.rowLens.headD 0 = D.rowLen 0 := by
  by_cases h : 0 < D.colLen 0
  · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [YoungDiagram.rowLens, hs, List.range_succ_eq_map]
    rfl
  · have he : D.rowLen 0 = 0 := by
      by_contra hf
      exact h (YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hf)))
    simp [YoungDiagram.rowLens, Nat.eq_zero_of_not_pos h, he]

theorem transposeShape_rows {n : ℕ} (μ : Nat.Partition n) :
    transposeShape (partitionRows μ) = partitionRows μ.conjugate := by
  rw [transposeShape, partitionRows, partitionRows, Nat.Partition.conjugate,
    YoungDiagram.ofPartition_toPartition, rowLens_head]
  conv_rhs => rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose]
  exact List.map_congr_left fun j _ => by rw [rowLens_count, YoungDiagram.rowLen_transpose]

theorem prefix_eq {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    ((partitionRows μ).take k).sum = partitionRowPrefix μ k := by
  rw [partitionRows, YoungDiagram.rowLens, ← List.map_take, List.take_range, ← partitionLength]
  by_cases hk : k ≤ partitionLength μ
  · rw [min_eq_left hk, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rfl
  · rw [min_eq_right (le_of_not_ge hk), ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range, partitionRowPrefix_stable μ (le_of_not_ge hk)]
    exact partitionRowPrefix_at_length μ

theorem dominance_eq {n : ℕ} (μ ν : Nat.Partition n) :
    Dominates (partitionRows μ) (partitionRows ν) ↔ partitionDominanceLE ν μ := by
  simp only [Dominates, prefix_eq, partitionDominanceLE]

theorem rowLens_zipIdx (D : YoungDiagram) :
    D.rowLens.zipIdx = (List.range (D.colLen 0)).map fun i => (D.rowLen i, i) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_zipIdx, List.getElem_map, List.getElem_range, Nat.zero_add,
      YoungDiagram.get_rowLens]

/-- Embed a bivariate integer polynomial by evaluating its two variables
at the independent parameters q and t. -/
noncomputable def realize : Poly →+* RationalFunction :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom RationalFunction) q) t

theorem realize_constant (a : ℤ) : realize (constant a) = (a : RationalFunction) := by
  simp [realize, constant]

theorem realize_q (i : ℕ) : realize (Polynomial.C (Polynomial.X ^ i)) = q ^ i := by
  rw [map_pow, map_pow]
  simp [realize]

theorem realize_t : realize Polynomial.X = t := by simp [realize]

theorem realize_exchange (p : Poly) : realize (exchange p) = parameterSwap (realize p) := by
  have h : realize.comp exchange = parameterSwap.toRingEquiv.toRingHom.comp realize := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact Subsingleton.elim _ _
      · simp [realize, exchange]
    · simp [realize, exchange]
  exact DFunLike.congr_fun h p

theorem realize_powerFactors {n : ℕ} (ρ : Nat.Partition n) :
    realize (powerFactors (partitionRows ρ)) = (ρ.parts.map fun i => 1 - q ^ i).prod := by
  rw [powerFactors, map_list_prod, List.map_map, ← partitionRow_multiset ρ, partitionRow_ofFn,
    Multiset.map_coe, Multiset.prod_coe]
  simp only [partitionRows, Function.comp_def, map_sub, map_one, realize_q]

/-- The listed pairs of exponents are exactly the arm and inclusive leg
of the cells in the original diagram. -/
theorem realize_hooks {n : ℕ} (μ : Nat.Partition n) :
    realize (hooks (partitionRows μ)) = macdonaldC μ := by
  let D := YoungDiagram.ofPartition μ
  have h : (partitionRows μ) = D.rowLens := rfl
  rw [hooks, hookExponents, h, rowLens_zipIdx, map_list_prod, List.map_map,
    List.map_flatMap, List.flatMap, List.prod_flatten, List.map_map, List.map_map,
    macdonaldC, prod_diagram_rows D _ le_rfl, ← List.toFinset_range, List.prod_toFinset _ List.nodup_range]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply, List.map_map, rowLens_count]
  rw [← List.toFinset_range, List.prod_toFinset _ List.nodup_range]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  have hcell : (i,j) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (List.mem_range.mp hj)
  have hc : i < D.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hcell
  have hq : realize (Polynomial.C Polynomial.X) = q := by simp [realize]
  simp only [Function.comp_apply, map_sub, map_one, map_mul, hq, map_pow,
    realize_t, diagramArm, diagramLeg]
  change 1 - q ^ (D.rowLen i - j - 1) * t ^ (D.colLen j - i) =
    1 - q ^ (D.rowLen i - j - 1) * t ^ (D.colLen j - i - 1 + 1)
  rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt hc)]

end LeanSF.HKOYEPositivity.Certificate
