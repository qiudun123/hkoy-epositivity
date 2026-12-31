module

public import SymmetricFunctions.MacdonaldCornerCoordinates

import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Hook products around a rectangular corner -/

@[expose] public section

namespace LeanSF

open CoefficientField

variable {n m p r w : ℕ} {μ ν : Nat.Partition n} {u x : Nat.Partition m} {v y : Nat.Partition p}

/-- A rectangular cut contributes its own hook factors. The two remaining
diagrams retain all their original arms and legs. -/
theorem PartitionCorner.hooks {A : Type*} [CommMonoid A] (F : ℕ → ℕ → A)
    (h : PartitionCorner r w μ u v) :
    let D := YoungDiagram.ofPartition μ
    let U := YoungDiagram.ofPartition u
    let V := YoungDiagram.ofPartition v
    ∏ c ∈ D.cells, F (diagramArm D c) (diagramLeg D c) =
      (∏ c ∈ U.cells, F (diagramArm U c) (diagramLeg U c)) *
      (∏ c ∈ V.cells, F (diagramArm V c) (diagramLeg V c)) *
      ∏ i ∈ Finset.range r, ∏ j ∈ Finset.range w, F (diagramArm D (i,j)) (diagramLeg D (i,j)) := by
  intro D U V
  have hD : D.colLen 0 ≤ r + V.colLen 0 := by
    by_contra! hl
    have hn : 0 < D.rowLen (r + V.colLen 0) :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hl)
    have he : D.rowLen (r + V.colLen 0) = partitionPaddedRow v (partitionLength v) := h.2.2.2 _
    rw [he, partitionPaddedRow_eq_zero v le_rfl] at hn
    omega
  have hu (i : ℕ) (hi : i < r) : D.rowLen i = w + U.rowLen i := h.2.2.1 i hi
  have hv (i : ℕ) : D.rowLen (r+i) = V.rowLen i := h.2.2.2 i
  have ht (j : ℕ) : D.colLen (w+j) = U.colLen j := h.right j
  have hb (j : ℕ) (hj : j < w) : D.colLen j = r + V.colLen j := h.left j hj
  rw [prod_diagram_rows D _ hD, prod_diagram_rows U r h.1,
    prod_diagram_rows V _ le_rfl, Finset.prod_range_add, mul_comm _ (∏ _ ∈ Finset.range r, _),
    ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [hu i (Finset.mem_range.mp hi), Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp only [diagramArm, diagramLeg, hu i (Finset.mem_range.mp hi), ht, Nat.add_sub_add_left]
  · apply Finset.prod_congr rfl
    intro i _
    rw [hv]
    apply Finset.prod_congr rfl
    intro j hj
    have hle : V.rowLen i ≤ w := (partitionPaddedRow_antitone v (Nat.zero_le i)).trans h.2.1
    simp only [diagramArm, diagramLeg, hv, hb j ((Finset.mem_range.mp hj).trans_le hle),
      Nat.add_sub_add_left]

namespace CoefficientField

open SymmetricFunction

/-- Integral Macdonald–Schur coefficients factor at a common rectangular
corner, with an additional ordinary hook factor for every cell of the rectangle. -/
theorem macdonaldJ_corner_schur (h : PartitionCorner r w μ u v) (h' : PartitionCorner r w ν x y) :
    let D := YoungDiagram.ofPartition μ
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) =
      hallForm RationalFunction (macdonaldJ u) (schur RationalFunction x) *
      hallForm RationalFunction (macdonaldJ v) (schur RationalFunction y) *
      ∏ i ∈ Finset.range r, ∏ j ∈ Finset.range w,
        (1 - q ^ diagramArm D (i,j) * t ^ (diagramLeg D (i,j)+1)) := by
  intro D
  simp only [macdonaldJ, map_smul, LinearMap.smul_apply, smul_eq_mul, macdonaldP_corner_schur h h']
  have he := h.hooks (fun a l => 1 - q^a * t^(l+1))
  unfold macdonaldC
  rw [he]
  ring

end CoefficientField

end LeanSF
