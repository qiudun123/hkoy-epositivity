module

public import Papers.HKOYEPositivity.OrbitWords
public import Papers.HKOYEPositivity.PathAggregate

/-! Supplementary path count from an earlier draft. Positive extended-real sums are converted
back to finite natural sums over the padded words. Then conjugation enumerates
the bottom rows of all diagrams, with no labels or multiplicities discarded. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open scoped ENNReal
open Finset

/-- The full paths of a pair of partitions, including the top words. -/
def pairPaths {n : ℕ} (μ ν : Nat.Partition n) : List (List ℕ × List Exit) :=
  let D := YoungDiagram.ofPartition μ
  orbitPaths D wordRow (orbitWords (D.rowLen 0) ν)

theorem pairPaths_nodup {n : ℕ} (μ ν : Nat.Partition n) : (pairPaths μ ν).Nodup :=
  orbitPaths_nodup _ _ (orbitWords_nodup _ _)

theorem mem_pairPaths {n : ℕ} {μ ν : Nat.Partition n} {w : List ℕ} {es : List Exit} :
    (w, es) ∈ pairPaths μ ν ↔
      w ∈ orbitWords ((YoungDiagram.ofPartition μ).rowLen 0) ν ∧
      Path (initialColumns (YoungDiagram.ofPartition μ) (wordRow w)) es :=
  mem_orbitPaths

namespace PathCount

/-- If the function vanishes above the indicated top weight, truncate all
infinite sums to the corresponding finite box of words. -/
theorem finite_rows (B : List ℕ) (N : ℕ) (F : Columns → ℝ≥0∞)
    (hp : ∀ b ∈ B, 0 < b)
    (hz : ∀ W, W.map Prod.snd = B → N < topWeight W → F W = 0) :
    rows 0 B F = ((wordBox N B.length).map (fun w => F (w.zip B))).sum := by
  induction B generalizing N F with
  | nil => simp [rows, wordBox]
  | cons b B ih =>
    have hb := hp b List.mem_cons_self
    have hfill (x : ℕ) : fill 0 b x = (x,b) := by simp [fill, hb.ne']
    have hzero (x : ℕ) (hx : x ∉ Finset.range (N + 1)) :
        rows 0 B (fun W => F (fill 0 b x :: W)) = 0 := by
      refine Eq.trans ?_ (rows_zero 0 B)
      apply rows_congr
      intro W hw _
      apply hz
      · exact congrArg (b :: ·) hw
      · rw [Finset.mem_range] at hx
        rw [hfill]
        simp only [topWeight, List.map_cons, List.sum_cons]
        omega
    rw [rows, tsum_eq_sum hzero, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range,
      List.length_cons, wordBox, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, List.map_map, Function.comp_def, List.zip_cons_cons, hfill]
    apply ih
    · exact fun a ha => hp _ (List.mem_cons_of_mem _ ha)
    · intro W hw he
      apply hz
      · exact congrArg (b :: ·) hw
      · simp only [topWeight, List.map_cons, List.sum_cons] at he ⊢
        omega

theorem box_total (n : ℕ) (B : List ℕ) (hp : ∀ b ∈ B, 0 < b) (hs : B.sum = n) :
    ((wordBox n B.length).map (fun w => total (w.zip B))).sum = compressed n B := by
  have hb : ∀ b ∈ B, 0 < b ∧ b ≤ n :=
    fun b he => ⟨hp b he, (List.le_sum_of_mem he).trans_eq hs⟩
  have hm := mass_compressed n B hb
  unfold mass at hm
  rw [finite_rows _ n _ hp] at hm
  · apply Nat.cast_injective (R := ℝ≥0∞)
    rw [Nat.cast_list_sum, List.map_map]
    exact hm
  · intro W hw h
    have hu : ¬ Balanced W := by
      intro he
      rw [Balanced, bottomWeight, hw, hs] at he
      exact h.ne' he
    rw [total_unbalanced hu, Nat.cast_zero]

theorem conjugate_rows {n : ℕ} (μ : Nat.Partition n) :
    partitionRows μ.conjugate = (YoungDiagram.ofPartition μ).transpose.rowLens := by
  rw [partitionRows, Nat.Partition.conjugate, YoungDiagram.ofPartition_toPartition]

theorem pairPaths_length {n : ℕ} (μ ν : Nat.Partition n) :
    (pairPaths μ ν).length =
      ((orbitWords (partitionRows μ.conjugate).length ν).map
        (fun w => total (w.zip (partitionRows μ.conjugate)))).sum := by
  rw [conjugate_rows, YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]
  simp only [pairPaths, orbitPaths, List.length_flatMap, List.length_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  rw [← total_eq_diagramPaths, initialColumns_zip (mem_orbitWords.mp hw).1]

theorem orbit_sum {n s : ℕ} (ν : Nat.Partition n) (f : List ℕ → ℕ) :
    ((orbitWords s ν).map f).sum =
      ∑ w ∈ (wordBox n s).toFinset,
        if w.sum = n ∧ (w : Multiset ℕ).filter (· ≠ 0) = ν.parts then f w else 0 := by
  rw [List.sum_toFinset _ (wordBox_nodup _ _), List.sum_map_ite]
  simp [orbitWords]

theorem unique_shape {n : ℕ} (w : List ℕ) (hw : w.sum = n) (a : ℕ) :
    (∑ ν : Nat.Partition n,
      if w.sum = n ∧ (w : Multiset ℕ).filter (· ≠ 0) = ν.parts then a else 0) = a := by
  let ν₀ := Nat.Partition.ofSums n (w : Multiset ℕ) (by rw [Multiset.sum_coe, hw])
  have hp : (w : Multiset ℕ).filter (· ≠ 0) = ν₀.parts := rfl
  rw [Finset.sum_eq_single_of_mem ν₀ (Finset.mem_univ _), ite_eq_left ⟨hw,hp⟩]
  intro ν _ hn
  exact ite_eq_right fun h => hn (Nat.Partition.ext (h.2.symm.trans hp))

theorem pairPaths_sum {n : ℕ} (μ : Nat.Partition n) :
    (∑ ν : Nat.Partition n, (pairPaths μ ν).length) = compressed n (partitionRows μ.conjugate) := by
  have hB := mem_partitionLists.mp (partitionRows_mem μ.conjugate)
  rw [← box_total _ _ hB.2.1 hB.1, ← List.sum_toFinset _ (wordBox_nodup _ _)]
  simp_rw [pairPaths_length, orbit_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases he : w.sum = n
  · exact unique_shape w he _
  · have hl := (mem_wordBox.mp (List.mem_toFinset.mp hw)).1
    have hne : ¬ Balanced (w.zip (partitionRows μ.conjugate)) := by
      rw [Balanced, topWeight, bottomWeight, List.map_fst_zip hl.le, List.map_snd_zip hl.ge, hB.1]
      exact he
    simp [he, total_unbalanced hne]

theorem total_paths_eq (n : ℕ) :
    (∑ μ : Nat.Partition n, ∑ ν : Nat.Partition n, (pairPaths μ ν).length) =
      ((partitionLists n).map (compressed n)).sum := by
  simp_rw [pairPaths_sum]
  rw [← sum_partitionLists]
  exact Equiv.sum_comp (Function.Involutive.toPerm Nat.Partition.conjugate Nat.Partition.conjugate_conjugate)
    (fun μ => compressed n (partitionRows μ))

/-- Exact sum over all pairs of partitions of nine in the earlier draft. -/
theorem nine :
    (∑ μ : Nat.Partition 9, ∑ ν : Nat.Partition 9, (pairPaths μ ν).length) = 6773684 := by
  rw [total_paths_eq]
  decide +kernel

/-- All small-degree totals include the one empty path in degree zero. -/
theorem through_nine :
    (List.range 10).map (fun n =>
      ∑ μ : Nat.Partition n, ∑ ν : Nat.Partition n, (pairPaths μ ν).length) =
      [1, 1, 4, 18, 108, 742, 6085, 56133, 586462, 6773684] := by
  simp_rw [total_paths_eq]
  decide +kernel

end PathCount

end LeanSF.HKOYEPositivity
