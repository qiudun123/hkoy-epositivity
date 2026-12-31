module

public import Papers.HKOYEPositivity.CellWeights
import Mathlib.Tactic.Ring

/-! # Jack weights in the path formula

Multiplication by k once per cell gives the signed, unsorted expression
at a = -1/k. The factors on unused cells use subtraction in the ambient
ring, so this calculation does not presume a gap bound on the partition.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open Finset

/-- The term in the unrestricted Jack formula of Remark 5.7. -/
def jackPathTerm {R : Type*} [CommRing R] (a : R) (D : YoungDiagram) (es : List Exit) : R :=
  (-a)^es.length * ∏ u ∈ unused D es, (a * (cellArm D u : R) + (cellHeight D u : R))

/-- Sum of all Jack terms, keeping the initial words as labels. -/
def jackPathSum {R α : Type*} [CommRing R] (a : R) (D : YoungDiagram)
    (toRow : α → ℕ → ℕ) (orbit : List α) : R :=
  ((orbitPaths D toRow orbit).map (fun p => jackPathTerm a D p.2)).sum

theorem Trace.used_card {b : Bool} {m : ℕ} {W : Columns} {es : List Exit}
    (p : Trace b m W es) : (used es).card = es.length := by
  rw [used, List.toFinset_card_of_nodup p.nodup, List.length_map]

theorem Trace.unused_add_length {D : YoungDiagram} {b : Bool} {m : ℕ}
    {W : Columns} {es : List Exit} (p : Trace b m W es) (s : Profile D m W) :
    (unused D es).card + es.length = D.card := by
  rw [← p.used_card]
  exact Finset.card_sdiff_add_card_eq_card (p.subset_cells s)

/-- In the unsorted formula the quantity kL-a is a ring difference. -/
theorem Trace.scale_jack {R : Type*} [CommRing R] (k a : R) (ha : k * a = -1)
    {D : YoungDiagram} {b : Bool} {m : ℕ} {W : Columns} {es : List Exit}
    (p : Trace b m W es) (s : Profile D m W) :
    k ^ D.card * jackPathTerm a D es =
      ∏ u ∈ unused D es, (k * (cellHeight D u : R) - (cellArm D u : R)) := by
  have hone : k * -a = 1 := by rw [mul_neg, ha, neg_neg]
  rw [jackPathTerm, ← p.unused_add_length s, pow_add, mul_assoc, ← mul_assoc (k ^ es.length),
    ← mul_pow, hone, one_pow, one_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro u _
  rw [mul_add, ← mul_assoc, ha, neg_one_mul, add_comm, sub_eq_add_neg]

theorem scale_jackPathSum {R α : Type*} [CommRing R] (k a : R) (ha : k * a = -1)
    (D : YoungDiagram) (toRow : α → ℕ → ℕ) (orbit : List α) :
    k ^ D.card * jackPathSum a D toRow orbit =
      ((orbitPaths D toRow orbit).map
        (fun p => ∏ u ∈ unused D p.2, (k * (cellHeight D u : R) - (cellArm D u : R)))).sum := by
  rw [jackPathSum, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨w, es⟩ h
  exact Trace.scale_jack k a ha (mem_orbitPaths.mp h).2 (initialColumns_profile D (toRow w))

end LeanSF.HKOYEPositivity
