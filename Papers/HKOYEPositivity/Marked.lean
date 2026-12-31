module

public import Papers.HKOYEPositivity.CellWeights
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Marked paths and the coefficients in degree j

Marks are indexed by unused cells. Their offsets record how far the
chosen value lies above the arm of the cell. No choice of a label is
needed at a used cell or outside the diagram.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open Finset FiniteGeometric

/-- All possible offsets for one path, one for each unused cell. -/
abbrev Marks (D : YoungDiagram) (k : ℕ) (es : List Exit) :=
  (u : ↥(unused D es)) → Fin (k * cellHeight D u.val - cellArm D u.val)

/-- Convert an offset to the actual label of the cell. -/
def markLabel {D : YoungDiagram} {k : ℕ} {es : List Exit} (c : Marks D k es)
    (u : ↥(unused D es)) : ℕ := cellArm D u.val + (c u).val

theorem markLabel_bounds {D : YoungDiagram} {k : ℕ} {es : List Exit} (c : Marks D k es)
    (u : ↥(unused D es)) :
    cellArm D u.val ≤ markLabel c u ∧ markLabel c u < k * cellHeight D u.val := by
  have := (c u).isLt
  unfold markLabel
  omega

/-- Offsets encode exactly the labelings with a(u) ≤ c(u) < kL(u). -/
def marksEquiv (D : YoungDiagram) (k : ℕ) (es : List Exit) :
    Marks D k es ≃ {f : ↥(unused D es) → ℕ //
      ∀ u, cellArm D u.val ≤ f u ∧ f u < k * cellHeight D u.val} where
  toFun c := ⟨markLabel c, markLabel_bounds c⟩
  invFun f u := ⟨f.val u - cellArm D u.val, by have := f.property u; omega⟩
  left_inv c := by
    funext u
    apply Fin.ext
    exact Nat.add_sub_cancel_left _ _
  right_inv f := by
    apply Subtype.ext
    funext u
    exact Nat.add_sub_of_le (f.property u).1

/-- The two summands in the weight correspond to steps and unused cells. -/
def markWeight {D : YoungDiagram} {k : ℕ} {es : List Exit} (c : Marks D k es) : ℕ :=
  (es.map (exitExponent k)).sum + ∑ u, markLabel c u

theorem pathWeight_power {R : Type*} [CommSemiring R] (q : R) (k : ℕ) (es : List Exit) :
    pathWeight (fun e => q ^ exitExponent k e) es = q ^ (es.map (exitExponent k)).sum := by
  induction es with
  | nil => simp [pathWeight]
  | cons e es ih =>
    simp only [pathWeight, List.map_cons, List.prod_cons, List.sum_cons, pow_add] at ih ⊢
    rw [ih]

/-- Expansion of the unused factors as independent choices of labels. -/
theorem positiveHook_marks {R : Type*} [CommSemiring R] (q : R) (D : YoungDiagram)
    (k : ℕ) (es : List Exit) :
    ∏ u ∈ unused D es, positiveHook q k D u =
      ∑ c : Marks D k es, q ^ (∑ u, markLabel c u) := by
  let f := fun (u : ↥(unused D es)) (a : Fin (k * cellHeight D u.val - cellArm D u.val)) =>
    q ^ (cellArm D u.val + a.val)
  rw [← prod_coe_sort]
  calc
    _ = ∏ u, ∑ a, f u a := by
      refine prod_congr rfl ?_
      intro u _
      rw [positiveHook, qInteger, Finset.sum_range, Finset.mul_sum]
      exact sum_congr rfl fun a _ => (pow_add _ _ _).symm
    _ = _ := by
      rw [Fintype.prod_sum f]
      exact sum_congr rfl fun _ _ => Finset.prod_pow_eq_pow_sum _ _ _

theorem positivePathTerm_marks {R : Type*} [CommSemiring R] (q : R) (D : YoungDiagram)
    (k : ℕ) (es : List Exit) :
    positivePathTerm q k D es = ∑ c : Marks D k es, q ^ markWeight c := by
  rw [positivePathTerm, positiveHook_marks, pathWeight_power, mul_comm, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => (pow_add _ _ _).symm

theorem marks_card (D : YoungDiagram) (k : ℕ) (es : List Exit) :
    Fintype.card (Marks D k es) =
      ∏ u ∈ unused D es, (k * cellHeight D u - cellArm D u) := by
  unfold Marks
  rw [Fintype.card_pi, ← prod_coe_sort (unused D es)]
  simp only [Fintype.card_fin]

open scoped Classical

/-- The initial word and the successful path, together with their marks. -/
abbrev MarkedPath {α : Type*} (D : YoungDiagram) (k : ℕ)
    (toRow : α → ℕ → ℕ) (orbit : List α) :=
  Σ p : ↥(orbitPaths D toRow orbit).toFinset, Marks D k p.val.2

theorem positivePathSum_marks {R α : Type*} [CommSemiring R] (q : R) (D : YoungDiagram)
    (k : ℕ) (toRow : α → ℕ → ℕ) {orbit : List α} (ho : orbit.Nodup) :
    positivePathSum q k D toRow orbit =
      ∑ p : MarkedPath D k toRow orbit, q ^ markWeight p.2 := by
  rw [positivePathSum, ← List.sum_toFinset _ (orbitPaths_nodup D toRow ho),
    ← Finset.sum_coe_sort, Fintype.sum_sigma]
  exact sum_congr rfl fun _ _ => positivePathTerm_marks _ _ _ _

/-- The coefficient of the natural polynomial counts exactly the marked
paths of weight j, also when there are no such paths. -/
theorem marked_coeff {α : Type*} (D : YoungDiagram) (k : ℕ)
    (toRow : α → ℕ → ℕ) {orbit : List α} (ho : orbit.Nodup) (j : ℕ) :
    (positivePathSum (Polynomial.X : Polynomial ℕ) k D toRow orbit).coeff j =
      Fintype.card {p : MarkedPath D k toRow orbit // markWeight p.2 = j} := by
  rw [positivePathSum_marks _ _ _ _ ho, Polynomial.finsetSum_coeff, Fintype.card_subtype]
  simp only [Polynomial.coeff_X_pow, eq_comm (a := j), Finset.sum_boole, Nat.cast_id]

/-- At q=1, every marking contributes one. -/
theorem marked_total {α : Type*} (D : YoungDiagram) (k : ℕ)
    (toRow : α → ℕ → ℕ) {orbit : List α} (ho : orbit.Nodup) :
    positivePathSum (1 : ℕ) k D toRow orbit = Fintype.card (MarkedPath D k toRow orbit) := by
  rw [positivePathSum_marks _ _ _ _ ho]
  simp

/-- The product of the numbers of allowed marks also counts all labelings. -/
theorem marked_card {α : Type*} (D : YoungDiagram) (k : ℕ)
    (toRow : α → ℕ → ℕ) {orbit : List α} (ho : orbit.Nodup) :
    Fintype.card (MarkedPath D k toRow orbit) = ((orbitPaths D toRow orbit).map
      (fun p => ∏ u ∈ unused D p.2, (k * cellHeight D u - cellArm D u))).sum := by
  rw [← List.sum_toFinset _ (orbitPaths_nodup D toRow ho),
    ← Finset.sum_coe_sort (orbitPaths D toRow orbit).toFinset, Fintype.card_sigma]
  exact sum_congr rfl fun _ _ => marks_card _ _ _

/-- The polynomial at one is the unweighted cardinality. -/
theorem marked_eval_one {α : Type*} (D : YoungDiagram) (k : ℕ)
    (toRow : α → ℕ → ℕ) {orbit : List α} (ho : orbit.Nodup) :
    (positivePathSum (Polynomial.X : Polynomial ℕ) k D toRow orbit).eval 1 =
      Fintype.card (MarkedPath D k toRow orbit) := by
  rw [← marked_total D k toRow ho, ← Polynomial.coe_evalRingHom, map_positivePathSum]
  simp

end LeanSF.HKOYEPositivity
