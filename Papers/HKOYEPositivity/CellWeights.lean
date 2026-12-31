module

public import Papers.HKOYEPositivity.Enumeration
public import Papers.HKOYEPositivity.SortedRows
public import Papers.HKOYEPositivity.BlockExpansion
import Mathlib.Tactic.Ring

/-! # The cell weights in the independent and negative specializations

Products over steps are indexed by the chronological list. Products over
the other cells use the complement of the image of this list in the diagram.
Distinctness is essential when clearing the factors in the denominator.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open Finset FiniteGeometric

/-- The arm excludes the cell itself. -/
def cellArm (D : YoungDiagram) (u : ℕ × ℕ) : ℕ := D.rowLen u.1 - u.2 - 1

/-- The inclusive leg L includes the cell itself. -/
def cellHeight (D : YoungDiagram) (u : ℕ × ℕ) : ℕ := D.colLen u.2 - u.1

theorem cellHeight_pos {D : YoungDiagram} {u : ℕ × ℕ} (hu : u ∈ D) : 0 < cellHeight D u :=
  Nat.sub_pos_of_lt (YoungDiagram.mem_iff_lt_colLen.mp hu)

/-- N uses the one-based row index in the manuscript. -/
def rowWeight (D : YoungDiagram) : ℕ :=
  ∑ i ∈ range (D.colLen 0), (i+1) * D.rowLen i

/-- Sum over columns of the triangular numbers for their heights. -/
def columnWeight (D : YoungDiagram) : ℕ :=
  ∑ j ∈ range (D.rowLen 0), ∑ i ∈ range (D.colLen j), (i+1)

theorem sum_row_index (D : YoungDiagram) :
    ∑ u ∈ D.cells, (u.1 + 1) = rowWeight D := by
  have hf : ∀ u ∈ D.cells, u.1 ∈ range (D.colLen 0) := by
    intro u hu
    exact mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
      (D.up_left_mem (le_refl _) (Nat.zero_le _) hu))
  rw [← sum_fiberwise_of_maps_to hf (fun u => u.1 + 1), rowWeight]
  apply sum_congr rfl
  intro i _
  change (∑ u ∈ D.row i, (u.1+1)) = _
  rw [YoungDiagram.row_eq_prod]
  simp [Nat.mul_comm]

theorem sum_cols (D : YoungDiagram) (f : ℕ × ℕ → ℕ) :
    ∑ u ∈ D.cells, f u =
      ∑ j ∈ range (D.rowLen 0), ∑ i ∈ range (D.colLen j), f (i,j) := by
  have hf : ∀ u ∈ D.cells, u.2 ∈ range (D.rowLen 0) := by
    intro u hu
    exact mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp
      (D.up_left_mem (Nat.zero_le _) (le_refl _) hu))
  rw [← sum_fiberwise_of_maps_to hf f]
  apply sum_congr rfl
  intro j _
  change (∑ u ∈ D.col j, f u) = _
  rw [YoungDiagram.col_eq_prod]
  simp only [Finset.sum_product, sum_singleton]

theorem columnWeight_eq (D : YoungDiagram) : columnWeight D = rowWeight D := by
  rw [← sum_row_index, sum_cols]
  rfl

/-- Equation (5). Reversing the order along each column replaces L by the
one-based row index. -/
theorem sum_cellHeight (D : YoungDiagram) :
    ∑ u ∈ D.cells, cellHeight D u = rowWeight D := by
  rw [← columnWeight_eq, sum_cols, columnWeight]
  refine sum_congr rfl ?_
  intro j _
  rw [← sum_range_reflect (fun i => i+1) (D.colLen j)]
  refine sum_congr rfl ?_
  intro i hi
  have h := mem_range.mp hi
  change D.colLen j - i = _
  omega

/-- Cells used in the sequence of steps. -/
def used (es : List Exit) : Finset (ℕ × ℕ) := (es.map Exit.cell).toFinset

/-- Cells whose original hook factors are retained. -/
def unused (D : YoungDiagram) (es : List Exit) : Finset (ℕ × ℕ) := D.cells \ used es

/-- Split the diagram product with one factor for each step and no repeats. -/
theorem Trace.split_prod {M : Type*} [CommMonoid M] {D : YoungDiagram}
    {b : Bool} {m : ℕ} {W : Columns} {es : List Exit}
    (p : Trace b m W es) (s : Profile D m W) (f : ℕ × ℕ → M) :
    ∏ u ∈ D.cells, f u = (∏ u ∈ unused D es, f u) * pathWeight (fun e => f e.cell) es := by
  rw [← Finset.prod_sdiff (p.subset_cells s), List.prod_toFinset _ p.nodup,
    List.map_map]
  rfl

/-- Multiply cellwise, retaining the order of the steps in the list. -/
theorem trace_product_mul {M : Type*} [CommMonoid M] (es : List Exit)
    (f g h : Exit → M) (he : ∀ e ∈ es, f e * g e = h e) :
    pathWeight f es * pathWeight g es = pathWeight h es := by
  unfold pathWeight
  rw [← List.prod_map_mul]
  exact congrArg List.prod (List.map_congr_left he)

/-- Independent-parameter hook factor in the integral form. -/
def hookFactor {R : Type*} [CommRing R] (q t : R) (D : YoungDiagram) (u : ℕ × ℕ) : R :=
  1 - q ^ cellArm D u * t ^ cellHeight D u

/-- The factor replacing a hook at an exit. -/
def exitFactor {R : Type*} [CommRing R] (q t : R) (e : Exit) : R :=
  (q-1) * q ^ e.beta * t ^ (e.epsilon * e.h)

/-- One term of Theorem 1.4. Its two products are taken in a commutative
ring, with no division or recurrence hypotheses. -/
def pathTerm {R : Type*} [CommRing R] (q t : R) (D : YoungDiagram) (es : List Exit) : R :=
  (∏ u ∈ unused D es, hookFactor q t D u) * pathWeight (exitFactor q t) es

/-- Every hook factor is nonzero over the independent parameter field. -/
theorem hookFactor_ne_zero (D : YoungDiagram) (u : ℕ × ℕ) (hu : u ∈ D) :
    hookFactor CoefficientField.q CoefficientField.t D u ≠ 0 := by
  apply CoefficientField.one_sub_cellParameterWeight_ne_zero
    (c := (cellHeight D u, cellArm D u))
  intro h
  exact (cellHeight_pos hu).ne' (congrArg Prod.fst h)

/-- Cancelling the denominators of one path leaves precisely its
used and unused factors. -/
theorem Trace.cancel_hooks {K : Type*} [Field K] (q t : K) {D : YoungDiagram}
    {b : Bool} {m : ℕ} {W : Columns} {es : List Exit}
    (p : Trace b m W es) (s : Profile D m W)
    (hn : ∀ u ∈ D, hookFactor q t D u ≠ 0) :
    (∏ u ∈ D.cells, hookFactor q t D u) * pathWeight (stepWeight q t) es =
      pathTerm q t D es := by
  rw [p.split_prod s, mul_assoc, pathTerm]
  congr 1
  apply trace_product_mul
  intro e he
  obtain ⟨hv,hp⟩ := p.valid_profile s e he
  obtain ⟨hc, hl, ha⟩ := Exit.cell_spec hv hp
  have hf : hookFactor q t D e.cell = 1 - q ^ e.arm * t ^ e.h := by
    rw [hookFactor, cellArm, cellHeight, hl, ha]
  rw [stepWeight, ← hf, mul_div_cancel₀ _ (hn _ hc)]
  rfl

/-- Cleared form of the unused-cell contribution after t=q⁻ᵏ. -/
def positiveHook {R : Type*} [CommSemiring R] (q : R) (k : ℕ) (D : YoungDiagram)
    (u : ℕ × ℕ) : R := q ^ cellArm D u * qInteger q (k * cellHeight D u - cellArm D u)

/-- The exponent for a used cell. -/
def exitExponent (k : ℕ) (e : Exit) : ℕ := e.beta + k * (1 - e.epsilon) * e.h

/-- The positive summand, with the two products taken over disjoint sets. -/
def positivePathTerm {R : Type*} [CommSemiring R] (q : R) (k : ℕ)
    (D : YoungDiagram) (es : List Exit) : R :=
  (∏ u ∈ unused D es, positiveHook q k D u) * pathWeight (fun e => q ^ exitExponent k e) es

theorem positiveHook_eq {R : Type*} [CommRing R] (q t : R) (k : ℕ)
    (ht : q ^ k * t = 1) (D : YoungDiagram) (u : ℕ × ℕ) (h : cellArm D u ≤ k * cellHeight D u) :
    q ^ (k * cellHeight D u) * hookFactor q t D u = (q-1) * positiveHook q k D u := by
  have hh : q ^ (k * cellHeight D u) * t ^ cellHeight D u = 1 := by
    rw [pow_mul, ← mul_pow, ht, one_pow]
  rw [hookFactor, mul_sub, mul_one, mul_left_comm _ (q ^ cellArm D u), hh, mul_one,
    positiveHook, mul_left_comm, qInteger, mul_geom_sum, mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le h]

theorem positiveExit_eq {R : Type*} [CommRing R] (q t : R) (k : ℕ)
    (ht : q ^ k * t = 1) (e : Exit) :
    q ^ (k * e.h) * exitFactor q t e = (q-1) * q ^ exitExponent k e := by
  rw [exitFactor, exitExponent]
  rcases e.epsilon_cases with he | he
  · rw [he, Nat.zero_mul, Nat.sub_zero, Nat.mul_one, pow_add, pow_zero]
    ring
  · have hh : q ^ (k * e.h) * t ^ e.h = 1 := by rw [pow_mul, ← mul_pow, ht, one_pow]
    rw [he, Nat.one_mul, Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero,
      mul_left_comm, hh, mul_one]

/-- Termwise specialization for Theorem 5.4. The only inverse relation
needed is qᵏt=1. Neither a hook nor q−1 is inverted. -/
theorem Trace.specialize_term {R : Type*} [CommRing R] (q t : R) (k : ℕ)
    (ht : q ^ k * t = 1) {D : YoungDiagram} {b : Bool} {m : ℕ} {W : Columns} {es : List Exit}
    (p : Trace b m W es) (s : Profile D m W)
    (gap : ∀ u ∈ D, cellArm D u ≤ k * cellHeight D u) :
    q ^ (k * rowWeight D) * pathTerm q t D es =
      (q-1) ^ D.card * positivePathTerm q k D es := by
  have ha : q ^ (k * rowWeight D) = ∏ u ∈ D.cells, q ^ (k * cellHeight D u) := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, sum_cellHeight]
  have hb : (q-1) ^ D.card = ∏ _u ∈ D.cells, (q-1) := (Finset.prod_const _).symm
  rw [ha, hb, p.split_prod s, p.split_prod s (fun _ => q-1), pathTerm, positivePathTerm,
    mul_mul_mul_comm, mul_mul_mul_comm (∏ _u ∈ unused D es, (q-1))]
  congr 1
  · rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun u hu => positiveHook_eq q t k ht D u (gap u (mem_sdiff.mp hu).1)
  · refine (trace_product_mul es _ _ (fun e => (q-1) * q ^ exitExponent k e) ?_).trans
      (trace_product_mul es _ _ _ (fun _ _ => rfl)).symm
    intro e he
    obtain ⟨hv,hp⟩ := p.valid_profile s e he
    obtain ⟨_, hl, _⟩ := Exit.cell_spec hv hp
    rw [cellHeight, hl, positiveExit_eq q t k ht]

/-- The polynomial path side before specialization, including orbit labels. -/
def pathSum {R α : Type*} [CommRing R] (q t : R) (D : YoungDiagram)
    (toRow : α → ℕ → ℕ) (orbit : List α) : R :=
  ((orbitPaths D toRow orbit).map (fun p => pathTerm q t D p.2)).sum

/-- The positive path side, defined already over the natural numbers. -/
def positivePathSum {R α : Type*} [CommSemiring R] (q : R) (k : ℕ) (D : YoungDiagram)
    (toRow : α → ℕ → ℕ) (orbit : List α) : R :=
  ((orbitPaths D toRow orbit).map (fun p => positivePathTerm q k D p.2)).sum

/-- The normalization by the product of the hooks cancels the step
denominators in the whole orbit. -/
theorem cancel_orbit {K α : Type*} [Field K] (q t : K) (D : YoungDiagram)
    (toRow : α → ℕ → ℕ) (orbit : List α)
    (hn : ∀ u ∈ D, hookFactor q t D u ≠ 0) :
    (∏ u ∈ D.cells, hookFactor q t D u) *
      ((orbitPaths D toRow orbit).map (fun p => pathWeight (stepWeight q t) p.2)).sum =
      pathSum q t D toRow orbit := by
  rw [pathSum, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a, es⟩ he
  exact Trace.cancel_hooks q t (mem_orbitPaths.mp he).2 (initialColumns_profile D (toRow a)) hn

theorem specialize_pathSum {R α : Type*} [CommRing R] (q t : R) (k : ℕ)
    (ht : q ^ k * t = 1) (D : YoungDiagram) (toRow : α → ℕ → ℕ) (orbit : List α)
    (gap : ∀ u ∈ D, cellArm D u ≤ k * cellHeight D u) :
    q ^ (k * rowWeight D) * pathSum q t D toRow orbit =
      (q-1) ^ D.card * positivePathSum q k D toRow orbit := by
  rw [pathSum, positivePathSum, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a, es⟩ he
  exact Trace.specialize_term q t k ht (mem_orbitPaths.mp he).2
    (initialColumns_profile D (toRow a)) gap

theorem map_positivePathSum {R S α : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (q : R) (k : ℕ) (D : YoungDiagram) (toRow : α → ℕ → ℕ) (orbit : List α) :
    f (positivePathSum q k D toRow orbit) = positivePathSum (f q) k D toRow orbit := by
  simp only [positivePathSum, positivePathTerm, positiveHook, qInteger, pathWeight,
    map_list_sum, map_list_prod, map_prod, map_sum, map_mul, map_pow, List.map_map, Function.comp_def]

theorem map_pathSum {R S α : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (q t : R) (D : YoungDiagram) (toRow : α → ℕ → ℕ) (orbit : List α) :
    f (pathSum q t D toRow orbit) = pathSum (f q) (f t) D toRow orbit := by
  simp only [pathSum, pathTerm, hookFactor, exitFactor, pathWeight,
    map_list_sum, map_list_prod, map_prod, map_sub, map_one, map_mul, map_pow, List.map_map,
    Function.comp_def]
  rfl

open LaurentPolynomial

/-- Ordinary natural polynomial witness for the sorted diagram. -/
noncomputable def sortedWitness {n k : ℕ} {α : Type*} (μ : Nat.Partition n)
    (hk : 1 ≤ k) (toRow : α → ℕ → ℕ) (orbit : List α) : Polynomial ℕ :=
  positivePathSum Polynomial.X k (YoungDiagram.ofPartition (sigma μ hk)) toRow orbit

/-- The normalized Laurent identity with the natural polynomial on the right.
This includes degree zero and an empty list of initial words. -/
theorem sortedWitness_identity {n k : ℕ} {α : Type*} (μ : Nat.Partition n)
    (hk : 1 ≤ k) (toRow : α → ℕ → ℕ) (orbit : List α) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    T 1 ^ (k * rowWeight D) * pathSum (T 1) (T (-(k : ℤ))) D toRow orbit =
      (T 1 - 1) ^ n * natLaurent (sortedWitness μ hk toRow orbit) := by
  dsimp only
  rw [sortedWitness, map_positivePathSum, natLaurent_X]
  have ht : (T 1 : LaurentPolynomial ℚ) ^ k * T (-(k : ℤ)) = 1 := by
    rw [T_pow, mul_one, ← T_add, add_neg_cancel, T_zero]
  simpa only [YoungDiagram.card_ofPartition] using
    specialize_pathSum (T 1) (T (-(k : ℤ))) k ht (YoungDiagram.ofPartition (sigma μ hk))
      toRow orbit (fun u hu => (sigma_arm_lt μ hk u hu).le)

end LeanSF.HKOYEPositivity
