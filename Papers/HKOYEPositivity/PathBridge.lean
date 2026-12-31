module

public import Papers.HKOYEPositivity.Cyclic
public import Papers.HKOYEPositivity.PathTotal
public import Papers.HKOYEPositivity.CellWeights

/-! # From local coefficient rules to the cleared orbit sum

The rectangular height bound also works when the bottom word is not
a partition.  For bottom words given by conjugate partitions we use the
smaller diagram bound and cancel the hooks.  The evaluation at one takes
place in the resulting polynomial expression.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open Finset

namespace CoeffRules

variable {K : Type*} [Field K] {q t : K} {C : Columns → K}

/-- Every coefficient for a balanced array is determined by the local
rules, even if the bottom row has zeros or is not in decreasing order. -/
theorem any_array (c : CoeffRules q t C)
    (hn : ∀ d h : ℕ, 0 < h → 1 - q ^ d * t ^ h ≠ 0)
    (W : Columns) (hb : Balanced W) :
    C W = ((allPaths (PathCount.budget W) 0 W).map (pathWeight (stepWeight q t))).sum :=
  sum_allPaths _ C (coeff_next _ C c.simplifies c.empty c.obstruction (c.cyclic hn)) hb
    fun _ ht => (ht.length_le (PathCount.heightDiagram_profile W)).trans
      (PathCount.heightDiagram_bound W)

theorem agree {F : Columns → K} (c : CoeffRules q t C) (f : CoeffRules q t F)
    (hn : ∀ d h : ℕ, 0 < h → 1 - q ^ d * t ^ h ≠ 0)
    {W : Columns} (hb : Balanced W) : C W = F W :=
  (c.any_array hn W hb).trans (f.any_array hn W hb).symm

/-- The two sums appearing in the proof of Theorem 1.4, prior to
multiplication by the integral normalization. -/
theorem pair_expansion (c : CoeffRules q t C)
    (hn : ∀ d h : ℕ, 0 < h → 1 - q ^ d * t ^ h ≠ 0)
    {n : ℕ} (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    ((orbitWords (D.rowLen 0) ν).map (fun w => C (initialColumns D (wordRow w)))).sum =
      ((pairPaths μ ν).map (fun p => pathWeight (stepWeight q t) p.2)).sum :=
  c.orbit_expansion hn _ _ _ fun _ hw => balanced_orbit hw

/-- Multiplication by the integral normalization cancels every
denominator in the orbit. The empty orbit gives zero on both sides. -/
theorem cleared (c : CoeffRules q t C)
    (hn : ∀ d h : ℕ, 0 < h → 1 - q ^ d * t ^ h ≠ 0)
    {n : ℕ} (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (∏ u ∈ D.cells, hookFactor q t D u) *
      ((orbitWords (D.rowLen 0) ν).map (fun w => C (initialColumns D (wordRow w)))).sum =
      pathSum q t D wordRow (orbitWords (D.rowLen 0) ν) := by
  dsimp only
  rw [c.pair_expansion hn μ ν]
  exact cancel_orbit _ _ _ _ _ fun u hu => hn _ _ (cellHeight_pos hu)

open CoefficientField

/-- Positive height suffices for every division over Q(q,t). -/
theorem independent_denominator (d h : ℕ) (hp : 0 < h) :
    1 - CoefficientField.q ^ d * CoefficientField.t ^ h ≠ 0 :=
  one_sub_cellParameterWeight_ne_zero (c := (h,d)) fun he => hp.ne' (congrArg Prod.fst he)

/-- The independent-parameter form requires only the four local rules
and the empty coefficient. -/
theorem independent {F : Columns → RationalFunction}
    (c : CoeffRules CoefficientField.q CoefficientField.t F) {n : ℕ} (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (∏ u ∈ D.cells, hookFactor CoefficientField.q CoefficientField.t D u) *
      ((orbitWords (D.rowLen 0) ν).map (fun w => F (initialColumns D (wordRow w)))).sum =
      pathSum CoefficientField.q CoefficientField.t D wordRow (orbitWords (D.rowLen 0) ν) :=
  c.cleared independent_denominator μ ν

end CoeffRules

theorem conjugate_length {n : ℕ} (μ : Nat.Partition n) :
    (partitionRows μ.conjugate).length = (YoungDiagram.ofPartition μ).rowLen 0 := by
  rw [PathCount.conjugate_rows, YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]

theorem empty_path_word {n : ℕ} {μ : Nat.Partition n} {w : List ℕ}
    (hl : w.length = (YoungDiagram.ofPartition μ).rowLen 0) :
    Path (initialColumns (YoungDiagram.ofPartition μ) (wordRow w)) [] ↔
      w = partitionRows μ.conjugate := by
  rw [empty_path_iff, PathCount.conjugate_rows]
  have ht : (YoungDiagram.ofPartition μ).transpose.rowLens.length =
      (YoungDiagram.ofPartition μ).rowLen 0 := by
    rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]
  constructor
  · intro he
    apply List.ext_getElem (hl.trans ht.symm)
    intro j hj _
    simpa only [wordRow, List.getElem?_eq_getElem hj, Option.getD_some,
      YoungDiagram.get_rowLens, YoungDiagram.rowLen_transpose] using he j (hl ▸ hj)
  · rintro rfl j hj
    have hj' := ht.symm ▸ hj
    simp only [wordRow, List.getElem?_eq_getElem hj', Option.getD_some,
      YoungDiagram.get_rowLens, YoungDiagram.rowLen_transpose]

/-- There is precisely one possible pair with no steps. -/
theorem mem_pairPaths_nil {n : ℕ} {μ ν : Nat.Partition n} {w : List ℕ} :
    (w, []) ∈ pairPaths μ ν ↔ ν = μ.conjugate ∧ w = partitionRows μ.conjugate := by
  have hp : (partitionRows μ.conjugate : Multiset ℕ).filter (· ≠ 0) = μ.conjugate.parts := by
    rw [partitionRows_multiset]
    exact Multiset.filter_eq_self.mpr fun _ h => (μ.conjugate.parts_pos h).ne'
  rw [mem_pairPaths, mem_orbitWords]
  constructor
  · rintro ⟨⟨hl, _, he⟩, hw⟩
    have hh := (empty_path_word hl).mp hw
    rw [hh, hp] at he
    exact ⟨Nat.Partition.ext he.symm, hh⟩
  · rintro ⟨rfl, rfl⟩
    have hs := (mem_partitionLists.mp (partitionRows_mem μ.conjugate)).1
    exact ⟨⟨conjugate_length μ, hs, hp⟩, (empty_path_word (conjugate_length μ)).mpr rfl⟩

/-- At q=1 the factor from a single exit annihilates the whole term. -/
theorem pathTerm_one_cons {R : Type*} [CommRing R] (t : R) (D : YoungDiagram)
    (e : Exit) (es : List Exit) : pathTerm 1 t D (e :: es) = 0 := by
  simp [pathTerm, pathWeight, exitFactor]

/-- Remark 4.5 in elementary coordinates, including the empty partition. -/
theorem pathSum_one {R : Type*} [CommRing R] (t : R) {n : ℕ} (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    pathSum 1 t D wordRow (orbitWords (D.rowLen 0) ν) =
      if ν = μ.conjugate then ∏ u ∈ D.cells, (1 - t ^ cellHeight D u) else 0 := by
  classical
  let D := YoungDiagram.ofPartition μ
  change ((pairPaths μ ν).map (fun p => pathTerm 1 t D p.2)).sum = _
  rw [← List.sum_toFinset _ (pairPaths_nodup μ ν)]
  by_cases hn : ν = μ.conjugate
  · rw [ite_eq_left hn, Finset.sum_eq_single (partitionRows μ.conjugate, [])]
    · simp [pathTerm, unused, used, pathWeight, hookFactor, D]
    · rintro ⟨w,es⟩ hmem hne
      cases es with
      | nil =>
        have he := (mem_pairPaths_nil.mp (List.mem_toFinset.mp hmem)).2
        exact (hne (by rw [he])).elim
      | cons e es => exact pathTerm_one_cons _ _ _ _
    · exact fun h => (h (List.mem_toFinset.mpr (mem_pairPaths_nil.mpr ⟨hn,rfl⟩))).elim
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    rintro ⟨w,es⟩ hmem
    cases es with
    | nil => exact (hn (mem_pairPaths_nil.mp (List.mem_toFinset.mp hmem)).1).elim
    | cons e es => exact pathTerm_one_cons _ _ _ _

end LeanSF.HKOYEPositivity
