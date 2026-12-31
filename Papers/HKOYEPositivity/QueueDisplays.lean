module

public import Papers.HKOYEPositivity.QueueCatalog

/-! # Actual enumeration formula for the queue polynomial

Expand the row transfers into independent lists of partner choices,
then interchange the finite sums. Every complete display contributes
the product of the link weights times the monomial of its column counts.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

variable {K : Type*} [Field K] {q t : K}

/-- Column counts obtained by successively stacking the selected rows. -/
def displayCounts (b : List ℕ) : Display → List ℕ
  | [] => b
  | p :: D => stack b (displayCounts p.1 D)

/-- Product of the nonvertical weights over all the rows. -/
noncomputable def displayWeight (q t : K) (b : List ℕ) : Display → K
  | [] => 1
  | p :: D => rowProduct q t (b.sum-1) p.2 * displayWeight q t p.1 D

noncomputable def displayVector (q t : K) (b : List ℕ) (D : Display) : Space K :=
  displayWeight q t b D • Z (displayCounts b D)

theorem displayVector_cons (q t : K) (b : List ℕ) (p : Stage) (D : Display) :
    displayVector q t b (p :: D) =
      rowProduct q t (b.sum-1) p.2 • installRow b (displayVector q t p.1 D) := by
  rw [displayVector, displayWeight, displayCounts, displayVector, map_smul, installRow_Z, mul_smul]

theorem step_upperRows (q t : K) {b : List ℕ} (hb : 0 < b.sum) (F : List ℕ → Space K) :
    step q t b F = ((upperRows b).map fun v =>
      transfer q t (b.sum-1) (b.zip v) • installRow b (F v)).sum := by
  have hi : (upperRows b).toFinset ⊆ (wordBox (b.sum-1) b.length).toFinset := by
    intro v hv
    have hp := mem_upperRows.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (mem_wordBox.mpr
      ⟨hp.length_eq.trans (List.length_map ..), hp.sum_eq.trans_le (pred_sum_le b hb)⟩)
  rw [step, ← List.sum_toFinset _ (upperRows_nodup b)]
  symm
  apply Finset.sum_subset hi
  intro v hv hn
  obtain ⟨hl,hs⟩ := mem_wordBox.mp (List.mem_toFinset.mp hv)
  have hz : transfer q t (b.sum-1) (b.zip v) = 0 := by
    by_contra he
    exact hn (List.mem_toFinset.mpr (mem_upperRows.mpr
      (transfer_perm (letter_le (by omega)) (letter_le hs) hl.symm he)))
  rw [hz, zero_smul]

theorem step_stages (h : Admissible q t) {b : List ℕ} (hb : 0 < b.sum) (F : List ℕ → Space K) :
    step q t b F = ((stages b).map fun p =>
      rowProduct q t (b.sum-1) p.2 • installRow b (F p.1)).sum := by
  rw [step_upperRows _ _ hb, stages, flatSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  rw [← matchList_sum h, List.sum_smul, List.map_map, List.map_map]
  rfl

/-- The exact vector identity, with each complete record listed once. -/
theorem queues_catalog (h : Admissible q t) (b : List ℕ) :
    queues q t b = ((catalog b).map (displayVector q t b)).sum := by
  by_cases hb : b.sum = 0
  · rw [queues_zero _ _ hb, catalog_zero hb]
    simp [displayVector, displayCounts, displayWeight]
  have hp := Nat.pos_of_ne_zero hb
  rw [queues_step _ _ hp, step_stages h hp, catalog_step hp, flatSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hm
  rw [queues_catalog h p.1, map_list_sum, List.smul_sum, List.map_map, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun D _ => (displayVector_cons _ _ _ _ _).symm)
termination_by b.sum
decreasing_by
  have hs := (mem_stages.mp hm).1.sum_eq
  have hl := pred_sum_le b hp
  omega

/-- Equation (15) as a sum of monomials with the actual match weights. -/
theorem realize_queues_catalog (h : Admissible q t) (b : List ℕ) :
    realize (queues q t b) =
      ((catalog b).map fun D => displayWeight q t b D • mon (displayCounts b D)).sum := by
  rw [queues_catalog h, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun D _ => by
    rw [Function.comp_apply, displayVector, map_smul, realize_Z])


end LeanSF.HKOYEPositivity.MLQ
