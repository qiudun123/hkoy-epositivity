module

public import Papers.HKOYEPositivity.QueueMatchList

/-! # Finite lists of complete queues

The decremented labels of the upper row have exactly the multiset
of predecessors in the lower row. Enumerating distinct words with
this multiset avoids repeated permutations. At each stage include the
full list of nonvertical matches at each label.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

/-- An upper row, with its nonvertical choices for the transition downwards. -/
abbrev Stage := List ℕ × Matches

/-- Bottom-up record of the rows above the specified type. -/
abbrev Display := List Stage

def upperRows (b : List ℕ) : List (List ℕ) :=
  (wordBox (b.map Nat.pred).sum b.length).filter fun v => v.Perm (b.map Nat.pred)

theorem upperRows_nodup (b : List ℕ) : (upperRows b).Nodup :=
  (wordBox_nodup _ _).filter _

theorem mem_upperRows {b v : List ℕ} : v ∈ upperRows b ↔ v.Perm (b.map Nat.pred) := by
  rw [upperRows, List.mem_filter, mem_wordBox, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.length_eq.trans (List.length_map ..), h.sum_eq.le⟩,h⟩⟩

/-- All choices of a single transition. -/
def stages (b : List ℕ) : List Stage :=
  (upperRows b).flatMap fun v => (matchList (b.sum-1) (b.zip v)).map (Prod.mk v)

theorem mem_stages {b : List ℕ} {p : Stage} :
    p ∈ stages b ↔ p.1.Perm (b.map Nat.pred) ∧ p.2 ∈ matchList (b.sum-1) (b.zip p.1) := by
  obtain ⟨v,x⟩ := p
  simp [stages, mem_upperRows]

theorem stages_nodup (b : List ℕ) : (stages b).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => (matchList_nodup _ _).map (fun _ _ e => (Prod.mk.inj e).2), ?_⟩
  apply (upperRows_nodup b).pairwise_of_forall_ne
  intro u _ v _ h x hu hv
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨_,_,he⟩ := List.mem_map.mp hv
  exact h (Prod.mk.inj he).1.symm

/-- Fuel is an upper bound for the total number of balls. -/
def displays : ℕ → List ℕ → List Display
  | 0, b => if b.sum = 0 then [[]] else []
  | n+1, b => if b.sum = 0 then [[]] else
    (stages b).flatMap fun p => (displays n p.1).map (p :: ·)

theorem displays_nodup (n : ℕ) (b : List ℕ) : (displays n b).Nodup := by
  induction n generalizing b with
  | zero => rw [displays]; split <;> simp
  | succ n ih =>
    rw [displays]
    split
    · simp
    · exact nodup_branches (stages b) id (fun p => displays n p.1)
        (by rw [List.map_id]; exact stages_nodup _) (fun _ _ => ih _)

theorem displays_stable {n k : ℕ} {b : List ℕ} (hn : b.sum ≤ n) (hk : b.sum ≤ k) :
    displays n b = displays k b := by
  induction n generalizing k b with
  | zero =>
    cases k <;> simp [displays, show b.sum = 0 by omega]
  | succ n ih =>
    cases k with
    | zero => simp [displays, show b.sum = 0 by omega]
    | succ k =>
      rw [displays, displays]
      split
      · rfl
      · next h =>
        apply List.flatMap_congr
        intro p hp
        have hs := (mem_stages.mp hp).1.sum_eq
        have hb := pred_sum_le b (Nat.pos_of_ne_zero h)
        rw [ih (b := p.1) (k := k) (by omega) (by omega)]

/-- Complete enumeration of the queues of a given type. -/
def catalog (b : List ℕ) : List Display := displays b.sum b

theorem catalog_nodup (b : List ℕ) : (catalog b).Nodup := displays_nodup _ _

theorem catalog_zero {b : List ℕ} (hb : b.sum = 0) : catalog b = [[]] := by
  rw [catalog, hb, displays, ite_eq_left hb]

theorem catalog_step {b : List ℕ} (hb : 0 < b.sum) :
    catalog b = (stages b).flatMap fun p => (catalog p.1).map (p :: ·) := by
  rw [catalog, ← displays_stable (n := b.sum+1) (Nat.le_succ _) le_rfl,
    displays, ite_eq_right hb.ne']
  apply List.flatMap_congr
  intro p hp
  have hs := (mem_stages.mp hp).1.sum_eq
  have h := pred_sum_le b hb
  rw [catalog, displays_stable (b := p.1) (n := b.sum) (k := p.1.sum) (by omega) le_rfl]

/-- Queue series cardinality computed without retaining all full records. -/
def countDisplays : ℕ → List ℕ → ℕ
  | 0, b => if b.sum = 0 then 1 else 0
  | n+1, b => if b.sum = 0 then 1 else
    ((stages b).map fun p => countDisplays n p.1).sum

theorem length_displays (n : ℕ) (b : List ℕ) : (displays n b).length = countDisplays n b := by
  induction n generalizing b with
  | zero => rw [displays, countDisplays]; split <;> rfl
  | succ n ih =>
    rw [displays, countDisplays]
    split
    · rfl
    · simp only [List.length_flatMap, List.length_map, ih]

theorem length_catalog (b : List ℕ) : (catalog b).length = countDisplays b.sum b :=
  length_displays _ _

/-- The six-column queue in Figure 2 (Example 2.5). The entries of the catalog are
distinct by catalog_nodup. -/
theorem catalog_eighty_four : (catalog [0,2,2,3,0,1]).length = 84 := by
  rw [length_catalog]
  decide +kernel

/-- Actual finite set of distinct queue records. -/
def displaySet (b : List ℕ) : Finset Display := ⟨catalog b, catalog_nodup b⟩

theorem displaySet_card (b : List ℕ) : (displaySet b).card = countDisplays b.sum b :=
  length_catalog b

theorem displaySet_eighty_four : (displaySet [0,2,2,3,0,1]).card = 84 := catalog_eighty_four


end LeanSF.HKOYEPositivity.MLQ
