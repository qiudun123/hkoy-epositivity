module

public import Papers.HKOYEPositivity.QueueDisplays
public import Papers.HKOYEPositivity.WordMaps
import Mathlib.Tactic.Ring

/-! # The six-column queue in Figure 2 (Example 2.5)

The row data record labels after decrementing once per step upwards.
In each of the three active strips there is just one nonvertical
link. The endpoints use the original one-based column numbers.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP MvPolynomial

/-- Source column, target column and weight data of each available next choice. -/
def linkSites (w : Strip) : List (ℕ × ℕ × Link) :=
  match rightSource w with
  | none => []
  | some (u,v) =>
    let f := free u + free v
    (targets v).map (fun p => (u.length+1, u.length+2+p.1.length, f, free p.1, false)) ++
    (targets u).map (fun p => (u.length+1, p.1.length+1, f, free v + free p.1, true))

theorem linkSites_choices {w u v : Strip} (h : rightSource w = some (u,v)) :
    (linkSites w).map (fun p => p.2.2) = (choices u v).map Prod.fst := by
  simp only [linkSites, h, choices, List.map_append, List.map_map]
  rfl

/-- Forced pairs at the given positive offset, also using one-based columns. -/
def verticalSites (r : ℕ) (w : Layer) : List ℕ :=
  (w.zipIdx 1).filterMap fun p => if p.1 = (r+1,r) then some p.2 else none

theorem mem_catalog_cons {b : List ℕ} {p : Stage} {D : Display} (hb : 0 < b.sum)
    (hp : p.1.Perm (b.map Nat.pred)) (hh : p.2 ∈ matchList (b.sum-1) (b.zip p.1))
    (hd : D ∈ catalog p.1) : p :: D ∈ catalog b := by
  rw [catalog_step hb]
  exact List.mem_flatMap.mpr ⟨p,mem_stages.mpr ⟨hp,hh⟩,List.mem_map.mpr ⟨D,hd,rfl⟩⟩

def sixType : List ℕ := [0,2,2,3,0,1]
def sixMiddle : List ℕ := [2,1,0,1,0,0]
def sixTop : List ℕ := [0,0,0,0,1,0]

def sixDisplay : Display :=
  [(sixMiddle,[[],[],[],[],[],[(4,2,false)],[(2,1,true)]]),
    (sixTop,[[],[],[(3,0,true)]]),([0,0,0,0,0,0],[])]

theorem sixDisplay_mem : sixDisplay ∈ catalog sixType := by
  unfold sixDisplay
  apply mem_catalog_cons (by decide) (by decide)
  · exact List.mem_singleton.mpr rfl
  apply mem_catalog_cons (by decide) (by decide)
  · exact List.mem_singleton.mpr rfl
  apply mem_catalog_cons (by decide) (by decide)
  · exact List.mem_singleton.mpr rfl
  exact List.mem_singleton.mpr rfl

theorem sixDisplay_pairs :
    strip 3 1 (sixMiddle.zip sixTop) = [2,3,0,3,1,0] ∧
    strip 7 2 (sixType.zip sixMiddle) = [1,3,3,2,0,3] ∧
    strip 7 1 (sixType.zip sixMiddle) = [0,0,2,1,0,3] ∧
    linkSites (strip 3 1 (sixMiddle.zip sixTop)) = [(5,1,3,0,true)] ∧
    linkSites (strip 7 2 (sixType.zip sixMiddle)) = [(1,4,4,2,false)] ∧
    linkSites (strip 7 1 (sixType.zip sixMiddle)) = [(4,3,2,1,true)] ∧
    verticalSites 1 (sixType.zip sixMiddle) = [2] ∧
    verticalSites 2 (sixType.zip sixMiddle) = [] ∧
    verticalSites 1 (sixMiddle.zip sixTop) = [] := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sixDisplay_counts : displayCounts sixType sixDisplay = [1,2,1,2,1,1] := by rfl

variable {K : Type*} [Field K]

theorem sixDisplay_weight (q t : K) :
    displayWeight q t sixType sixDisplay =
      (1-q)*t/(1-t*q^3) * ((1-q)*q^2/(1-t^2*q^4)) * ((1-q)*q*t/(1-t*q^2)) := by
  simp [sixDisplay, sixType, sixMiddle, sixTop, displayWeight, rowProduct, weight, wt]
  ring

theorem sixDisplay_mon :
    (mon (displayCounts sixType sixDisplay) : MvPolynomial ℕ K) =
      X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 * X 4 * X 5 := by
  rw [sixDisplay_counts, mon_eq_prod]
  simp [Finset.prod_range_succ, List.toFinsupp_apply]

theorem sixDisplay_contribution (q t : K) :
    ((1-q)*t/(1-t*q^3) * ((1-q)*q^2/(1-t^2*q^4)) * ((1-q)*q*t/(1-t*q^2))) •
      (X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 * X 4 * X 5 : MvPolynomial ℕ K) ∈
      (catalog sixType).map (fun D => displayWeight q t sixType D • mon (displayCounts sixType D)) :=
  List.mem_map.mpr ⟨sixDisplay,sixDisplay_mem,by rw [sixDisplay_weight, sixDisplay_mon]⟩


end LeanSF.HKOYEPositivity.MLQ
