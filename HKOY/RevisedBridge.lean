module

public import HKOY.PathBridge
public import HKOY.SpecializationBridge
public import Papers.HKOYEPositivity.Rearrangement
public import Papers.HKOYEPositivity.CellCriterion
public import Papers.HKOYEPositivity.ConcludingReciprocity
public import Papers.HKOYEPositivity.ConcludingSigns
public import Papers.HKOYEPositivity.RevisedSteps
public import Papers.HKOYEPositivity.SpectrumDigits
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # The revised path criteria and the concluding specializations -/

@[expose] public section

namespace HKOY.Bridge

open Challenge LeanSF LeanSF.HKOYEPositivity LeanSF.SymmetricFunction
open scoped Classical

variable {n k : ℕ}

/-- A polynomial representing the independent coordinate is forced by evaluation at q. -/
theorem witness_eq (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (f : Sym) (hf : IsF μ k f) (w : Polynomial ℕ) (hw : natValue w = eCoeff f ν) :
    w = positiveElementary μ ν hk := by
  rw [natValue_eq, (f_iff _ _ _).mp hf, eCoeff_eq] at hw
  exact naturalAt_q_injective (hw.trans (normalizedF_elementary CoefficientField.q
    independent_q_ne_zero independent_q_ne_one μ ν hk))

/-- A live balanced array containing a moving column has a split of size one. -/
theorem split_exists (W : TwoRows) (hb : (W.map Prod.fst).sum = (W.map Prod.snd).sum)
    (hl : ∀ w ∈ W, 0 < w.2) (hz : ∃ h, (0,h) ∈ W) :
    ∃ e : Step, e.start = W ∧ e.Allowed ∧ e.amount = 1 ∧ 2 ≤ e.target.1 := by
  have hr : Reduced W := ⟨hl,hz⟩
  obtain ⟨e,he,ht,hx⟩ := hr.exists_split hb 0
  obtain ⟨_,hs,hv⟩ := mem_allExits.mp he
  refine ⟨readStep e, (start_eq e).trans hs, (allowed_iff _).mpr hv, ?_, ht⟩
  change e.x = 1
  by_cases h : e.x = e.target.1 <;> simp [Exit.label,h] at hx
  exact hx

/-- The order on cells is top to bottom, and right to left in a common row. -/
theorem cells_ordered {μ ν : Nat.Partition n} (p : Successful μ ν) :
    (p.val.2.map Step.cell).Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 < a.2)) := by
  obtain ⟨a,rfl⟩ := (pathEquiv μ ν).surjective p
  change ((a.val.2.map readStep).map Step.cell).Pairwise CellBefore
  rw [usedCells_eq (recorded_trace μ ν a)]
  exact Trace.ordered (recorded_trace μ ν a)

/-- The sum at one retains precisely the product of the label-set sizes. -/
theorem sortedJackSum_eq (σ ν : Nat.Partition n) (k : ℕ) :
    sortedJackSum σ ν k = pathSumPositive σ ν k (1 : ℕ) := by
  simp [pathSumPositive,positiveProduct,sortedJackSum]

/-- Transport the selected and unselected factors of the positive-power formula. -/
theorem positivePowerSum_eq (μ ν : Nat.Partition n) (k : ℕ) :
    positivePowerSum μ ν k = signedElementary μ ν q k := by
  unfold positivePowerSum signedElementary pairPaths
  apply successful_sum
  intro p
  let D := YoungDiagram.ofPartition μ
  have h := recorded_trace μ ν p
  change positivePowerTerm D k (p.val.2.map readStep) =
    (-1:K)^(used p.val.2).card * positiveMagnitude q k D p.val.2
  rw [positivePowerTerm,usedCells_eq h,untouched_eq h,positiveMagnitude,pathWeight,List.map_map]
  refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg List.prod (List.map_congr_left ?_)))
  intro e he
  rw [Function.comp_apply,beta_eq,epsilon_eq,cellHeight_eq h e he]
  rfl

/-- Each enumerated term is represented by an independently specified successful path. -/
theorem summand_witness {μ ν : Nat.Partition n} {a : Polynomial ℕ}
    (ha : a ∈ (pairPaths μ ν).map (fun p =>
      positivePathTerm Polynomial.X k (YoungDiagram.ofPartition μ) p.2)) :
    ∃ p : Successful μ ν, positiveProduct (YoungDiagram.ofPartition μ) k Polynomial.X p.val.2 = a := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  let _ : DecidableEq (List ℕ) := fun a b => Classical.propDecidable (a = b)
  let b : Recorded μ ν := ⟨p,List.mem_toFinset.mpr hp⟩
  exact ⟨pathEquiv μ ν b, positiveProduct_eq (recorded_trace μ ν b) k _⟩

end HKOY.Bridge
