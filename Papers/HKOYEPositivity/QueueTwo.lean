module

public import Papers.HKOYEPositivity.QueueSix
import Mathlib.Tactic.Ring

/-! # Five two-column queues in Figure 1 (Example 2.4)

The drawings in Figure 1 are numbered from left to right. Within each
type, the enumeration places the lexicographically earlier upper row
first. The explicit lists account for the order in both cases.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP MvPolynomial

def panelOne : Display := [([1,0],[[]]),([0,0],[])]
def panelTwo : Display := [([0,1],[[(1,0,true)]]),([0,0],[])]
def panelThree : Display := [([0,0],[[]])]
def panelFour : Display := [([1,0],[[(1,0,false)]]),([0,0],[])]
def panelFive : Display := [([0,1],[[]]),([0,0],[])]

theorem five_panels :
    catalog [2,0] = [panelTwo,panelOne] ∧
    catalog [1,1] = [panelThree] ∧
    catalog [0,2] = [panelFive,panelFour] := by
  exact ⟨rfl,rfl,rfl⟩

theorem five_panels_exhaustive {w : List ℕ} (hl : w.length = 2) (hs : w.sum = 2) :
    w = [2,0] ∨ w = [1,1] ∨ w = [0,2] := by
  match w with
  | [] => simp at hl
  | [_] => simp at hl
  | [a,b] =>
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    simp only [List.cons.injEq, and_true]
    omega
  | _ :: _ :: _ :: _ => simp at hl

theorem five_pairs :
    verticalSites 1 ([2,0].zip [1,0]) = [1] ∧
    linkSites (strip 1 1 ([2,0].zip [0,1])) = [(2,1,1,0,true)] ∧
    strip 1 1 ([1,1].zip [0,0]) = [3,3] ∧
    linkSites (strip 1 1 ([0,2].zip [1,0])) = [(1,2,1,0,false)] ∧
    verticalSites 1 ([0,2].zip [0,1]) = [2] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

variable {K : Type*} [Field K] {q t : K}

theorem five_terms (q t : K) :
    displayVector q t [2,0] panelOne = Z [2,0] ∧
    displayVector q t [2,0] panelTwo = (t*(1-q)/(1-q*t)) • Z [1,1] ∧
    displayVector q t [1,1] panelThree = Z [1,1] ∧
    displayVector q t [0,2] panelFour = ((1-q)/(1-q*t)) • Z [1,1] ∧
    displayVector q t [0,2] panelFive = Z [0,2] := by
  simp only [displayVector, displayWeight, panelOne, panelTwo, panelThree, panelFour, panelFive]
  have h : (1-q)/(1-t*q)*t = t*(1-q)/(1-q*t) := by rw [mul_comm q]; ring
  simp [rowProduct, weight, wt, h, mul_comm q, displayCounts, stack, occupied]

theorem two_vectors (h : Admissible q t) :
    queues q t [2,0] = Z [2,0] + (t*(1-q)/(1-q*t)) • Z [1,1] ∧
    queues q t [1,1] = Z [1,1] ∧
    queues q t [0,2] = Z [0,2] + ((1-q)/(1-q*t)) • Z [1,1] := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := five_terms q t
  simp only [queues_catalog h, five_panels.1, five_panels.2.1, five_panels.2.2,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h₁, h₂, h₃, h₄, h₅]
  exact ⟨add_comm .., trivial, trivial⟩

theorem mon_two (a b : ℕ) :
    (mon [a,b] : MvPolynomial ℕ K) = X 0 ^ a * X 1 ^ b := by
  rw [mon_eq_prod]
  simp [Finset.prod_range_succ, List.toFinsupp_apply]

theorem two_polynomials (h : Admissible q t) :
    realize (queues q t [2,0]) = X 0 ^ 2 + (t*(1-q)/(1-q*t)) • (X 0 * X 1) ∧
    realize (queues q t [1,1]) = X 0 * X 1 ∧
    realize (queues q t [0,2]) = X 1 ^ 2 + ((1-q)/(1-q*t)) • (X 0 * X 1) := by
  obtain ⟨hu,hv,hw⟩ := two_vectors h
  simp [hu, hv, hw, realize_Z, mon_two]

theorem two_sum (h : Admissible q t) :
    realize (queues q t [2,0]) + realize (queues q t [0,2]) =
      X 0 ^ 2 + X 1 ^ 2 + ((1-q)*(1+t)/(1-q*t)) • (X 0 * X 1) := by
  rw [(two_polynomials h).1, (two_polynomials h).2.2, add_add_add_comm, ← add_smul]
  congr 2
  ring

theorem two_inverse (h : Admissible q t) :
    (Z [2,0] : Space K) = queues q t [2,0] + ((q-1)*t/(1-q*t)) • queues q t [1,1] ∧
    (Z [1,1] : Space K) = queues q t [1,1] ∧
    (Z [0,2] : Space K) = queues q t [0,2] + ((q-1)/(1-q*t)) • queues q t [1,1] := by
  obtain ⟨hu,hv,hw⟩ := two_vectors h
  rw [hu,hv,hw]
  refine ⟨?_, rfl, ?_⟩
  · rw [add_assoc, ← add_smul, show t*(1-q)/(1-q*t) + (q-1)*t/(1-q*t) = 0 by ring,
      zero_smul, add_zero]
  · rw [add_assoc, ← add_smul, show (1-q)/(1-q*t) + (q-1)/(1-q*t) = 0 by ring,
      zero_smul, add_zero]

theorem two_inverse_polynomials (h : Admissible q t) :
    (X 0 ^ 2 : MvPolynomial ℕ K) =
      realize (queues q t [2,0]) + ((q-1)*t/(1-q*t)) • realize (queues q t [1,1]) ∧
    (X 0 * X 1 : MvPolynomial ℕ K) = realize (queues q t [1,1]) ∧
    (X 1 ^ 2 : MvPolynomial ℕ K) =
      realize (queues q t [0,2]) + ((q-1)/(1-q*t)) • realize (queues q t [1,1]) := by
  obtain ⟨hu,hv,hw⟩ := two_inverse h
  refine ⟨?_,?_,?_⟩
  · simpa [realize_Z, mon_two] using congrArg realize hu
  · simpa [realize_Z, mon_two] using congrArg realize hv
  · simpa [realize_Z, mon_two] using congrArg realize hw


end LeanSF.HKOYEPositivity.MLQ
