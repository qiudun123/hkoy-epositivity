module

public import Papers.HKOYEPositivity.QueueBasis
public import Papers.HKOYEPositivity.QueueHeight
public import Papers.HKOYEPositivity.QueueTwoCore
public import Papers.HKOYEPositivity.PathExamples
public import Papers.HKOYEPositivity.Cyclic
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Row counts, a degree-two rotation, and existence of splitting steps -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

namespace MLQ

open ASEP CoefficientField MvPolynomial

/-- Row `j+1` has one ball for each chain whose starting label is at least `j+1`. -/
theorem displayRows_ball_count {b : List ℕ} {D : Display}
    (h : D ∈ catalog b) {j : ℕ} {v : List ℕ} (hv : (displayRows b D)[j]? = some v) :
    v.countP (fun a => 0 < a) = b.countP (fun a => j+1 ≤ a) := by
  rw [(displayRows_labels h hv).countP_eq, List.countP_map]
  congr 1
  funext a
  simp

/-- Rotate the word (0,2). The quadratic power of t multiplies both terms. -/
theorem two_R_square :
    aeval (rotatedVar t 1) (realize (queues q t [2,0])) =
        t^2 • realize (queues q t [0,2]) ∧
    t^2 • realize (queues q t [0,2]) =
        t^2 • (X 1 ^ 2 : MvPolynomial ℕ RationalFunction) +
          (t^2 * (1-q)/(1-q*t)) • (X 0 * X 1) := by
  refine ⟨queue_cycle [0] 2, ?_⟩
  rw [(two_polynomials independent_admissible).2.2, smul_add, smul_smul, mul_div_assoc]

end MLQ

/-- A positive bottom row contributes at least one unit per position. -/
theorem Live.length_le_bottomWeight {W : Columns} (h : Live W) :
    W.length ≤ bottomWeight W := by
  induction W with
  | nil => exact Nat.le_refl 0
  | cons w W ih =>
    have hw := h w List.mem_cons_self
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [bottomWeight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- A row containing only zeroes and ones has sum at most its width. -/
theorem topWeight_bound {W : Columns} (h : ∀ w ∈ W, w.1 ≤ 1) :
    topWeight W ≤ W.length := by
  induction W with
  | nil => exact Nat.le_refl 0
  | cons w W ih =>
    have hw := h w List.mem_cons_self
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [topWeight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- Balance and a zero on top force another top entry to be at least two. -/
theorem Reduced.large_target {W : Columns} (hr : Reduced W) (hb : Balanced W) :
    W.length ≤ topWeight W ∧ ∃ w ∈ W, 2 ≤ w.1 := by
  have hw : W.length ≤ topWeight W := hb.symm ▸ hr.1.length_le_bottomWeight
  refine ⟨hw, ?_⟩
  obtain ⟨L,h,R,rfl,_⟩ := hr.exists_moving
  by_contra hn
  have hm : ∀ w ∈ L ++ (0,h) :: R, w.1 ≤ 1 :=
    fun w hv => Nat.le_of_not_gt fun e => hn ⟨w,hv,e⟩
  have hL := topWeight_bound (W := L) fun w hv => hm w (List.mem_append_left _ hv)
  have hR := topWeight_bound (W := R) fun w hv =>
    hm w (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
  simp only [topWeight, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    List.length_append, List.length_cons] at hw hL hR
  omega

/-- Every balanced reduced array admits a legal split, even when the chosen
target precedes the mover and hence the step requires a rotation. -/
theorem Reduced.exists_split {W : Columns} (hr : Reduced W) (hb : Balanced W) (m : ℕ) :
    ∃ e ∈ allExits m W, 2 ≤ e.target.1 ∧ e.label = (e.index, some 1) := by
  obtain ⟨w,hw,hb'⟩ := (hr.large_target hb).2
  obtain ⟨L,h,R,rfl,hm⟩ := hr.exists_moving
  obtain ⟨hl,hmin,hfirst⟩ := (moving_iff _ _ _).mp hm
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨A,B,rfl⟩ := List.append_of_mem hw
    let e : Exit := ⟨m,h,true,A,B,R,w,1⟩
    have hs : e.src = (A ++ w :: B) ++ (0,h) :: R := by simp [e, Exit.src]
    refine ⟨e, mem_allExits.mpr ⟨rfl,hs,?_⟩,hb',?_⟩
    · unfold Exit.Valid
      rw [hs]
      exact ⟨hl,hmin,hfirst,Nat.zero_lt_one,Nat.le_of_lt hb',fun z => False.elim ((Nat.ne_of_lt hb') z)⟩
    · simp [e, Exit.label, Nat.ne_of_lt hb']
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact absurd hb' (Nat.not_succ_le_zero 1)
    obtain ⟨B,C,rfl⟩ := List.append_of_mem hw
    let e : Exit := ⟨m,h,false,L,B,C,w,1⟩
    refine ⟨e, mem_allExits.mpr ⟨rfl,rfl,?_⟩,hb',?_⟩
    · exact ⟨hl,hmin,hfirst,Nat.zero_lt_one,Nat.le_of_lt hb',fun z => False.elim ((Nat.ne_of_lt hb') z)⟩
    · simp [e, Exit.label, Nat.ne_of_lt hb']

namespace PathExamples

/-- The two passes and intervening rotation preceding the exchange at target three.
The two passage exponents, wrap and final exchange are read from the actual exit. -/
theorem four_two_passage :
    let e : Exit := ⟨0,1,true,[(3,3)],[],[(3,1)],(1,2),1⟩
    e ∈ allExits 0 [(3,3),(1,2),(0,1),(3,1)] ∧
    e.label = (3,none) ∧ e.skipped = [(3,1),(3,3)] ∧
    CoeffRules.crossings 1 [(3,1)] = 1 ∧
    CoeffRules.crossings 1 [(3,3)] = 0 ∧ e.epsilon = 1 ∧
    ([(3,3),(1,2)] : Columns) ++ [(3,1),(0,1)] = [(3,3),(1,2),(3,1),(0,1)] ∧
    ([(3,3),(1,2),(3,1),(0,1)] : Columns).rotateRight 1 = [(0,1),(3,3),(1,2),(3,1)] ∧
    ([(3,3),(0,1)] : Columns) ++ [(1,2),(3,1)] = [(3,3),(0,1),(1,2),(3,1)] ∧
    e.dest = [(3,3),(1,1),(0,2),(3,1)] := by
  dsimp only
  constructor
  · apply mem_allExits.mpr
    simp [Exit.Valid, Exit.src, Exit.left, Live]
  · decide

end PathExamples

end LeanSF.HKOYEPositivity
