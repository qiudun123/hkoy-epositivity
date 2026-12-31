module

public import Papers.HKOYEPositivity.QueueBasis
public import Papers.HKOYEPositivity.PathDetails
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Boundary identities for the revised ASEP and path formulas -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open MvPolynomial

/-- Renaming two neighboring variables swaps the corresponding exponents. -/
theorem ASEP.swap_mon {K : Type*} [Field K] (L R : List ℕ) (a b : ℕ) :
    MvPolynomial.rename (Equiv.swap L.length (L.length+1))
      (ASEP.mon (L ++ a :: b :: R) : MvPolynomial ℕ K) =
      ASEP.mon (ASEP.swapAt L.length (L ++ a :: b :: R)) := by
  rw [ASEP.swapAt_apply, ASEP.mon_pair L R a b, ASEP.mon_pair L R b a,
    map_mul, map_mul, map_pow, map_pow, rename_X, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right, ASEP.adjacent_invariant,
    mul_comm (X (L.length+1) ^ a)]

/-- The all-zero word has queue polynomial one, even when its length is zero. -/
theorem MLQ.queue_empty {K : Type*} [Field K] (q t : K) {w : List ℕ} (h : w.sum = 0) :
    ASEP.realize (MLQ.queues q t w) = 1 := by
  rw [MLQ.queues_zero _ _ h, ASEP.realize_Z, ASEP.mon]
  have he : w.toFinsupp = 0 := by
    ext i
    rw [List.toFinsupp_apply, Finsupp.zero_apply]
    by_cases hi : i < w.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact List.sum_eq_zero_iff.mp h _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (le_of_not_gt hi)]
  rw [he, MvPolynomial.monomial_zero', map_one]

/-- The rank d selects a height-h entry in the decreasing bottom row. -/
theorem Exit.arm_interval {e : Exit} (he : e.Valid) :
    e.src.countP (fun w => w.2 < e.h) ≤ e.arm ∧
      e.arm < e.src.countP (fun w => w.2 ≤ e.h) := by
  have h := taller_add_low e.src e.h
  have h' := taller_add_low e.src (e.h-1)
  have hp := Exit.height_pos he
  have hw : (fun w : ℕ × ℕ => decide (w.2 ≤ e.h-1)) =
      fun w => decide (w.2 < e.h) := by
    funext w
    simp only [decide_eq_decide]
    omega
  rw [hw] at h'
  have hb := Exit.column_bounds he
  omega

/-- Between successive exits in one row, d increases by at least one. -/
theorem Exit.advance_arm {e f : Exit} (he : e.Valid) (hf : f.Valid)
    (hd : f.src = e.dest) :
    e.h ≤ f.h ∧ e.arm + 1 ≤ f.arm ∧ f.src.length - f.arm < e.src.length - e.arm := by
  have ht := Exit.column_decreases he hf hd
  have hl := Exit.next_length hd
  simp only [Exit.cell] at ht
  exact ⟨Exit.next_height he hd, by omega, by omega⟩

end LeanSF.HKOYEPositivity
