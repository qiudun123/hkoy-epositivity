module

public import Papers.HKOYEPositivity.DirectResiduals

/-! # A necessary condition for grouping signed factors

The lower endpoint of a block is free, but its first exponent is at
least the negative of its vertical degree. Thus each occurrence strictly
below that threshold has a distinct predecessor of exponent one larger.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Statistics

/-- A single block gives a string of distinct signed exponent pairs. -/
theorem divisors_single_nodup (B : Block) : (divisors [B]).Nodup := by
  simp only [divisors, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.nodup_range.map (by
    intro i j h
    have := (Prod.mk.inj h).1
    omega)

/-- A sufficiently negative exponent has a predecessor within its own block. -/
theorem predecessor {b : ℕ} {e : ℤ} (he : e < -(b : ℤ)) (B : Block)
    (hp : (e,b) ∈ divisors [B]) : (e+1,b) ∈ divisors [B] := by
  simp only [divisors, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_map, List.mem_range, Prod.mk.injEq] at hp ⊢
  obtain ⟨i, hi, hi', hb⟩ := hp
  have h := B.c_lower
  exact ⟨i-1, by omega, by omega, hb⟩

/-- Count the predecessor separately for every repeated occurrence. -/
theorem predecessor_count {b : ℕ} {e : ℤ} (he : e < -(b : ℤ)) (l : List Block) :
    (divisors l).count (e,b) ≤ (divisors l).count (e+1,b) := by
  induction l with
  | nil => simp [divisors]
  | cons B l ih =>
    rw [show divisors (B :: l) = divisors [B] ++ divisors l by simp [divisors],
      List.count_append, List.count_append]
    refine Nat.add_le_add ?_ ih
    by_cases h : (e,b) ∈ divisors [B]
    · exact (List.nodup_iff_count_le_one.mp (divisors_single_nodup B) _).trans
        (List.count_pos_iff.mpr (predecessor he B h))
    · rw [List.count_eq_zero_of_not_mem h]
      exact Nat.zero_le _

/-- Appending a divisor either starts a legal block or consumes an
available predecessor. This condition makes no fixed ordering assumption. -/
def canAppend (l : List (ℤ × ℕ)) (b : ℕ) (e : ℤ) : Bool :=
  decide (-(b : ℤ) ≤ e ∨ l.count (e,b) < l.count (e+1,b))

/-- If any grouping works, the numerical necessary condition holds. -/
theorem canAppend_of_grouped {l : List (ℤ × ℕ)} {b : ℕ} {e : ℤ} {L : List Block}
    (h : ((e,b) :: l).Perm (divisors L)) : canAppend l b e = true := by
  rw [canAppend, decide_eq_true_eq]
  by_cases he : -(b : ℤ) ≤ e
  · exact Or.inl he
  have hc := predecessor_count (lt_of_not_ge he) L
  rw [← h.count_eq _, ← h.count_eq _, List.count_cons_self,
    List.count_cons_of_ne (show (e,b) ≠ (e+1,b) by simp)] at hc
  exact Or.inr hc

end LeanSF.HKOYEPositivity.Certificate.Statistics
