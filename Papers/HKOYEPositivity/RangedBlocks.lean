module

public import Papers.HKOYEPositivity.SmallDegrees
public import Papers.HKOYEPositivity.BlockStatistics

/-! # The three bounds on the actual summands of the computed expansion

The bounds are propagated through distribution of the positive common
polynomial over each residual sum. Coefficients, shifts and block lengths
are retained in the actual block-term type.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open Certificate Certificate.Separation Certificate.Statistics

/-- An expansion with all three simultaneous bounds of the earlier draft. -/
def RangedExpansion (n : ℕ) (μ : Shape) (p : Bivariate) : Prop :=
  ∃ terms : List (BlockTerm n), p = (terms.map BlockTerm.polynomial).sum ∧
    ∀ s ∈ terms, ∀ B ∈ s.blocks, InRange μ B

/-- The bounds survive all finite sums at fixed shape. -/
theorem RangedExpansion.sum {α : Type*} {n : ℕ} {μ : Shape}
    (l : List α) (f : α → Bivariate)
    (h : ∀ a ∈ l, RangedExpansion n μ (f a)) :
    RangedExpansion n μ (l.map f).sum := by
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨p,hp,hp'⟩ := h a (List.mem_cons_self ..)
    obtain ⟨r,hr,hr'⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨p++r, by rw [List.map_cons, List.sum_cons, hp, hr, List.map_append, List.sum_append], ?_⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (hp' t) (hr' t)

/-- Every distributed term uses precisely the common and residual blocks,
with no further grouping. -/
theorem RangedExpansion.term {n D : ℕ} {μ : Shape} (l : List Block) (a : Power) (r : Residual)
    (hd : 0 < D) (ha : 0 < a.weight) (hr : 0 < r.weight)
    (hl : totalLength (l ++ r.extra) = n)
    (hb : ∀ B ∈ l ++ r.extra, InRange μ B) :
    RangedExpansion n μ (cross D l a r) := by
  let s : BlockTerm n := {
    weight := (↑D : ℚ)⁻¹ * (↑a.weight * ↑r.weight)
    weight_pos := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hd))
      (mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hr))
    qShift := ↑(totalOffset l) + (↑a.q + (↑r.q + ↑(totalOffset r.extra)))
    tShift := 0 + (a.t + (r.t + 0))
    blocks := l ++ r.extra
    length_eq := hl }
  refine ⟨[s], ?_, ?_⟩
  · rw [List.map_singleton, List.sum_singleton, BlockTerm.polynomial, cross, extend_product,
      Power.expr, extend_atom, Residual.expr]
    change _ * (_ * (_ * extendCoeffs
      ((Expr.atom r.weight r.q r.t).poly * (normalizedProduct r.extra).poly))) = _
    rw [map_mul, extend_atom, extend_product, Int.cast_natCast, Int.cast_natCast]
    dsimp only [s]
    rw [← monomial_mul, ← monomial_mul, ← monomial_mul]
    simp only [blockProduct, List.map_append, List.prod_append, scalar, map_mul]
    ac_rfl
  · intro u hu
    rw [List.mem_singleton] at hu
    exact hu.symm ▸ hb

/-- Every actual coefficient including zero has a bounded expansion for n ≤ 9. -/
theorem ranged_through_nine {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    RangedExpansion n (partitionRows μ) (extendCoeffs (integralSchur μ ν)) := by
  let r := (tableByDegree n).row (partitionRows μ)
  let E := r.entry (partitionRows ν)
  have hr : r.valid n (partitionRows μ) = true := (table_checked hn).valid (table_mem hn μ)
  have he : E.valid n = true := by
    dsimp only [E, Row.entry]
    cases h : r.entries.lookup (partitionRows ν) with
    | none => rfl
    | some e => exact (Row.valid_lookup hr h).2
  simp only [Entry.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
  rw [integralSchur_laurent hn, Row.laurent, Entry.laurent_eq_sum]
  apply RangedExpansion.sum
  intro a ha
  apply RangedExpansion.sum
  intro v hv
  exact RangedExpansion.term _ _ _ (Row.denominator_pos hr) (he.1 a ha) (he.2 v hv).1
    (he.2 v hv).2 (fun _ hb => range_of_mem hn (pair_mem μ ν) hv hb)

end LeanSF.HKOYEPositivity
