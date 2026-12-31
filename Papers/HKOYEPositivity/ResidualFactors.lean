module

public import Papers.HKOYEPositivity.DirectResiduals

/-! # Exhaustion of the direct divisions

Every nonzero nonnegative multiplier is strictly positive at (1,1). Both
families of divisors vanish there. This rules out any additional ordinary
binomial after the direct divisions.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Statistics

/-- Every nonzero nonnegative multiplier takes a positive value at unity. -/
theorem multiplier_one (l : List Power) :
    0 < atBits 0 0 (multiplier l).poly ∨ (multiplier l).poly = 0 := by
  induction l with
  | nil => right; simp [multiplier, Expr.sum_poly]
  | cons a l ih =>
    change 0 < atBits 0 0 ((Polynomial.monomial a.t
      (Polynomial.monomial a.q (a.weight : ℤ))) + (multiplier l).poly) ∨
      (Polynomial.monomial a.t (Polynomial.monomial a.q (a.weight : ℤ))) + (multiplier l).poly = 0
    rw [map_add, atBits_monomial]
    simp only [zero_mul, add_zero, Nat.shiftLeft_zero, Nat.cast_one, mul_one]
    rcases ih with h|h
    · left
      exact add_pos_of_nonneg_of_pos (Int.natCast_nonneg _) h
    · by_cases hw : a.weight = 0
      · right; simp [hw, h]
      · left; simpa [h] using (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hw))

/-- The two signed choices of horizontal exponent give factors
qᵃ−tᵇ and 1−qᵃtᵇ that both vanish at (1,1). -/
theorem factor_one (b : ℕ) (e : ℤ) : atBits 0 0 (factor b e).poly = 0 := by
  simp only [factor, Expr.sub, Expr.atom, map_sub, atBits_monomial,
    zero_mul, add_zero, sub_self]

/-- Every selected key gives a nonzero ordinary Schur coordinate. -/
theorem selected_ne_zero {n : ℕ} (μ ν : Nat.Partition n) (hk : shapeKey μ ν ∈ selected) :
    schurPolynomial μ ν ≠ 0 := by
  obtain ⟨_, hn, _, hnz⟩ := selected_iff.mp hk
  intro he
  apply hnz
  apply (schur_zero_iff hn μ ν).mp
  rw [← schurPolynomial_realize, he, map_zero]

/-- The direct residual is positive at unity for every one of the 707 keys. -/
theorem direct_one_pos {n : ℕ} (μ ν : Nat.Partition n)
    (hk : shapeKey μ ν ∈ selected.filter direct) :
    0 < atBits 0 0 (fromNatural (naturalMultiplier (entry (shapeKey μ ν)).scale)) := by
  rw [naturalMultiplier_eq]
  refine (multiplier_one _).resolve_right fun hz => ?_
  apply selected_ne_zero μ ν (List.mem_filter.mp hk).1
  rw [(direct_remainder μ ν hk).2, naturalMultiplier_eq, hz, mul_zero]

/-- No additional divisor of either type can be removed from a direct
remainder, even if one drops the coprimality and grouping conditions. -/
theorem direct_exhausted {n : ℕ} (μ ν : Nat.Partition n)
    (hk : shapeKey μ ν ∈ selected.filter direct) (b : ℕ) (e : ℤ) :
    ¬ (factor b e).poly ∣ fromNatural (naturalMultiplier (entry (shapeKey μ ν)).scale) := by
  rintro ⟨p,hp⟩
  have h := direct_one_pos μ ν hk
  rw [hp, map_mul, factor_one, zero_mul] at h
  exact lt_irrefl _ h

end LeanSF.HKOYEPositivity.Certificate.Statistics
