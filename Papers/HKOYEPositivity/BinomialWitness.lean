module

public import Papers.HKOYEPositivity.ResidualDegrees

/-! # Degree bounds and integer witnesses for nondivisibility

An ordinary binomial divisor of a nonzero polynomial lies in its degree
box. An exact polynomial division would induce an integer division at
q=2 and t=65536. We use only this necessary implication.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Statistics

open Polynomial

/-- Sparse signed integer representation with q-degree first. -/
abbrev SignedTerms := List (ℕ × ℕ × ℤ)

/-- The two degree bounds needed to enumerate all possible divisors. -/
theorem factor_degree (b : ℕ) (hb : 0 < b) (e : ℤ) :
    e.natAbs ≤ (exchange (factor b e).poly).natDegree ∧
    b ≤ (factor b e).poly.natDegree := by
  change e.natAbs ≤ (exchange (Polynomial.monomial 0 (Polynomial.monomial (-e).toNat 1) -
      Polynomial.monomial b (Polynomial.monomial e.toNat 1))).natDegree ∧
    b ≤ (Polynomial.monomial 0 (Polynomial.monomial (-e).toNat 1) -
      Polynomial.monomial b (Polynomial.monomial e.toNat 1) : Poly).natDegree
  constructor
  · by_cases h : e = 0
    · simp [h]
    apply le_natDegree_of_ne_zero
    rw [map_sub, exchange_monomial, exchange_monomial, coeff_sub,
      coeff_monomial, coeff_monomial]
    by_cases he : e < 0
    · simp [show (-e).toNat = e.natAbs by omega, show e.toNat ≠ e.natAbs by omega]
    · simp [show (-e).toNat ≠ e.natAbs by omega, show e.toNat = e.natAbs by omega]
  · apply le_natDegree_of_ne_zero
    rw [coeff_sub, coeff_monomial, coeff_monomial]
    simp [hb.ne]

/-- A divisor of a nonzero bounded polynomial lies in the enumerated box. -/
theorem divisor_box {p : Expr} (hp : p.poly ≠ 0) {b : ℕ} (hb : 0 < b) {e : ℤ}
    (h : (factor b e).poly ∣ p.poly) : e.natAbs ≤ p.qDegree ∧ b ≤ p.tDegree := by
  have hx : exchange p.poly ≠ 0 := by
    intro hz
    apply hp
    rw [← exchange_exchange p.poly, hz, map_zero]
  have hd := factor_degree b hb e
  exact ⟨hd.1.trans ((natDegree_le_of_dvd (map_dvd exchange h) hx).trans (bidegree p).1),
    hd.2.trans ((natDegree_le_of_dvd h hp).trans (bidegree p).2)⟩

/-- Test for a nonzero integer remainder at q=2 and t=65536. -/
noncomputable def failsDivision (v : ℤ) (b : ℕ) (e : ℤ) : Bool :=
  decide (v % (factor b e).value 1 16 ≠ 0)

/-- A failed division at the integer point excludes polynomial divisibility. -/
theorem failsDivision_sound {p : Expr} {b : ℕ} {e : ℤ}
    (h : failsDivision (p.value 1 16) b e = true) : ¬ (factor b e).poly ∣ p.poly := by
  intro hdiv
  rw [failsDivision, decide_eq_true_eq, ← Expr.eval_forward, ← Expr.eval_forward] at h
  exact h (Int.emod_eq_zero_of_dvd (map_dvd (atBits 1 16) hdiv))

end LeanSF.HKOYEPositivity.Certificate.Statistics
