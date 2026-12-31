module

public import SymmetricFunctions.Core.MacdonaldEvaluation
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Cancellation of the two sides of a hook node

The independent row factors to the left and to the right of the chosen
arm reduce to two geometric denominators. Their ratio with the complete
denominator has a natural polynomial witness by the q-Pascal recursion.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Hook

open SymmetricFunction CoefficientField Finset

/-- The product of the first m factors 1−qⁱ starting at i = 1. -/
noncomputable def den (m : ℕ) : RationalFunction :=
  geometricCompleteDenominator RationalFunction q m

/-- No factor of the geometric denominator vanishes over independent parameters. -/
theorem den_ne_zero (m : ℕ) : den m ≠ 0 :=
  geometricCompleteDenominator_ne_zero _ _ (fun i => one_sub_parameter_pow_ne_zero 0 i i.property) _

/-- Add the last factor of the denominator. -/
theorem den_succ (m : ℕ) : den (m+1) = den m * (1-q^(m+1)) :=
  prod_range_succ _ _

/-- The q-Pascal identity produces a natural polynomial for the quotient
with the two lower indices a and b. -/
theorem gaussian_witness (a b : ℕ) :
    ∃ f : Polynomial ℕ, Polynomial.eval₂ (Nat.castRingHom RationalFunction) q f *
      (den a * den b) = den (a+b) := by
  induction a generalizing b with
  | zero =>
    exact ⟨1,by simp [den, geometricCompleteDenominator]⟩
  | succ a ha =>
    induction b with
    | zero =>
      exact ⟨1,by simp [den, geometricCompleteDenominator]⟩
    | succ b hb =>
      obtain ⟨f,hf⟩ := ha (b+1)
      obtain ⟨g,hg⟩ := hb
      refine ⟨f+Polynomial.X^(a+1)*g, ?_⟩
      have h₁ := congrArg (· * (1-q^(a+1))) hf
      have h₂ := congrArg (· * (q^(a+1)*(1-q^(b+1)))) hg
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      have hf' : Polynomial.eval₂ (Nat.castRingHom RationalFunction) q f *
          (den (a+1)*den (b+1)) = den (a+b+1)*(1-q^(a+1)) := by
        rw [show a + (b+1) = a+b+1 by omega] at h₁
        rw [den_succ a, ← h₁]
        ring
      have hg' : q^(a+1)*Polynomial.eval₂ (Nat.castRingHom RationalFunction) q g *
          (den (a+1)*den (b+1)) = den (a+b+1)*(q^(a+1)*(1-q^(b+1))) := by
        rw [show a+1+b = a+b+1 by omega] at h₂
        rw [den_succ b, ← h₂]
        ring
      rw [add_mul, hf', hg', show a+1+(b+1) = a+b+1+1 by omega,
        den_succ (a+b+1), show a+b+1+1 = (a+1)+(b+1) by omega, pow_add q (a+1)]
      ring

/-- The powers of q extracted from the denominator and numerator agree. -/
noncomputable def nodeFactor (m j : ℕ) : RationalFunction :=
  ∏ i ∈ range m, q^(min i j)

/-- All extracted powers are nonzero. -/
theorem nodeFactor_ne_zero (m j : ℕ) : nodeFactor m j ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (show q ≠ 0 from parameter_ne_zero 0))

/-- The left and right halves of the residue denominator give the two
smaller denominators in the q-binomial quotient. -/
theorem node_denominator (m j : ℕ) (hj : j < m) :
    q^j * ∏ i ∈ (range m).erase j, (q^j-q^i) =
      nodeFactor m j * ((-1)^j * (den j * den (m-j-1))) := by
  let f := fun i : ℕ => if i = j then (1 : RationalFunction) else
    if i < j then -(1-q^(j-i)) else 1-q^(i-j)
  have hf : q^j * ∏ i ∈ (range m).erase j, (q^j-q^i) =
      nodeFactor m j * ∏ i ∈ range m, f i := by
    rw [nodeFactor, ← prod_mul_distrib, ← mul_prod_erase (range m)
      (fun i => q ^ min i j * f i) (mem_range.mpr hj)]
    simp only [min_self, f, ite_true, mul_one]
    congr 1
    refine prod_congr rfl ?_
    intro i hi
    have hne := (mem_erase.mp hi).1
    rw [ite_eq_right hne]
    by_cases h : i < j
    · rw [ite_eq_left h, min_eq_left h.le, mul_neg, mul_sub, mul_one,
        ← pow_add, Nat.add_sub_of_le h.le, neg_sub]
    · rw [ite_eq_right h, min_eq_right (le_of_not_gt h), mul_sub, mul_one,
        ← pow_add, Nat.add_sub_of_le (le_of_not_gt h)]
  rw [hf]
  congr 1
  have he : m = j + (1 + (m-j-1)) := by omega
  calc
    _ = (∏ i ∈ range j, f i) * ∏ i ∈ range (1+(m-j-1)), f (j+i) :=
      (congrArg (fun d => ∏ i ∈ range d, f i) he).trans (prod_range_add _ _ _)
    _ = _ := by
      have hL : (∏ i ∈ range j, f i) = (-1)^j * den j := by
        rw [den, geometricCompleteDenominator,
          ← prod_range_reflect (fun i => 1-q^(i+1)) j, show (-1:RationalFunction)^j = ∏ _i ∈ range j, (-1:RationalFunction) by simp,
          ← prod_mul_distrib]
        refine prod_congr rfl ?_
        intro i hi
        have hx := mem_range.mp hi
        simp [f, hx.ne, hx, show j-1-i+1=j-i by omega]
      rw [hL, add_comm 1, prod_range_succ', mul_assoc]
      simp [f, den, geometricCompleteDenominator]

end LeanSF.HKOYEPositivity.Hook
