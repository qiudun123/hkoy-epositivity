module

public import HKOY.ChallengeDefs
public import HKOY.SpecializationBridge
public import Papers.HKOYEPositivity.JackVector

/-! # Identification and convergence at every real parameter -/

@[expose] public section

namespace HKOY.Bridge

open Challenge LeanSF LeanSF.HKOYEPositivity LeanSF.SymmetricFunction Filter Topology

variable {n k : ℕ}

theorem real_eval (μ ν : Nat.Partition n) (x y : ℝ) :
    evalAt x y (elementaryPolynomial μ ν) = realElementary μ ν x y :=
  (macdonaldJAt_elementaryPolynomial μ ν x y).symm

theorem jack_iff (μ ν : Nat.Partition n) (a z : ℝ) :
    IsJack μ ν a z ↔ z = (elementaryBasis ℝ n).repr (jackJ μ a) ν := by
  simp only [IsJack, eRep_iff, exists_eq_left, real_eval]
  rw [jackJ_coeff]
  constructor
  · intro h
    exact tendsto_nhds_unique h (jackJ_limit μ ν a)
  · rintro rfl
    exact jackJ_limit μ ν a

theorem hat_iff (μ ν : Nat.Partition n) (hk : 1 ≤ k) (z : ℝ) :
    IsHat μ ν k z ↔ z = (elementaryBasis ℝ n).repr (jackHat μ k) ν := by
  simp only [IsHat, eRep_iff, exists_eq_left, real_eval]
  rw [jackHat_coeff μ ν hk]
  constructor
  · intro h
    exact tendsto_nhds_unique h (jackHat_limit μ ν hk)
  · rintro rfl
    exact jackHat_limit μ ν hk

end HKOY.Bridge
