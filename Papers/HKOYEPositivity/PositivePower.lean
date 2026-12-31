module

public import Papers.HKOYEPositivity.CertificateShape

/-! # Haglund's conjecture (2) and the earlier draft's supplementary block conjecture

We specialize an integral polynomial representative of the Schur coordinate.
A witness for the quotient is an identity with denominator cleared, including
the removable value at q=1. Neither unrestricted conjecture is assumed.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- The earlier draft's block conjecture for a single pair of partitions. -/
def BlockCase {n : ℕ} (μ ν : Nat.Partition n) : Prop :=
  ∃ p : Certificate.Poly,
    Certificate.realize p = hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ∧
    HasBlockExpansion n (extendCoeffs p)

/-- The quotient identity in Haglund's conjecture (2) for one pair and one exponent.
The positivity hypothesis on the exponent is imposed by the conjecture. -/
def HaglundCase {n : ℕ} (μ ν : Nat.Partition n) (k : ℕ) : Prop :=
  ∃ p : Certificate.Poly,
    Certificate.realize p = hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ∧
    ∃ w : Polynomial ℕ, p.eval (Polynomial.X ^ k) =
      (1 - Polynomial.X) ^ n * w.map (Nat.castRingHom ℤ)

/-- Haglund's conjecture (2), open without restrictions on the partitions. -/
def HaglundConjecture : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n) (k : ℕ), 1 ≤ k → HaglundCase μ ν k

/-- The earlier draft's block conjecture, open in general. -/
def BlockConjecture : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n), BlockCase μ ν

/-- The block criterion gives Haglund's conjecture (2) for this pair and all positive k. -/
theorem BlockCase.haglund {n : ℕ} {μ ν : Nat.Partition n} (h : BlockCase μ ν)
    (k : ℕ) (hk : 1 ≤ k) : HaglundCase μ ν k := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp, blockExpansion_positive p he k hk⟩

/-- The earlier draft's block conjecture implies Haglund's conjecture (2). -/
theorem BlockConjecture.haglund (h : BlockConjecture) : HaglundConjecture :=
  fun μ ν k hk => (h μ ν).haglund k hk

end LeanSF.HKOYEPositivity
