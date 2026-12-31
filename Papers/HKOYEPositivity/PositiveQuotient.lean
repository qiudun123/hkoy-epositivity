module

public import Papers.HKOYEPositivity.NormalizedVector
public import Papers.HKOYEPositivity.PositivePower
public import Papers.HKOYEPositivity.PositiveSigns
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # The actual positive-power quotient

Identify the integral polynomial formulation with the original field statement.
The signed path sum is valid for all parameters. Its individual terms need
not have nonnegative coefficients.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction LowDegree

variable {n k : ℕ}

/-- View a univariate integral polynomial in the independent parameter field. -/
noncomputable def integerAtQ : Polynomial ℤ →+* RationalFunction :=
  Certificate.realize.comp Polynomial.C

theorem integerAtQ_injective : Function.Injective integerAtQ :=
  Certificate.realize_injective.comp Polynomial.C_injective

theorem integerAtQ_X : integerAtQ Polynomial.X = q := by
  simp [integerAtQ, Certificate.realize]

theorem integerAtQ_nat (p : Polynomial ℕ) :
    integerAtQ (p.map (Nat.castRingHom ℤ)) = naturalAt q p := by
  have h : integerAtQ.comp (Polynomial.mapRingHom (Nat.castRingHom ℤ)) = naturalAt q := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [integerAtQ_X, naturalAt_X]
  exact DFunLike.congr_fun h p

theorem integerAtQ_specialize (p : Certificate.Poly) (k : ℕ) :
    integerAtQ (p.eval (Polynomial.X^k)) = atParameters q (q^k) p := by
  have h : integerAtQ.comp (Polynomial.evalRingHom (Polynomial.X^k)) =
      atParameters q (q^k) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact Subsingleton.elim _ _
      · simp [atParameters, integerAtQ_X]
    · simp [atParameters, integerAtQ_X]
  exact DFunLike.congr_fun h p

/-- Haglund's conjecture (2) in the original quotient formulation. -/
theorem haglund_iff (μ ν : Nat.Partition n) (k : ℕ) :
    HaglundCase μ ν k ↔ ∃ w : Polynomial ℕ, naturalAt q w =
      hallForm RationalFunction (macdonaldJAt μ q (q^k)) (schur RationalFunction ν) /
        (1-q)^n := by
  have hn : (1-q)^n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr independent_q_ne_one.symm)
  constructor
  · rintro ⟨p,hp,w,hw⟩
    refine ⟨w, ?_⟩
    rw [eq_div_iff hn, macdonaldJAt_schur μ ν _ _ p hp, ← integerAtQ_specialize, hw,
      map_mul, map_pow, map_sub, map_one, integerAtQ_X, integerAtQ_nat, mul_comm]
  · rintro ⟨w,hw⟩
    refine ⟨schurPolynomial μ ν, schurPolynomial_realize μ ν, w, integerAtQ_injective ?_⟩
    rw [integerAtQ_specialize, map_mul, map_pow, map_sub, map_one, integerAtQ_X, integerAtQ_nat,
      ← macdonaldJAt_schurPolynomial, hw, mul_div_cancel₀ _ hn]

theorem haglund_quotient_through_nine {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : Polynomial ℕ, naturalAt q w =
      hallForm RationalFunction (macdonaldJAt μ q (q^k)) (schur RationalFunction ν) /
        (1-q)^n := by
  apply (haglund_iff μ ν k).mp
  exact haglund_through_nine hn μ ν k hk

/-- Signed sum of the normalized positive-power paths. -/
noncomputable def signedElementary {K : Type} [Field K]
    (μ ν : Nat.Partition n) (x : K) (k : ℕ) : K :=
  ((pairPaths μ ν).map fun p => (-1 : K)^(used p.2).card *
    positiveMagnitude x k (YoungDiagram.ofPartition μ) p.2).sum

theorem signedElementary_cleared {K : Type} [Field K]
    (μ ν : Nat.Partition n) (x : K) (k : ℕ) :
    atParameters x (x^k) (elementaryPolynomial μ ν) = (1-x)^n * signedElementary μ ν x k := by
  rw [elementaryPolynomial_eval, pathSum, signedElementary, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨w,es⟩ hp
  simpa only [YoungDiagram.card_ofPartition] using
    Trace.positive_power x k (mem_orbitPaths.mp hp).2
      (initialColumns_profile (YoungDiagram.ofPartition μ) (wordRow w))

theorem signedSchur_quotient (μ ν : Nat.Partition n) (k : ℕ) :
    hallForm RationalFunction (macdonaldJAt μ q (q^k)) (schur RationalFunction ν) /
      (1-q)^n = ∑ ρ : Nat.Partition n, (kostkaNumber ν.conjugate ρ : RationalFunction) *
        signedElementary μ ρ q k := by
  rw [div_eq_iff (pow_ne_zero n (sub_ne_zero.mpr independent_q_ne_one.symm)),
    macdonaldJAt_schurPolynomial, schurPolynomial, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [map_mul, map_natCast, signedElementary_cleared, mul_comm ((1-q)^n), mul_assoc]

end LeanSF.HKOYEPositivity
