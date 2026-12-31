module

public import Papers.HKOYEPositivity.ASEPIdentity
public import Papers.HKOYEPositivity.IntegralUniqueness
public import Papers.HKOYEPositivity.SchurKostka

/-! # Integral representatives before any parameter specialization

The elementary coefficients are evaluated using the independent-parameter
path theorem. The Hall coefficients are recovered by the elementary
transition matrix with its ordinary integral Kostka entries.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

variable {n : ℕ}

/-- The unique integer polynomial lifting the elementary coefficient of J. -/
noncomputable def elementaryPolynomial (μ ν : Nat.Partition n) : Certificate.Poly :=
  let D := YoungDiagram.ofPartition μ
  pathSum (Polynomial.C Polynomial.X) Polynomial.X D wordRow (orbitWords (D.rowLen 0) ν)

/-- A common integral representative for each Schur coordinate. -/
noncomputable def schurPolynomial (μ ν : Nat.Partition n) : Certificate.Poly :=
  ∑ lam : Nat.Partition n, (kostkaNumber ν.conjugate lam : Certificate.Poly) *
    elementaryPolynomial μ lam

theorem elementaryPolynomial_realize (μ ν : Nat.Partition n) :
    Certificate.realize (elementaryPolynomial μ ν) =
      (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ,macdonaldJ_isHomogeneous μ⟩ ν := by
  rw [elementary_pathSum]
  simp only [elementaryPolynomial, map_pathSum]
  simp [Certificate.realize]

theorem elementaryPolynomial_unique (μ ν : Nat.Partition n) :
    ∃! p : Certificate.Poly, Certificate.realize p =
      (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ,macdonaldJ_isHomogeneous μ⟩ ν :=
  ⟨elementaryPolynomial μ ν, elementaryPolynomial_realize μ ν,
    fun _ hp => Certificate.realize_injective (hp.trans (elementaryPolynomial_realize μ ν).symm)⟩

theorem schurPolynomial_realize (μ ν : Nat.Partition n) :
    Certificate.realize (schurPolynomial μ ν) =
      hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) := by
  simp only [schurPolynomial, map_sum, map_mul, map_natCast, elementaryPolynomial_realize,
    integral_schur_kostka]

theorem schurPolynomial_unique (μ ν : Nat.Partition n) :
    ∃! p : Certificate.Poly, Certificate.realize p =
      hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) :=
  ⟨schurPolynomial μ ν, schurPolynomial_realize μ ν,
    fun _ hp => Certificate.representative_unique hp (schurPolynomial_realize μ ν)⟩

theorem schurPolynomial_through_nine (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    schurPolynomial μ ν = Certificate.integralSchur μ ν :=
  (Certificate.representative_iff hn μ ν _).mp (schurPolynomial_realize μ ν)

/-- Evaluation at q=1 retains only the path of length zero. -/
theorem elementaryPolynomial_one (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (elementaryPolynomial μ ν).map (Polynomial.evalRingHom 1) =
      if ν = μ.conjugate then
        ∏ u ∈ D.cells, (1 - (Polynomial.X : Polynomial ℤ) ^ cellHeight D u) else 0 := by
  change Polynomial.mapRingHom (Polynomial.evalRingHom 1) (elementaryPolynomial μ ν) = _
  simp only [elementaryPolynomial, map_pathSum]
  simpa using (pathSum_one (Polynomial.X : Polynomial ℤ) μ ν)

end LeanSF.HKOYEPositivity
