module

public import Papers.HKOYEPositivity.FullRemainder
public import Papers.HKOYEPositivity.IntegralCoordinates

/-! # Common divisors and the 707 direct expansions

Read each ordinary binomial before grouping it into blocks. Check the
coprimality condition for the first kind and exhibit the remaining polynomial
over the natural numbers for each direct pair. The final identities use the
independent integral Schur coordinate, with the row denominator removed.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Statistics

open Polynomial

/-- Signed horizontal and positive vertical exponents before grouping. -/
def divisors (l : List Block) : List (ℤ × ℕ) :=
  l.flatMap fun B => (List.range B.r).map fun (i : ℕ) => (B.c - (i : ℤ), B.b)

/-- Count binomials individually, including repetitions. -/
theorem divisors_length (l : List Block) : (divisors l).length = totalLength l := by
  simp [divisors, totalLength, List.length_flatMap]

/-- Both kinds of divisor have positive vertical exponent. For a nonnegative
horizontal exponent the two exponents must be relatively prime. -/
def divisorTest (p : ℤ × ℕ) : Bool :=
  decide (0 < p.2 ∧ (p.1 < 0 ∨ Nat.gcd p.1.toNat p.2 = 1))

/-- All of the common factors used in the 900 expansions satisfy the test. -/
theorem divisors_checked :
    selected.all (fun k => (divisors (entry k).common).all divisorTest) = true := by
  decide +kernel

/-- The denominator-cleared residual must have a single constant term
equal to the common denominator, with no residual blocks. -/
def directTest (k : Key) : Bool :=
  let E := entry k
  let D := ((tableByDegree k.1).row k.2.1).denominator
  match E.terms with
  | [⟨a,0,0,[]⟩] => a == D
  | _ => false

/-- The numerical test covers exactly the direct entries counted in split_counts. -/
theorem direct_checked : (selected.filter direct).all directTest = true := by
  decide +kernel

/-- Each common block product is the ordinary product of its individual divisors. -/
theorem divisors_product (l : List Block) :
    (normalizedProduct l).poly =
      ((divisors l).map (fun p => (factor p.2 p.1).poly)).prod := by
  induction l with
  | nil => simp [normalizedProduct, Expr.prod_poly, divisors]
  | cons B l ih =>
    rw [normalizedProduct, Expr.prod_poly] at ih ⊢
    rw [List.map_cons, List.map_cons, List.prod_cons, ih]
    simp only [divisors, List.flatMap_cons, List.map_append, List.prod_append,
      normalized, Expr.prod_poly, List.map_map, Function.comp_def]

/-- The ring homomorphism retaining both indeterminates while adjoining negatives. -/
noncomputable def fromNatural : Polynomial (Polynomial ℕ) →+* Poly :=
  mapRingHom (mapRingHom (Nat.castRingHom ℤ))

/-- The actual positive residual of a direct entry. -/
noncomputable def naturalMultiplier (l : List Power) : Polynomial (Polynomial ℕ) :=
  (l.map fun a => Polynomial.monomial a.t (Polynomial.monomial a.q a.weight)).sum

/-- All weights survive exactly in the integer polynomial. -/
theorem naturalMultiplier_eq (l : List Power) :
    fromNatural (naturalMultiplier l) = (multiplier l).poly := by
  rw [naturalMultiplier, map_list_sum, multiplier, Expr.sum_poly]
  simp [List.map_map, Function.comp_def, fromNatural, Power.expr, Expr.atom]

/-- Every common factor is exactly one of the two stated binomials. -/
theorem common_divisor {k : Key} (hk : k ∈ selected) {p : ℤ × ℕ}
    (hp : p ∈ divisors (entry k).common) :
    let Q := Polynomial.C (Polynomial.X : Polynomial ℤ)
    let T := (Polynomial.X : Poly)
    0 < p.2 ∧
      ((0 ≤ p.1 ∧ Nat.Coprime p.1.toNat p.2 ∧
         (factor p.2 p.1).poly = 1 - Q ^ p.1.toNat * T ^ p.2) ∨
       (0 < (-p.1).toNat ∧
         (factor p.2 p.1).poly = Q ^ (-p.1).toNat - T ^ p.2)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp divisors_checked k hk) p hp
  simp only [divisorTest, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  change (0 ≤ p.1 ∧ _ ∧
    (Polynomial.monomial 0 (Polynomial.monomial (-p.1).toNat 1) -
      Polynomial.monomial p.2 (Polynomial.monomial p.1.toNat 1) : Poly) = _) ∨ _
  by_cases he : 0 ≤ p.1
  · refine Or.inl ⟨he, h.2.resolve_left (not_lt.mpr he), ?_⟩
    simp [show (-p.1).toNat = 0 by omega, ← C_mul_X_pow_eq_monomial]
  · refine Or.inr ⟨by omega, ?_⟩
    change Polynomial.monomial 0 (Polynomial.monomial (-p.1).toNat 1) -
      Polynomial.monomial p.2 (Polynomial.monomial p.1.toNat 1) = _
    simp [show p.1.toNat = 0 by omega, ← C_mul_X_pow_eq_monomial]

/-- Read the direct test as an exact equality, without comparing records by code. -/
theorem direct_terms {k : Key} (hk : k ∈ selected.filter direct) :
    (entry k).terms = [⟨((tableByDegree k.1).row k.2.1).denominator,0,0,[]⟩] := by
  have h := List.all_eq_true.mp direct_checked k hk
  unfold directTest at h
  dsimp only at h
  split at h
  next a he => rw [he, beq_iff_eq.mp h]
  next => contradiction

/-- Cancel the singleton cleared denominator of a direct entry. -/
theorem direct_numerator {k : Key} (hk : k ∈ selected.filter direct) :
    (entry k).expr.poly =
      constant ((tableByDegree k.1).row k.2.1).denominator *
        ((normalizedProduct (entry k).common).poly *
          fromNatural (naturalMultiplier (entry k).scale)) := by
  change (normalizedProduct (entry k).common).poly *
    ((multiplier (entry k).scale).poly *
      (Expr.sum ((entry k).terms.map Residual.expr)).poly) = _
  rw [direct_terms hk, naturalMultiplier_eq, Expr.sum_poly]
  simp only [List.map_singleton, List.sum_singleton]
  change _ * (_ * ((Expr.atom _ 0 0).poly * (normalizedProduct []).poly)) = _
  rw [atom_constant, show (normalizedProduct []).poly = 1 by
    simp only [normalizedProduct, Expr.prod_poly, List.map_nil, List.prod_nil], mul_one]
  ac_rfl

/-- The table key for an actual pair of shapes. -/
def shapeKey {n : ℕ} (μ ν : Nat.Partition n) : Key :=
  (n, partitionRows μ, partitionRows ν)

/-- Remove the positive denominator in an identity of ordinary integer polynomials. -/
theorem cancel_row {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) {R : Poly}
    (h : (entry (shapeKey μ ν)).expr.poly = constant (denom μ) * R) :
    schurPolynomial μ ν = R := by
  have hd : denom μ ≠ 0 :=
    ((table_checked hn).denominator_pos (table_mem hn μ)).ne'
  rw [schurPolynomial_through_nine hn]
  apply mul_left_cancel₀ (show constant (denom μ) ≠ 0 by simp [constant, hd])
  rw [← integralSchur_eq hn]
  exact h

/-- In the direct case the earlier draft's m is zero and the remaining factor
is genuinely in ℕ[q,t]. The equality is with the actual Schur coordinate,
after removal of the row denominator. -/
theorem direct_remainder {n : ℕ} (μ ν : Nat.Partition n)
    (hk : shapeKey μ ν ∈ selected.filter direct) :
    let E := entry (shapeKey μ ν)
    (divisors E.common).length = n ∧
      schurPolynomial μ ν =
        (normalizedProduct E.common).poly * fromNatural (naturalMultiplier E.scale) := by
  obtain ⟨hs,hd⟩ := List.mem_filter.mp hk
  refine ⟨(divisors_length _).trans (of_decide_eq_true hd), ?_⟩
  exact cancel_row (selected_iff.mp hs).2.1 μ ν (direct_numerator hk)

/-- Equivalently, restore the common q-shift and group all n binomials into blocks. -/
theorem direct_grouped {n : ℕ} (μ ν : Nat.Partition n)
    (hk : shapeKey μ ν ∈ selected.filter direct) :
    let E := entry (shapeKey μ ν)
    extendCoeffs (schurPolynomial μ ν) =
      monomial (totalOffset E.common) 0 * blockProduct E.common *
        extendCoeffs (fromNatural (naturalMultiplier E.scale)) := by
  rw [(direct_remainder μ ν hk).2, map_mul, extend_product]

/-- Removing the common divisors gives exactly the asserted positive
and signed factors also for each of the 193 residual decompositions. -/
theorem split_remainder {n : ℕ} (μ ν : Nat.Partition n) (s : Split)
    (hk : (shapeKey μ ν, s) ∈ splits) :
    let E := entry (shapeKey μ ν)
    schurPolynomial μ ν =
      (normalizedProduct E.common).poly *
        (fromNatural (naturalMultiplier s.positive) * (sparse s.signed).poly) := by
  have hs : shapeKey μ ν ∈ residuals := by
    rw [← split_keys]
    exact List.mem_map.mpr ⟨_,hk,rfl⟩
  have he := Split.sound (List.all_eq_true.mp split_valid (shapeKey μ ν,s) hk)
  dsimp only
  rw [naturalMultiplier_eq]
  apply cancel_row (selected_iff.mp (List.mem_filter.mp hs).1).2.1
  rw [he]
  exact mul_left_comm _ _ _

end LeanSF.HKOYEPositivity.Certificate.Statistics
