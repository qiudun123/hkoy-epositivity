module

public import Papers.HKOYEPositivity.BinomialWitness
public import Papers.HKOYEPositivity.DivisorGrouping
public import Papers.HKOYEPositivity.ResidualFactors

/-! # Exhausting the admissible divisors before the residual search

A restoration record exhibits the first division, the complete list of
binomials put back, and the match to the existing split equation. The
nondivisibility test explores the entire degree box, using the predecessor
condition only when adding a factor would violate block grouping.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Statistics

/-- The first grouping, restored qᵃ−t factors, and signed part before restoration. -/
structure Initial where
  blocks : List Block
  restored : List ℕ
  signed : SignedTerms

/-- Signed exponent pairs for the restored factors, with vertical degree one. -/
def Initial.putBack (u : Initial) : List (ℤ × ℕ) :=
  u.restored.map fun a => (-(a : ℤ), 1)

/-- The polynomial by which the signed part is multiplied before the search. -/
noncomputable def Initial.restoreProduct (u : Initial) : Expr :=
  Expr.prod (u.putBack.map fun p => factor p.2 p.1)

/-- The initial quotient, keeping the positive factor from the final split. -/
noncomputable def Initial.quotient (u : Initial) (s : Split) : Expr :=
  (multiplier s.positive).mul (sparse u.signed)

/-- The retained and restored factors partition the initial list with
multiplicity, and the signed part agrees after restoring exactly these factors. -/
noncomputable def Initial.checkInitial (u : Initial) (k : Key) (s : Split) : Bool :=
  (divisors u.blocks).all divisorTest &&
  u.restored.all (fun a => decide (0 < a)) &&
  decide ((divisors u.blocks).Perm (divisors (entry k).common ++ u.putBack)) &&
  (u.restoreProduct.mul (sparse u.signed)).agrees (sparse s.signed) 96 64

/-- Exhaust both signs of the q-exponent, with no shape-dependent cutoff. -/
noncomputable def Initial.exhausts (u : Initial) (s : Split) : Bool :=
  let p := u.quotient s
  let v := p.value 1 16
  (List.range p.tDegree).all fun i =>
    (List.range (2*p.qDegree+1)).all fun j =>
      let b := i+1
      let e := (j : ℤ) - p.qDegree
      !(divisorTest (e,b) && canAppend (divisors u.blocks) b e) ||
        failsDivision v b e

/-- Passing the restoration test proves a product identity in ℤ[q,t]. -/
theorem Initial.restore_eq {u : Initial} {k : Key} {s : Split} (h : u.checkInitial k s = true) :
    (normalizedProduct u.blocks).poly * (u.quotient s).poly =
      (normalizedProduct (entry k).common).poly *
        (fromNatural (naturalMultiplier s.positive) * (sparse s.signed).poly) := by
  simp only [checkInitial, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := Expr.eq_of_agrees h.2
  rw [divisors_product, divisors_product,
    (h.1.2.map (fun p => (factor p.2 p.1).poly)).prod_eq, List.map_append,
    List.prod_append, naturalMultiplier_eq, ← he]
  change _ * ((multiplier s.positive).poly * (sparse u.signed).poly) =
    _ * (_ * (u.restoreProduct.poly * (sparse u.signed).poly))
  rw [restoreProduct, Expr.prod_poly, List.map_map]
  simp only [Function.comp_def]
  ac_rfl

/-- The genuine Schur coefficient is the product of all initial factors and
the quotient tested for exhaustion. -/
theorem Initial.initial_eq {n : ℕ} (μ ν : Nat.Partition n) {u : Initial} {s : Split}
    (hk : (shapeKey μ ν, s) ∈ splits) (h : u.checkInitial (shapeKey μ ν) s = true) :
    schurPolynomial μ ν = (normalizedProduct u.blocks).poly * (u.quotient s).poly := by
  rw [u.restore_eq h]
  exact split_remainder μ ν s hk

/-- No additional permitted factor of either sign can divide the initial
quotient while preserving the possibility of grouping all factors into blocks. -/
theorem Initial.exhausted {u : Initial} {s : Split}
    (h : u.exhausts s = true) (hp : (u.quotient s).poly ≠ 0)
    {b : ℕ} {e : ℤ} (hd : divisorTest (e,b) = true)
    {L : List Block} (hg : ((e,b) :: divisors u.blocks).Perm (divisors L)) :
    ¬ (factor b e).poly ∣ (u.quotient s).poly := by
  intro hdiv
  have hb' : 0 < b := (of_decide_eq_true hd).1
  obtain ⟨he,hb⟩ := divisor_box hp hb' hdiv
  let j := (e + (u.quotient s).qDegree).toNat
  have hj : j < 2*(u.quotient s).qDegree+1 := by unfold j; omega
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h (b-1)
    (List.mem_range.mpr (by omega))) j (List.mem_range.mpr hj)
  apply failsDivision_sound _ hdiv
  simpa only [Nat.sub_add_cancel hb', show (j : ℤ) - (u.quotient s).qDegree = e by
    unfold j; omega, hd, canAppend_of_grouped hg, Bool.true_and, Bool.not_true,
    Bool.false_or] using h'

end LeanSF.HKOYEPositivity.Certificate.Statistics
