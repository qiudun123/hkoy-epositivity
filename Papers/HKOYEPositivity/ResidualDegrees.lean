module

public import Papers.HKOYEPositivity.FullRemainder
public import Mathlib.Algebra.Module.Rat

/-! # Degree constraints on the residual search

The top coefficient is evaluated in the other variable to witness its
nonvanishing. The converse bound follows from the expression certificate.
These two tests apply to the target before clearing the positive common
denominator, including all twelve full-remainder equations.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- The earlier draft's separating functions are linear over the rationals. -/
theorem Separation.functional_linear (m : ℕ) (w : Separation.Weights) (c : ℚ)
    (p : Bivariate) :
    Separation.functional m w (c • p) = c • Separation.functional m w p :=
  map_rat_smul (Separation.functional m w) c p

namespace Statistics

open Polynomial

/-- Exchanging the variables transposes the individual integer coefficients. -/
theorem transpose_coeff (p : Poly) (i j : ℕ) :
    ((exchange p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial b p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial a c =>
      rw [exchange_monomial]
      by_cases hi : a = i <;> by_cases hj : b = j <;> simp [coeff_monomial, hi, hj]

/-- The two structural bounds imply ordinary polynomial degree bounds. -/
theorem bidegree (p : Expr) :
    (exchange p.poly).natDegree ≤ p.qDegree ∧ p.poly.natDegree ≤ p.tDegree := by
  constructor
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    ext j
    rw [transpose_coeff, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((p.forward.1 j).trans_lt hi)
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    ext i
    rw [← transpose_coeff, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((p.reverse.1 i).trans_lt hj)

/-- Evaluate a single fiber of the coefficient table at a power of two. -/
def edge (l : List (ℕ × ℕ × ℤ)) (qAxis : Bool) (d : ℕ) : ℤ :=
  (l.map fun a =>
    let i := if qAxis then a.1 else a.2.1
    let j := if qAxis then a.2.1 else a.1
    if i = d then a.2.2 * (256 : ℤ) ^ j else 0).sum

/-- The edge test examines genuine coefficients of the encoded polynomial. -/
theorem edge_eq (l : List (ℕ × ℕ × ℤ)) (d : ℕ) :
    edge l true d = ((exchange (sparse l).poly).coeff d).eval 256 ∧
    edge l false d = ((sparse l).poly.coeff d).eval 256 := by
  induction l with
  | nil => simp [edge, sparse, Expr.sum, Expr.atom]
  | cons a l ih =>
    rcases a with ⟨i,j,c⟩
    have h : (sparse ((i,j,c)::l)).poly =
        Polynomial.monomial j (Polynomial.monomial i c) + (sparse l).poly := rfl
    rw [h, map_add, exchange_monomial, coeff_add, coeff_add, eval_add, eval_add,
      ← ih.1, ← ih.2]
    by_cases hi : i = d <;> by_cases hj : j = d <;>
      simp [coeff_monomial, hi, hj, edge, eval_monomial]

/-- Check that neither bound overestimates the corresponding degree. -/
noncomputable def exactEdges (l : List (ℕ × ℕ × ℤ)) : Bool :=
  decide (edge l true (sparse l).qDegree ≠ 0) &&
  decide (edge l false (sparse l).tDegree ≠ 0)

/-- A nonzero edge value certifies the true degree. -/
theorem exact_degree {l : List (ℕ × ℕ × ℤ)} (h : exactEdges l = true) :
    let p := sparse l
    p.poly ≠ 0 ∧ (exchange p.poly).natDegree = p.qDegree ∧ p.poly.natDegree = p.tDegree := by
  simp only [exactEdges, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := h.1
  have hf := h.2
  rw [(edge_eq _ _).1] at he
  rw [(edge_eq _ _).2] at hf
  refine ⟨fun hp => hf (by simp [hp]), (bidegree _).1.antisymm ?_, (bidegree _).2.antisymm ?_⟩
  · exact le_natDegree_of_ne_zero fun hc => he (by rw [hc, eval_zero])
  · exact le_natDegree_of_ne_zero fun hc => hf (by rw [hc, eval_zero])

/-- Write a positive multiplier as a signed coefficient table. -/
def positiveList (l : List Power) : List (ℕ × ℕ × ℤ) :=
  l.map fun a => (a.q,a.t,a.weight)

/-- The positive multiplier has the same expression in either presentation. -/
theorem positiveList_eq (l : List Power) : sparse (positiveList l) = multiplier l := by
  simp only [sparse, positiveList, List.map_map]
  rfl

/-- Combined test on the target and the individual terms in a residual sum. -/
noncomputable def Split.degreeTest (s : Split) (k : Key) : Bool :=
  exactEdges s.signed && exactEdges (positiveList s.positive) &&
  (entry k).terms.all fun r =>
    decide (r.expr.qDegree ≤ s.target.qDegree ∧ r.expr.tDegree ≤ s.target.tDegree)

/-- Every residual search meets the exact two-variable constraints. -/
theorem degree_tests : splits.all (fun a => a.2.degreeTest a.1) = true := by
  decide +kernel

/-- At every stored residual key, the degree in each variable of each
individual summand is at most that of the unscaled target. -/
theorem residual_bidegree {s : Split} {k : Key} (hk : (k,s) ∈ splits)
    {r : Residual} (hr : r ∈ (entry k).terms) :
    (exchange r.expr.poly).natDegree ≤ (exchange s.target.poly).natDegree ∧
      r.expr.poly.natDegree ≤ s.target.poly.natDegree := by
  have h := List.all_eq_true.mp degree_tests (k,s) hk
  change s.degreeTest k = true at h
  simp only [Split.degreeTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hf := exact_degree h.1.1
  have hp := exact_degree h.1.2
  rw [positiveList_eq] at hp
  have hl : (exchange s.target.poly).natDegree = s.target.qDegree ∧
      s.target.poly.natDegree = s.target.tDegree := by
    rw [Split.target]
    split
    · have he : ∀ p : Poly, p ≠ 0 → exchange p ≠ 0 := by
        intro p hne hx
        exact hne (by rw [← exchange_exchange p, hx, map_zero])
      simp only [Expr.mul, map_mul, natDegree_mul hp.1 hf.1,
        natDegree_mul (he _ hp.1) (he _ hf.1), hp.2.1, hp.2.2, hf.2.1, hf.2.2, and_self]
    · exact hf.2
  rw [hl.1, hl.2]
  exact ⟨(bidegree r.expr).1.trans (h.2 r hr).1, (bidegree r.expr).2.trans (h.2 r hr).2⟩

end Statistics

end LeanSF.HKOYEPositivity.Certificate
