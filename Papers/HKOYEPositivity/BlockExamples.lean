module

public import Papers.HKOYEPositivity.BlockTable6

/-! # Two supplementary expansions of degree six from an earlier draft

The second formula is a different witness from the one stored in the main
table. The following comparisons take place before specializing q or t.
-/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- The inner indeterminate. -/
@[expose] noncomputable def qVar : Poly := Polynomial.C Polynomial.X

/-- The outer indeterminate. -/
@[expose] noncomputable def tVar : Poly := Polynomial.X

/-- A signed binomial q^i − t. -/
@[expose] noncomputable def qMinusT (i : ℕ) : Expr :=
  (Expr.atom 1 i 0).sub (Expr.atom 1 0 1)

/-- Denotation of a coefficient-one monomial. -/
theorem atom_one_poly (i j : ℕ) :
    (Expr.atom 1 i j).poly = qVar ^ i * tVar ^ j := by
  simp [Expr.atom, qVar, tVar, ← Polynomial.C_mul_X_pow_eq_monomial, map_pow]

/-- Denotation of a signed binomial. -/
theorem qMinusT_poly (i : ℕ) : (qMinusT i).poly = qVar ^ i - tVar := by
  change (Expr.atom 1 i 0).poly - (Expr.atom 1 0 1).poly = _
  rw [atom_one_poly, atom_one_poly, pow_zero, pow_zero, pow_one, one_mul, mul_one]

/-- A binomial in the two named indeterminates. -/
theorem binomial_poly_vars (i j : ℕ) :
    (binomial i j).poly = 1 - qVar ^ i * tVar ^ j := by
  rw [binomial_poly, qVar, tVar, map_pow]

/-- Denotation of an expression product. -/
theorem Expr.mul_poly (p q : Expr) : (p.mul q).poly = p.poly * q.poly := rfl

/-- Denotation of an expression sum. -/
theorem Expr.add_poly (p q : Expr) : (p.add q).poly = p.poly + q.poly := rfl

/-- The three summands of the first displayed bracket. -/
@[expose] noncomputable def formula222 : Expr :=
  let front := (((binomial 0 1).mul (binomial 0 1)).mul (binomial 1 1)).mul (qMinusT 1)
  let a := (((Expr.atom 1 0 0).add (Expr.atom 1 1 1)).add (Expr.atom 1 2 2)).mul (qMinusT 1)
  let b := ((Expr.atom 1 2 1).mul (qMinusT 1)).mul (binomial 0 1)
  let c := ((Expr.atom 1 1 0).mul (binomial 0 2)).mul (binomial 3 2)
  front.mul (((a.mul (qMinusT 2)).add b).add c)

/-- The five summands of the second displayed bracket. -/
@[expose] noncomputable def formula2211 : Expr :=
  let front := ((binomial 0 1).mul (binomial 0 1)).mul (binomial 1 2)
  let a := ((qMinusT 1).mul (qMinusT 2)).mul (binomial 1 1)
  let b := ((Expr.atom 1 1 0).mul ((qMinusT 1).mul (qMinusT 1))).mul (binomial 2 2)
  let c := (((Expr.atom 1 1 0).mul (qMinusT 1)).mul (qMinusT 2)).mul (binomial 0 2)
  let d := (((Expr.atom 1 2 0).mul (qMinusT 1)).mul (qMinusT 2)).mul (binomial 1 2)
  let e := (((Expr.atom 1 2 1).mul (qMinusT 1)).mul (qMinusT 2)).mul (binomial 0 1)
  front.mul ((((a.add b).add c).add d).add e)

/-- First displayed identity over ℤ[q,t]. -/
theorem coeff222 :
    (table6.row [4,2]).coeff [2,2,2] =
      (1-tVar)^2 * (1-qVar*tVar) * (qVar-tVar) *
        ((1+qVar*tVar+qVar^2*tVar^2)*(qVar-tVar)*(qVar^2-tVar)
         + qVar^2*tVar*(qVar-tVar)*(1-tVar)
         + qVar*(1-tVar^2)*(1-qVar^3*tVar^2)) := by
  have h := Expr.eq_of_agrees
    (p := ((table6.row [4,2]).entry [2,2,2]).expr) (q := formula222)
    (bits := 96) (stride := 8) (by decide +kernel)
  rw [Row.coeff, h]
  simp only [formula222, Expr.mul_poly, Expr.add_poly, binomial_poly_vars, qMinusT_poly,
    atom_one_poly, pow_zero, pow_one, one_mul, mul_one, sq]

/-- Second displayed identity over ℤ[q,t]. -/
theorem coeff2211 :
    (table6.row [4,2]).coeff [2,2,1,1] =
      (1-tVar)^2 * (1-qVar*tVar^2) *
        ((qVar-tVar)*(qVar^2-tVar)*(1-qVar*tVar)
         + qVar*(qVar-tVar)^2*(1-qVar^2*tVar^2)
         + qVar*(qVar-tVar)*(qVar^2-tVar)*(1-tVar^2)
         + qVar^2*(qVar-tVar)*(qVar^2-tVar)*(1-qVar*tVar^2)
         + qVar^2*tVar*(qVar-tVar)*(qVar^2-tVar)*(1-tVar)) := by
  have h := Expr.eq_of_agrees
    (p := ((table6.row [4,2]).entry [2,2,1,1]).expr) (q := formula2211)
    (bits := 96) (stride := 8) (by decide +kernel)
  rw [Row.coeff, h]
  simp only [formula2211, Expr.mul_poly, Expr.add_poly, binomial_poly_vars, qMinusT_poly,
    atom_one_poly, pow_zero, pow_one, one_mul, mul_one, sq]

/-- The first common factor and five terms after distributing 1+qt+q²t². -/
@[expose] def displayed222 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 1]⟩, ⟨1, 1, 1, [mkBlock 0 0 1]⟩, ⟨1, 2, 2, [mkBlock 0 0 1]⟩, ⟨1, 2, 1, [mkBlock 0 1 1]⟩, ⟨1, 1, 0, [mkBlock 1 5 0, mkBlock 1 2 0]⟩]⟩

/-- The second common factor and the five terms in the displayed order. -/
@[expose] def displayed2211 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨1, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨1, 2, 0, [mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨1, 2, 1, [mkBlock 0 1 2]⟩]⟩

/-- Every displayed summand in the first formula has total length six. -/
theorem displayed222_expansion : HasBlockExpansion 6 (extendCoeffs formula222.poly) :=
  Entry.expansion_of_agrees (E := displayed222) (D := 1) (bits := 96) (stride := 8)
    (by decide +kernel) (by decide) (by decide +kernel)

/-- Every displayed summand in the second formula has total length six. -/
theorem displayed2211_expansion : HasBlockExpansion 6 (extendCoeffs formula2211.poly) :=
  Entry.expansion_of_agrees (E := displayed2211) (D := 1) (bits := 96) (stride := 8)
    (by decide +kernel) (by decide) (by decide +kernel)

/-- A length-two block with c = −1 accounts for the negative exponent
in the factor (q−t)(q²−t). -/
theorem two_negative_factors :
    extendCoeffs ((qVar - tVar) * (qVar ^ 2 - tVar)) =
      monomial 3 0 * (mkBlock 0 0 1).polynomial := by
  have he : ((qMinusT 1).mul (qMinusT 2)).poly = (normalized (mkBlock 0 0 1)).poly :=
    Expr.eq_of_agrees (bits := 96) (stride := 4) (by decide +kernel)
  rw [Expr.mul_poly, qMinusT_poly, qMinusT_poly, pow_one] at he
  rw [he, extend_normalized, show offset (mkBlock 0 0 1) = 3 by decide +kernel]
  rfl

end LeanSF.HKOYEPositivity.Certificate
