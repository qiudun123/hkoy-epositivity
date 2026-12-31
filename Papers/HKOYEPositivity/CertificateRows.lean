module

public import Papers.HKOYEPositivity.Certificate

/-! # Finite integer tables for positive powers

Shapes use row lengths in decreasing order. Each sparse row represents
integer numerators sharing one denominator with the conjugate row.
The checks certify block lengths, support, the hook diagonal and the
power-sum identities with the supplied character columns. -/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- A partition is represented by the list of its positive row lengths. -/
abbrev Shape := List ℕ

/-- Transpose a partition by counting rows reaching each column. -/
@[expose] def transposeShape (μ : Shape) : Shape :=
  (List.range (μ.headD 0)).map fun j => μ.countP fun x => j < x

/-- The usual dominance inequalities on all initial segments. -/
@[expose] def Dominates (μ ν : Shape) : Prop :=
  ∀ k, (ν.take k).sum ≤ (μ.take k).sum

/-- It suffices to test prefixes up to the larger length. -/
@[expose] def dominatesCheck (μ ν : Shape) : Bool :=
  (List.range (max μ.length ν.length + 1)).all fun k => (ν.take k).sum ≤ (μ.take k).sum

/-- Soundness of the finite dominance test. -/
theorem dominates_of_check {μ ν : Shape} (h : dominatesCheck μ ν = true) :
    Dominates μ ν := by
  simp only [dominatesCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  intro k
  by_cases hk : k ≤ max μ.length ν.length
  · exact h k (Nat.lt_succ_of_le hk)
  · have hh := h _ (Nat.lt_succ_self _)
    rw [List.take_of_length_le (le_max_right _ _), List.take_of_length_le (le_max_left _ _)] at hh
    rw [List.take_of_length_le (show ν.length ≤ k by omega),
      List.take_of_length_le (show μ.length ≤ k by omega)]
    exact hh

/-- Missing terms in the sparse table are genuinely zero. -/
@[expose] def emptyEntry : Entry := ⟨[], [], []⟩

/-- A row of integer numerators paired with its positive denominator. -/
structure Row where
  denominator : ℕ
  entries : List (Shape × Entry)

/-- Search a sparse row and return the zero coefficient for any absent shape. -/
@[expose] def Row.entry (r : Row) (ν : Shape) : Entry :=
  (r.entries.lookup ν).getD emptyEntry

/-- Integer coefficient after clearing the row denominator. -/
@[expose] noncomputable def Row.coeff (r : Row) (ν : Shape) : Poly :=
  (r.entry ν).expr.poly

/-- The original coefficient in the rational Laurent ring. -/
@[expose] noncomputable def Row.laurent (r : Row) (ν : Shape) : Bivariate :=
  (r.entry ν).laurent r.denominator

/-- A missing shape has zero integer coefficient. -/
theorem Row.coeff_missing {r : Row} {ν : Shape} (h : r.entries.lookup ν = none) :
    r.coeff ν = 0 := by
  rw [coeff, entry, h, Option.getD_none]
  change (normalizedProduct []).poly * ((Expr.sum []).poly * (Expr.sum []).poly) = _
  simp [Expr.sum_poly]

/-- All stored entries must be valid in the same degree and dominated by the row. -/
@[expose] def Row.valid (r : Row) (n : ℕ) (μ : Shape) : Bool :=
  decide (0 < r.denominator) &&
    r.entries.all fun x => dominatesCheck μ x.1 && x.2.valid n

/-- Nonzero denominator in a checked row. -/
theorem Row.denominator_pos {r : Row} {n : ℕ} {μ : Shape}
    (h : r.valid n μ = true) : 0 < r.denominator :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

/-- A successful lookup in a valid row yields both dominance and a valid entry. -/
theorem Row.valid_lookup {r : Row} {n : ℕ} {μ ν : Shape} {E : Entry}
    (h : r.valid n μ = true) (he : r.entries.lookup ν = some E) :
    Dominates μ ν ∧ E.valid n = true := by
  have hm : (ν, E) ∈ r.entries := by
    obtain ⟨l, s, h₁, _⟩ := List.lookup_eq_some_iff.mp he
    rw [h₁]
    simp
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨dominates_of_check (h.2 _ hm).1, (h.2 _ hm).2⟩

/-- A checked row is triangular, including columns absent from the sparse data. -/
theorem Row.triangular {r : Row} {n : ℕ} {μ ν : Shape}
    (h : r.valid n μ = true) (hn : ¬ Dominates μ ν) : r.coeff ν = 0 := by
  cases he : r.entries.lookup ν with
  | none => exact coeff_missing he
  | some e => exact (hn (valid_lookup h he).1).elim

/-- Positive block expansions for every column in a checked row. -/
theorem Row.expansion {r : Row} {n : ℕ} {μ : Shape}
    (h : r.valid n μ = true) (ν : Shape) :
    HasBlockExpansion n (r.laurent ν) := by
  apply Entry.expansion _ (denominator_pos h)
  rw [entry]
  cases he : r.entries.lookup ν with
  | none => rfl
  | some e => exact (valid_lookup h he).2

/-- Shapes, sparse Schur coefficients, and character columns indexed first
by cycle type, then by Schur shape. -/
structure Table where
  shapes : List Shape
  rows : List (Shape × Row)
  characters : List (Shape × List (Shape × ℤ))

/-- An absent row has denominator zero and therefore cannot pass validation. -/
@[expose] def Table.row (T : Table) (μ : Shape) : Row :=
  (T.rows.lookup μ).getD ⟨0, []⟩

/-- The character coefficient for a cycle type and a Schur shape. -/
@[expose] def Table.chi (T : Table) (ρ ν : Shape) : ℤ :=
  (((T.characters.lookup ρ).getD []).lookup ν).getD 0

/-- Universal integer polynomial for a signed scalar. -/
@[expose] noncomputable def constant (a : ℤ) : Poly :=
  Polynomial.C (Polynomial.C a)

/-- The scalar polynomial carries no q- or t-degree. -/
theorem atom_constant (a : ℤ) : (Expr.atom a 0 0).poly = constant a := by
  rw [constant]
  simp [Expr.atom]

/-- List of arm and upper-leg exponents, one pair per cell. -/
@[expose] def hookExponents (μ : Shape) : List (ℕ × ℕ) :=
  μ.zipIdx.flatMap fun s =>
    (List.range s.1).map fun j =>
      (s.1-j-1, (μ.countP fun x => j < x) - s.2)

/-- The integral-form hook product over the integer coefficient ring. -/
@[expose] noncomputable def hooks (μ : Shape) : Poly :=
  ((hookExponents μ).map fun v =>
    1 - Polynomial.C (Polynomial.X ^ v.1) * Polynomial.X ^ v.2).prod

/-- The factors cancelling a power-sum denominator. -/
@[expose] noncomputable def powerFactors (ρ : Shape) : Poly :=
  (ρ.map fun i => 1 - Polynomial.C (Polynomial.X ^ i)).prod

/-- Polynomial expression for 1 − q^i t^j with ordinary natural powers. -/
@[expose] noncomputable def binomial (i j : ℕ) : Expr :=
  (Expr.atom 1 0 0).sub (Expr.atom 1 i j)

/-- The expression for a single binomial has the prescribed powers. -/
theorem binomial_poly (i j : ℕ) :
    (binomial i j).poly = 1 - Polynomial.C (Polynomial.X ^ i) * Polynomial.X ^ j := by
  simp [binomial, Expr.sub, Expr.atom, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- An expression representing all the factors of the hook product. -/
@[expose] noncomputable def hookExpr (μ : Shape) : Expr :=
  Expr.prod ((hookExponents μ).map fun v => binomial v.1 v.2)

/-- The hook expression computes the genuine hook product. -/
theorem hookExpr_poly (μ : Shape) : (hookExpr μ).poly = hooks μ := by
  simp only [hookExpr, Expr.prod_poly, List.map_map, Function.comp_def, binomial_poly, hooks]

/-- Product of 1 − q^i over parts of the cycle type. -/
@[expose] noncomputable def powerExpr (ρ : Shape) : Expr :=
  Expr.prod (ρ.map fun i => binomial i 0)

/-- Recover the cancelling factors from their expression. -/
theorem powerExpr_poly (ρ : Shape) : (powerExpr ρ).poly = powerFactors ρ := by
  simp only [powerExpr, Expr.prod_poly, List.map_map, Function.comp_def, binomial_poly,
    pow_zero, mul_one, powerFactors]

/-- Sign from the ordinary involution on the power sums. -/
@[expose] def powerSign (n : ℕ) (ρ : Shape) : ℤ :=
  (-1 : ℤ) ^ (n - ρ.length)

/-- The sum of integral Schur coefficients against a character column. -/
@[expose] noncomputable def Table.pairing (T : Table) (μ ρ : Shape) : Poly :=
  (T.shapes.map fun ν => constant (T.chi ρ ν) * (T.row μ).coeff ν).sum

/-- Expression used to certify the sum in the integer coefficient ring. -/
@[expose] noncomputable def Table.pairingExpr (T : Table) (μ ρ : Shape) : Expr :=
  Expr.sum (T.shapes.map fun ν =>
    (Expr.atom (T.chi ρ ν) 0 0).mul ((T.row μ).entry ν).expr)

/-- Agreement between the expression and the explicit sum. -/
theorem Table.pairingExpr_poly (T : Table) (μ ρ : Shape) :
    (T.pairingExpr μ ρ).poly = T.pairing μ ρ := by
  rw [pairingExpr, Expr.sum_poly, List.map_map, pairing]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ν _
  change (Expr.atom (T.chi ρ ν) 0 0).poly * _ = _
  rw [atom_constant]
  rfl

/-- A stride large enough for the row and the product of power-sum factors.
The checker verifies the actual degree bound before using it. -/
@[expose] def stride (μ : Shape) : ℕ :=
  (μ.map fun i => i * (i+1) / 2).sum + 1

/-- The diagonal check clears the same denominator as the entire row. -/
@[expose] noncomputable def Table.diagCheck (T : Table) (μ : Shape) : Bool :=
  ((T.row μ).entry μ).expr.agrees
    ((hookExpr μ).scaleBy (T.row μ).denominator) 96 (stride μ)

/-- The diagonal entry is precisely D times the hook product. -/
theorem Table.diagonal {T : Table} {μ : Shape} (h : T.diagCheck μ = true) :
    (T.row μ).coeff μ = constant (T.row μ).denominator * hooks μ := by
  have he := Expr.eq_of_agrees h
  change (T.row μ).coeff μ =
    (Expr.atom (T.row μ).denominator 0 0).poly * (hookExpr μ).poly at he
  rw [atom_constant, hookExpr_poly] at he
  exact he

/-- Compare character sums for a shape and its conjugate at the same pair
of independent powers of the radix, in opposite variable orders. -/
@[expose] noncomputable def Table.omegaCheck (T : Table) (n : ℕ) (μ ρ : Shape) : Bool :=
  let left := (powerExpr ρ).mul (T.pairingExpr μ ρ)
  let dual := ((powerExpr ρ).mul (T.pairingExpr (transposeShape μ) ρ)).swap
  left.agrees ((Expr.atom (powerSign n ρ) 0 0).mul dual) 96 (stride μ)

/-- A checked identity is an equality over ℤ[q,t], for the supplied character
column. No specialization of the identity remains in its conclusion. -/
theorem Table.omega_eq {T : Table} {n : ℕ} {μ ρ : Shape}
    (h : T.omegaCheck n μ ρ = true) :
    powerFactors ρ * T.pairing μ ρ = constant (powerSign n ρ) *
      exchange (powerFactors ρ * T.pairing (transposeShape μ) ρ) := by
  have he := Expr.eq_of_agrees h
  change (powerExpr ρ).poly * (T.pairingExpr μ ρ).poly =
    (Expr.atom (powerSign n ρ) 0 0).poly * exchange
      ((powerExpr ρ).poly * (T.pairingExpr (transposeShape μ) ρ).poly) at he
  rw [powerExpr_poly, pairingExpr_poly, pairingExpr_poly, atom_constant] at he
  exact he

/-- One row can be checked separately, without unfolding any irrelevant row. -/
@[expose] noncomputable def Table.checkRow (T : Table) (n : ℕ) (μ : Shape) : Bool :=
  (T.row μ).valid n μ &&
  decide ((T.row μ).denominator = (T.row (transposeShape μ)).denominator) &&
  T.diagCheck μ && T.shapes.all (T.omegaCheck n μ)

/-- All the degree-n rows meet the finite certificate checks. -/
@[expose] def Table.Checked (T : Table) (n : ℕ) : Prop :=
  ∀ μ ∈ T.shapes, T.checkRow n μ = true

namespace Table.Checked

variable {T : Table} {n : ℕ} {μ ρ : Shape}

/-- A checked row has only positive-weight terms of the intended length. -/
theorem valid (h : T.Checked n) (hm : μ ∈ T.shapes) : (T.row μ).valid n μ = true := by
  have hw := h μ hm
  simp only [Table.checkRow, Bool.and_eq_true] at hw
  exact hw.1.1.1

/-- The common row denominator is strictly positive. -/
theorem denominator_pos (h : T.Checked n) (hm : μ ∈ T.shapes) :
    0 < (T.row μ).denominator :=
  Row.denominator_pos (h.valid hm)

/-- The exchanged equation uses exactly the same positive denominator. -/
theorem denominator_eq (h : T.Checked n) (hm : μ ∈ T.shapes) :
    (T.row μ).denominator = (T.row (transposeShape μ)).denominator := by
  have hw := h μ hm
  simp only [Table.checkRow, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact hw.1.1.2

/-- Coefficients outside the dominance interval vanish. -/
theorem triangular (h : T.Checked n) (hm : μ ∈ T.shapes) {ν : Shape}
    (hν : ¬ Dominates μ ν) : (T.row μ).coeff ν = 0 :=
  Row.triangular (h.valid hm) hν

/-- The prescribed diagonal of the integral form, with denominator cleared. -/
theorem diagonal (h : T.Checked n) (hm : μ ∈ T.shapes) :
    (T.row μ).coeff μ = constant (T.row μ).denominator * hooks μ := by
  have hw := h μ hm
  simp only [Table.checkRow, Bool.and_eq_true] at hw
  exact Table.diagonal hw.1.2

/-- Every listed cycle type supplies an exact power-sum identity. -/
theorem omega_eq (h : T.Checked n) (hm : μ ∈ T.shapes) (hρ : ρ ∈ T.shapes) :
    powerFactors ρ * T.pairing μ ρ = constant (powerSign n ρ) *
      exchange (powerFactors ρ * T.pairing (transposeShape μ) ρ) := by
  have hw := h μ hm
  simp only [Table.checkRow, Bool.and_eq_true, List.all_eq_true] at hw
  exact Table.omega_eq (hw.2 ρ hρ)

/-- Every coefficient of the candidate table admits a positive block
expansion, including absent columns. -/
theorem expansion (h : T.Checked n) (hm : μ ∈ T.shapes) (ν : Shape) :
    HasBlockExpansion n ((T.row μ).laurent ν) :=
  Row.expansion (h.valid hm) ν

end Table.Checked

end LeanSF.HKOYEPositivity.Certificate
