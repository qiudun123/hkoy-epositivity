module

public import SymmetricFunctions.Core.LaurentPolynomials
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.GeomSum

/-! # Supplementary Laurent blocks from an earlier draft

We keep the two indeterminates independent in ℚ[q,q⁻¹][t].
The specialization is a polynomial evaluation, so no pole at q=1
is introduced in constructing the natural polynomial witness.
-/

public section

namespace LeanSF.HKOYEPositivity

open Finset LaurentPolynomial FiniteGeometric

/-- Independent t with rational Laurent coefficients in q. -/
abbrev Bivariate := Polynomial (LaurentPolynomial ℚ)

/-- The bidegree (a,b) is allowed to have a negative first coordinate. -/
@[expose] noncomputable def monomial (a : ℤ) (b : ℕ) : Bivariate :=
  Polynomial.C (T a) * Polynomial.X ^ b

/-- Evaluation t=q^k, retaining q as a Laurent indeterminate. -/
@[expose] noncomputable def specialize (k : ℕ) : Bivariate →+* LaurentPolynomial ℚ :=
  Polynomial.evalRingHom (T (k : ℤ))

/-- Canonical coefficient-preserving inclusion of ℕ[q] into ℚ[q,q⁻¹]. -/
@[expose] noncomputable def natLaurent : Polynomial ℕ →+* LaurentPolynomial ℚ :=
  Polynomial.toLaurent.comp (Polynomial.mapRingHom (Nat.castRingHom ℚ))

/-- The formal variable maps to the degree-one Laurent monomial. -/
theorem natLaurent_X : natLaurent Polynomial.X = T 1 := by
  simp [natLaurent]

/-- A t-power turns into an additive shift in the Laurent exponent. -/
theorem specialize_monomial (k b : ℕ) (a : ℤ) :
    specialize k (monomial a b) = T (a + ↑(k * b)) := by
  simp only [specialize, monomial, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, T_pow, ← T_add]
  rw [Nat.cast_mul, mul_comm (b : ℤ)]

/-- Parameters of one block, including the bound on its largest exponent. -/
structure Block where
  b : ℕ
  c : ℤ
  r : ℕ
  b_pos : 1 ≤ b
  c_lower : -(b : ℤ) ≤ c
  r_pos : 1 ≤ r

/-- A block in the earlier draft. The exponent decreases by one at each factor. -/
@[expose] noncomputable def Block.polynomial (B : Block) : Bivariate :=
  ∏ i ∈ range B.r, (1 - monomial (B.c - (i : ℤ)) B.b)

/-- Product of ordinary q-integers. Reaching exponent zero gives the zero
polynomial even when the remaining Laurent exponents are negative. -/
@[expose] noncomputable def descendingWitness (d : ℤ) (r : ℕ) : Polynomial ℕ :=
  ∏ i ∈ range r, qInteger Polynomial.X (d - (i : ℤ)).toNat

/-- A consecutive string starting at a nonnegative exponent either contains
zero or consists entirely of positive exponents. -/
theorem consecutive (d : ℤ) (hd : 0 ≤ d) (r : ℕ) :
    (∏ i ∈ range r, (1 - T (d - (i : ℤ)))) =
      (1 - T 1) ^ r * natLaurent (descendingWitness d r) := by
  by_cases h : d.toNat < r
  · have hz : d - (d.toNat : ℤ) = 0 := by omega
    have hw : descendingWitness d r = 0 := by
      unfold descendingWitness
      apply Finset.prod_eq_zero (mem_range.mpr h)
      rw [hz]
      simp
    rw [hw, map_zero, mul_zero]
    apply Finset.prod_eq_zero (mem_range.mpr h)
    rw [hz, T_zero, sub_self]
  · unfold descendingWitness
    have hprod : (1 - T 1 : LaurentPolynomial ℚ) ^ r = ∏ _i ∈ range r, (1 - T 1) := by
      rw [Finset.prod_const, card_range]
    rw [map_prod, hprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i hi
    have h₁ : i < r := mem_range.mp hi
    have h₂ : ((d - (i : ℤ)).toNat : ℤ) = d - (i : ℤ) := by omega
    rw [qInteger, map_sum]
    simp only [map_pow, natLaurent_X]
    rw [mul_neg_geom_sum, T_pow, mul_one, h₂]

/-- Single-block specialization as a polynomial identity before division by (1-q)^r. -/
theorem Block.specialize_eq (B : Block) (k : ℕ) (hk : 1 ≤ k) :
    specialize k B.polynomial =
      (1 - T 1) ^ B.r * natLaurent (descendingWitness (↑(k * B.b) + B.c) B.r) := by
  have hb : B.b ≤ k * B.b := Nat.le_mul_of_pos_left B.b hk
  have hc := B.c_lower
  rw [← consecutive _ (by omega), Block.polynomial, map_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [map_sub, map_one, specialize_monomial,
    show B.c - (i : ℤ) + ↑(k * B.b) = (↑(k * B.b) : ℤ) + B.c - i by omega]


/-- Lengths count individual factors, independent of t-degrees. -/
@[expose] def totalLength (blocks : List Block) : ℕ :=
  (blocks.map Block.r).sum

/-- A finite product of blocks, including the empty product. -/
@[expose] noncomputable def blockProduct (blocks : List Block) : Bivariate :=
  (blocks.map Block.polynomial).prod

/-- The product of witnesses is again an ordinary natural polynomial. -/
@[expose] noncomputable def productWitness (k : ℕ) (blocks : List Block) : Polynomial ℕ :=
  (blocks.map fun B => descendingWitness (↑(k * B.b) + B.c) B.r).prod

/-- The exponent of the common factor is the sum of the lengths. -/
theorem specialize_blockProduct (k : ℕ) (hk : 1 ≤ k) (blocks : List Block) :
    specialize k (blockProduct blocks) =
      (1 - T 1) ^ totalLength blocks * natLaurent (productWitness k blocks) := by
  induction blocks with
  | nil => simp [blockProduct, totalLength, productWitness]
  | cons B l ih =>
    change specialize k (B.polynomial * blockProduct l) =
      (1 - T 1) ^ (B.r + totalLength l) *
        natLaurent (descendingWitness (↑(k * B.b) + B.c) B.r * productWitness k l)
    rw [map_mul, B.specialize_eq k hk, ih, pow_add, map_mul, mul_mul_mul_comm]

/-- One summand in the block expansion, with arbitrary integer shift in q and natural
shift in t. A positive coefficient is mandatory even for a single summand. -/
structure BlockTerm (n : ℕ) where
  weight : ℚ
  weight_pos : 0 < weight
  qShift : ℤ
  tShift : ℕ
  blocks : List Block
  length_eq : totalLength blocks = n

/-- The actual bivariate Laurent expression associated to a summand. -/
@[expose] noncomputable def BlockTerm.polynomial {n : ℕ} (s : BlockTerm n) : Bivariate :=
  Polynomial.C (C s.weight) * monomial s.qShift s.tShift * blockProduct s.blocks

/-- The earlier draft's block conjecture in coordinates. The empty list represents zero. -/
@[expose] def HasBlockExpansion (n : ℕ) (E : Bivariate) : Prop :=
  ∃ terms : List (BlockTerm n), E = (terms.map BlockTerm.polynomial).sum

/-- The zero polynomial has a valid expansion in every degree. -/
theorem zero_hasBlockExpansion (n : ℕ) : HasBlockExpansion n 0 :=
  ⟨[], rfl⟩

/-- Removing the common factor from a single term may leave negative
exponents, even though the block product itself contributes none. -/
@[expose] noncomputable def BlockTerm.quotient {n : ℕ} (s : BlockTerm n) (k : ℕ) :
    LaurentPolynomial ℚ :=
  C s.weight * T (s.qShift + ↑(k * s.tShift)) * natLaurent (productWitness k s.blocks)

/-- Specialization of one term for every positive integral k. -/
theorem BlockTerm.specialize_eq {n : ℕ} (s : BlockTerm n) (k : ℕ) (hk : 1 ≤ k) :
    specialize k s.polynomial = (1 - T 1) ^ n * s.quotient k := by
  have hC : specialize k (Polynomial.C (C s.weight)) = C s.weight := by simp [specialize]
  rw [BlockTerm.polynomial, map_mul, map_mul, hC, specialize_monomial,
    specialize_blockProduct k hk, s.length_eq, BlockTerm.quotient, mul_left_comm]

end LeanSF.HKOYEPositivity
