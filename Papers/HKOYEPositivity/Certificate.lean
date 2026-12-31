module

public import SymmetricFunctions.Core.IntegerPolynomials
public import Papers.HKOYEPositivity.BlockExpansion

/-! # Integer certificates for the earlier draft's positive-block conjecture

A certificate records ordinary integer polynomials. Negative q-exponents
within blocks are cleared factor by factor, and they are restored only when
passing to the Laurent coefficient ring. The degree and norm bounds are
compositional and the equality test uses exact integer arithmetic.
-/

public section

namespace LeanSF.HKOYEPositivity.Certificate

open IntegerPolynomialKronecker

/-- Ordinary bivariate integer polynomials, with q inside and t outside. -/
abbrev Poly := Polynomial (Polynomial ℤ)

/-- Substitute t for q and q for t in the integer coefficient ring. -/
@[expose] noncomputable def exchange : Poly →+* Poly :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom Poly) Polynomial.X)
    (Polynomial.C Polynomial.X)

/-- The exchange sends a q^i t^j term to q^j t^i with the same coefficient. -/
theorem exchange_monomial (a : ℤ) (i j : ℕ) :
    exchange (Polynomial.monomial j (Polynomial.monomial i a)) =
      Polynomial.monomial i (Polynomial.monomial j a) := by
  rw [exchange, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_right_comm]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simp

/-- Exchanging the two variables twice gives the original polynomial. -/
theorem exchange_exchange (p : Poly) : exchange (exchange p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | monomial i a => rw [exchange_monomial, exchange_monomial]

/-- Integer evaluation at powers of two, allowing different shifts for q and t. -/
@[expose] noncomputable def atBits (i j : ℕ) : Poly →+* ℤ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom ((2 : ℤ)^i)) ((2 : ℤ)^j)

/-- Powers of two compose with the stride in the Kronecker substitution. -/
theorem atBits_eq (bits stride : ℕ) :
    atBits bits (bits * stride) = encode ((2 : ℤ)^bits) stride := by
  rw [atBits, pow_mul, encode]

/-- A direct shift evaluates an integer monomial. -/
theorem atBits_monomial (x y : ℕ) (a : ℤ) (i j : ℕ) :
    atBits x y (Polynomial.monomial j (Polynomial.monomial i a)) =
      a * (↑((1 : ℕ) <<< (x*i + y*j)) : ℤ) := by
  rw [atBits, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    Polynomial.coe_evalRingHom, Polynomial.eval_monomial, Nat.shiftLeft_eq, one_mul,
    Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_mul, pow_mul, mul_assoc]

/-- A polynomial together with compositional bounds in both variable orders,
and an evaluator certified for every pair of nonnegative bit shifts. -/
structure Expr where
  poly : Poly
  qDegree : ℕ
  tDegree : ℕ
  budget : ℕ
  value : ℕ → ℕ → ℤ
  forward : Bounded poly qDegree budget
  reverse : Bounded (exchange poly) tDegree budget
  eval_forward : ∀ x y, atBits x y poly = value x y
  eval_reverse : ∀ x y, atBits x y (exchange poly) = value y x

namespace Expr

/-- A signed coefficient times q^i t^j. -/
@[expose] noncomputable def atom (a : ℤ) (i j : ℕ) : Expr where
  poly := Polynomial.monomial j (Polynomial.monomial i a)
  qDegree := i
  tDegree := j
  budget := a.natAbs
  value := fun x y => a * (↑((1 : ℕ) <<< (x*i + y*j)) : ℤ)
  forward := Bounded.monomial i j a
  reverse := by rw [exchange_monomial]; exact Bounded.monomial j i a
  eval_forward := fun x y => atBits_monomial x y a i j
  eval_reverse := by
    intro x y
    rw [exchange_monomial, atBits_monomial, add_comm (x*j)]

/-- Add two certified expressions. -/
@[expose] noncomputable def add (p q : Expr) : Expr where
  poly := p.poly + q.poly
  qDegree := max p.qDegree q.qDegree
  tDegree := max p.tDegree q.tDegree
  budget := p.budget + q.budget
  value := fun x y => p.value x y + q.value x y
  forward := p.forward.add q.forward
  reverse := by rw [map_add]; exact p.reverse.add q.reverse
  eval_forward := by intro x y; rw [map_add, p.eval_forward, q.eval_forward]
  eval_reverse := by intro x y; rw [map_add, map_add, p.eval_reverse, q.eval_reverse]

/-- Subtract two certified expressions. -/
@[expose] noncomputable def sub (p q : Expr) : Expr where
  poly := p.poly - q.poly
  qDegree := max p.qDegree q.qDegree
  tDegree := max p.tDegree q.tDegree
  budget := p.budget + q.budget
  value := fun x y => p.value x y - q.value x y
  forward := p.forward.sub q.forward
  reverse := by rw [map_sub]; exact p.reverse.sub q.reverse
  eval_forward := by intro x y; rw [map_sub, p.eval_forward, q.eval_forward]
  eval_reverse := by intro x y; rw [map_sub, map_sub, p.eval_reverse, q.eval_reverse]

/-- Multiply two certified expressions. -/
@[expose] noncomputable def mul (p q : Expr) : Expr where
  poly := p.poly * q.poly
  qDegree := p.qDegree + q.qDegree
  tDegree := p.tDegree + q.tDegree
  budget := p.budget * q.budget
  value := fun x y => p.value x y * q.value x y
  forward := p.forward.mul q.forward
  reverse := by rw [map_mul]; exact p.reverse.mul q.reverse
  eval_forward := by intro x y; rw [map_mul, p.eval_forward, q.eval_forward]
  eval_reverse := by intro x y; rw [map_mul, map_mul, p.eval_reverse, q.eval_reverse]

/-- Swap q and t in a certified expression. -/
@[expose] noncomputable def swap (p : Expr) : Expr where
  poly := exchange p.poly
  qDegree := p.tDegree
  tDegree := p.qDegree
  budget := p.budget
  value := fun x y => p.value y x
  forward := p.reverse
  reverse := by rw [exchange_exchange]; exact p.forward
  eval_forward := p.eval_reverse
  eval_reverse := by intro x y; rw [exchange_exchange, p.eval_forward]

/-- Exact integer comparison with the bounds checked at the same time. -/
@[expose] noncomputable def agrees (p q : Expr) (bits stride : ℕ) : Bool :=
  decide (max p.qDegree q.qDegree < stride) &&
  decide (p.budget + q.budget < (1 : ℕ) <<< bits) &&
  decide (p.value bits (bits*stride) = q.value bits (bits*stride))

/-- A successful check yields equality of the original two-variable polynomials. -/
theorem eq_of_agrees {p q : Expr} {bits stride : ℕ} (h : p.agrees q bits stride = true) :
    p.poly = q.poly := by
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hw⟩, he⟩ := h
  apply eq_of_encode_eq (b := (2 : ℤ)^bits) p.forward q.forward hd
  · rw [Int.natAbs_pow]
    rw [Nat.shiftLeft_eq, one_mul] at hw
    exact hw
  · rw [← atBits_eq, p.eval_forward, q.eval_forward]
    exact he

/-- Sum an arbitrary list of certified polynomials. -/
@[expose] noncomputable def sum (l : List Expr) : Expr :=
  l.foldr add (atom 0 0 0)

/-- Product over a list, with the constant one for an empty list. -/
@[expose] noncomputable def prod (l : List Expr) : Expr :=
  l.foldr mul (atom 1 0 0)

/-- The polynomial of a sum is the sum of the represented polynomials. -/
theorem sum_poly (l : List Expr) : (sum l).poly = (l.map poly).sum := by
  induction l with
  | nil => simp [sum, atom]
  | cons a l ih =>
    change a.poly + (sum l).poly = _
    rw [ih, List.map_cons, List.sum_cons]

/-- The polynomial of a product is the product of the represented polynomials. -/
theorem prod_poly (l : List Expr) : (prod l).poly = (l.map poly).prod := by
  induction l with
  | nil => simp [prod, atom]
  | cons a l ih =>
    change a.poly * (prod l).poly = _
    rw [ih, List.map_cons, List.prod_cons]

end Expr

/-- A constant rational coefficient in the bivariate Laurent ring. -/
@[expose] noncomputable def scalar (x : ℚ) : Bivariate :=
  Polynomial.C (LaurentPolynomial.C x)

/-- Rational coefficients multiply as constants. -/
theorem scalar_mul (x y : ℚ) : scalar (x * y) = scalar x * scalar y := by
  rw [scalar, scalar, scalar, map_mul, map_mul]

/-- The product of Laurent monomials adds their exponents. -/
theorem monomial_mul (a c : ℤ) (b d : ℕ) :
    monomial a b * monomial c d = monomial (a+c) (b+d) := by
  simp only [monomial, LaurentPolynomial.T_add, map_mul, pow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- Embedding a genuine bivariate monomial respects its two exponents. -/
theorem extend_atom (a : ℤ) (i j : ℕ) :
    extendCoeffs (Expr.atom a i j).poly = scalar (a : ℚ) * monomial i j := by
  change (Polynomial.map intLaurent (Polynomial.monomial j (Polynomial.monomial i a))) = _
  rw [Polynomial.map_monomial]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, intLaurent, RingHom.comp_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
  simp [scalar, monomial, mul_assoc]

/-- Use natural offsets for the three parameters to avoid proof fields
in generated data. This parametrizes precisely b ≥ 1, c ≥ −b, r ≥ 1. -/
@[expose] def mkBlock (b c r : ℕ) : Block where
  b := b + 1
  c := (c : ℤ) - (↑(b+1) : ℤ)
  r := r + 1
  b_pos := Nat.succ_pos _
  c_lower := by omega
  r_pos := Nat.succ_pos _

/-- Clear a single signed exponent without introducing negative q-powers. -/
@[expose] noncomputable def factor (b : ℕ) (e : ℤ) : Expr :=
  (Expr.atom 1 (-e).toNat 0).sub (Expr.atom 1 e.toNat b)

/-- The normalized binomial is the original factor times a monomial. -/
theorem extend_factor (b : ℕ) (e : ℤ) :
    extendCoeffs (factor b e).poly =
      monomial (-e).toNat 0 * (1 - monomial e b) := by
  change extendCoeffs ((Expr.atom 1 (-e).toNat 0).poly - (Expr.atom 1 e.toNat b).poly) = _
  rw [map_sub, extend_atom, extend_atom, mul_sub, mul_one, monomial_mul, zero_add,
    show (↑(-e).toNat : ℤ) + e = ↑e.toNat by omega]
  simp [scalar]

/-- The ordinary integer polynomial carried by one block. -/
@[expose] noncomputable def normalized (B : Block) : Expr :=
  Expr.prod ((List.range B.r).map fun (i : ℕ) => factor B.b (B.c - (i : ℤ)))

/-- The total q-shift required to clear the negative powers in one block. -/
@[expose] def offset (B : Block) : ℕ :=
  ((List.range B.r).map fun (i : ℕ) => (-(B.c - (i : ℤ))).toNat).sum

/-- q-powers multiply by summing their exponents. -/
theorem prod_qShift {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun a => monomial (f a) 0).prod = monomial (l.map f).sum 0 := by
  induction l with
  | nil => simp [monomial]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, monomial_mul, List.map_cons, List.sum_cons,
      Nat.cast_add, zero_add]

/-- Restoring the Laurent coefficient ring recovers the original block. -/
theorem extend_normalized (B : Block) :
    extendCoeffs (normalized B).poly = monomial (offset B) 0 * B.polynomial := by
  rw [normalized, Expr.prod_poly, map_list_prod]
  simp only [List.map_map, Function.comp_def, extend_factor]
  rw [List.prod_map_mul, prod_qShift, Block.polynomial, ← List.toFinset_range,
    List.prod_toFinset _ List.nodup_range]
  rfl

/-- Normalize a product without changing the block partition of its factors. -/
@[expose] noncomputable def normalizedProduct (l : List Block) : Expr :=
  Expr.prod (l.map normalized)

/-- Total monomial correction for an arbitrary product of blocks. -/
@[expose] def totalOffset (l : List Block) : ℕ :=
  (l.map offset).sum

/-- Conversion of a whole product, including the empty product. -/
theorem extend_product (l : List Block) :
    extendCoeffs (normalizedProduct l).poly = monomial (totalOffset l) 0 * blockProduct l := by
  rw [normalizedProduct, Expr.prod_poly, map_list_prod]
  simp only [List.map_map, Function.comp_def, extend_normalized]
  rw [List.prod_map_mul, prod_qShift]
  rfl

/-- A monomial of the common nonnegative multiplier. -/
structure Power where
  q : ℕ
  t : ℕ
  weight : ℕ

/-- One term of the residual sum after clearing denominators. -/
structure Residual where
  weight : ℕ
  q : ℕ
  t : ℕ
  extra : List Block

/-- A sparse coefficient with shared block factors and shared multiplier. -/
structure Entry where
  common : List Block
  scale : List Power
  terms : List Residual

/-- Integer monomial associated with a common multiplier term. -/
@[expose] noncomputable def Power.expr (p : Power) : Expr :=
  Expr.atom p.weight p.q p.t

/-- A weighted monomial times the normalized residual factors. -/
@[expose] noncomputable def Residual.expr (r : Residual) : Expr :=
  (Expr.atom r.weight r.q r.t).mul (normalizedProduct r.extra)

/-- The polynomial with its positive common denominator still cleared. -/
@[expose] noncomputable def Entry.expr (E : Entry) : Expr :=
  (normalizedProduct E.common).mul
    ((Expr.sum (E.scale.map Power.expr)).mul (Expr.sum (E.terms.map Residual.expr)))

/-- The rational Laurent polynomial denoted by an entry with denominator D. -/
@[expose] noncomputable def Entry.laurent (E : Entry) (D : ℕ) : Bivariate :=
  scalar (↑D : ℚ)⁻¹ * extendCoeffs E.expr.poly

/-- Check all input weights and the total number of factors, including the
ones common to every term. Empty sums represent zero. -/
@[expose] def Entry.valid (E : Entry) (n : ℕ) : Bool :=
  E.scale.all (fun a => decide (0 < a.weight)) &&
  E.terms.all (fun r => decide (0 < r.weight) &&
    decide (totalLength (E.common ++ r.extra) = n))

/-- A finite sum of expansions in the same degree is an expansion. -/
theorem sum_expansion {α : Type*} {n : ℕ} (l : List α) (f : α → Bivariate)
    (hf : ∀ a ∈ l, HasBlockExpansion n (f a)) :
    HasBlockExpansion n (l.map f).sum := by
  induction l with
  | nil => exact zero_hasBlockExpansion _
  | cons a l ih =>
    obtain ⟨x, hx⟩ := hf a (List.mem_cons_self ..)
    obtain ⟨y, hy⟩ := ih (fun b h => hf b (List.mem_cons_of_mem _ h))
    exact ⟨x ++ y, by rw [List.map_cons, List.sum_cons, hx, hy, List.map_append, List.sum_append]⟩

/-- A single cross term of the two sums, expressed in the Laurent ring. -/
@[expose] noncomputable def cross (D : ℕ) (l : List Block) (a : Power) (r : Residual) :
    Bivariate :=
  scalar (↑D : ℚ)⁻¹ * (extendCoeffs (normalizedProduct l).poly *
    (extendCoeffs a.expr.poly * extendCoeffs r.expr.poly))

/-- Convert a cross term to a genuine expansion in the earlier draft's blocks. -/
theorem cross_expansion {n D : ℕ} (l : List Block) (a : Power) (r : Residual)
    (hD : 0 < D) (ha : 0 < a.weight) (hr : 0 < r.weight)
    (hn : totalLength (l ++ r.extra) = n) :
    HasBlockExpansion n (cross D l a r) := by
  let s : BlockTerm n := {
    weight := (↑D : ℚ)⁻¹ * (↑a.weight * ↑r.weight)
    weight_pos := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hD))
      (mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hr))
    qShift := ↑(totalOffset l) + (↑a.q + (↑r.q + ↑(totalOffset r.extra)))
    tShift := 0 + (a.t + (r.t + 0))
    blocks := l ++ r.extra
    length_eq := hn }
  refine ⟨[s], ?_⟩
  rw [List.map_singleton, List.sum_singleton, BlockTerm.polynomial, cross, extend_product,
    Power.expr, extend_atom, Residual.expr]
  change _ * (_ * (_ * extendCoeffs
    ((Expr.atom r.weight r.q r.t).poly * (normalizedProduct r.extra).poly))) = _
  rw [map_mul, extend_atom, extend_product, Int.cast_natCast, Int.cast_natCast]
  dsimp only [s]
  rw [← monomial_mul, ← monomial_mul, ← monomial_mul]
  simp only [blockProduct, List.map_append, List.prod_append, scalar, map_mul]
  ac_rfl

/-- The two finite sums distribute into cross terms without any change of weights. -/
theorem Entry.laurent_eq_sum (E : Entry) (D : ℕ) :
    E.laurent D = (E.scale.map fun a => (E.terms.map fun r => cross D E.common a r).sum).sum := by
  rw [laurent, expr]
  change _ * extendCoeffs ((normalizedProduct E.common).poly *
    ((Expr.sum (E.scale.map Power.expr)).poly * (Expr.sum (E.terms.map Residual.expr)).poly)) = _
  rw [map_mul, map_mul, Expr.sum_poly, Expr.sum_poly, map_list_sum, map_list_sum]
  simp only [List.map_map, Function.comp_def, cross]
  simp only [List.sum_map_mul_left, List.sum_map_mul_right]

/-- A well-formed entry supplies positive rational weights and blocks
of the required total length, for every positive common denominator. -/
theorem Entry.expansion {E : Entry} {n D : ℕ}
    (h : E.valid n = true) (hD : 0 < D) :
    HasBlockExpansion n (E.laurent D) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [laurent_eq_sum]
  apply sum_expansion
  intro a ha
  apply sum_expansion
  intro r hr
  exact cross_expansion _ _ _ hD (h.1 a ha) (h.2 r hr).1 (h.2 r hr).2

/-- Multiply by a nonnegative integer constant before testing equality. -/
@[expose] noncomputable def Expr.scaleBy (D : ℕ) (p : Expr) : Expr :=
  (Expr.atom D 0 0).mul p

/-- After extending scalars the integer multiplier is the corresponding rational. -/
theorem Expr.extend_scaleBy (D : ℕ) (p : Expr) :
    extendCoeffs (p.scaleBy D).poly = scalar (↑D) * extendCoeffs p.poly := by
  change extendCoeffs ((Expr.atom D 0 0).poly * p.poly) = _
  rw [map_mul, extend_atom]
  simp [monomial]

/-- An equality in the integer ring descends to the rational Laurent coefficient
statement, even when a nontrivial positive denominator was cleared. -/
theorem Entry.expansion_of_eq {E : Entry} {n D : ℕ} {p : Expr}
    (h : E.valid n = true) (hD : 0 < D) (he : E.expr.poly = (p.scaleBy D).poly) :
    HasBlockExpansion n (extendCoeffs p.poly) := by
  have hs := E.expansion h hD
  have hn : (D : ℚ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
  rw [laurent, he, Expr.extend_scaleBy, ← mul_assoc, ← scalar_mul, inv_mul_cancel₀ hn] at hs
  simpa only [scalar, map_one, one_mul] using hs

/-- Check a positive block certificate for a specified integer expression. -/
theorem Entry.expansion_of_agrees {E : Entry} {n D bits stride : ℕ} {p : Expr}
    (h : E.valid n = true) (hD : 0 < D)
    (he : E.expr.agrees (p.scaleBy D) bits stride = true) :
    HasBlockExpansion n (extendCoeffs p.poly) :=
  expansion_of_eq h hD (Expr.eq_of_agrees he)

/-- A successful check proves positivity simultaneously for every positive k. -/
theorem Entry.positive_of_agrees {E : Entry} {n D bits stride : ℕ} {p : Expr}
    (h : E.valid n = true) (hD : 0 < D)
    (he : E.expr.agrees (p.scaleBy D) bits stride = true) (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : Polynomial ℕ, p.poly.eval (Polynomial.X ^ k) =
      (1 - Polynomial.X) ^ n * w.map (Nat.castRingHom ℤ) :=
  blockExpansion_positive _ (expansion_of_agrees h hD he) k hk

/-- Sparse signed integer terms in q-degree, t-degree, coefficient order. -/
@[expose] noncomputable def sparse (l : List (ℕ × ℕ × ℤ)) : Expr :=
  Expr.sum (l.map fun a => Expr.atom a.2.2 a.1 a.2.1)

end LeanSF.HKOYEPositivity.Certificate
