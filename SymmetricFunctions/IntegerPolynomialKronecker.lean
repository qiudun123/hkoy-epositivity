module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Kronecker substitution over the integers

The outer polynomial variable is t, and each coefficient is a polynomial in q.
A single integer evaluation detects equality if the coefficient ℓ¹ bounds fit in
the chosen radix and each q-degree is smaller than the stride. In particular
no bound on the t-degree is needed. The coefficient estimates below also give
compositional proofs of the hypotheses for expressions built from monomials.
-/

public section

namespace LeanSF.IntegerPolynomialKronecker

open Polynomial Finset

section Weight

variable {R : Type*} [Semiring R]

/-- Sum a nonnegative integer weight over the nonzero coefficients. -/
@[expose] noncomputable def coeffMass (w : R → ℕ) (p : R[X]) : ℕ :=
  p.sum fun _ a => w a

/-- The zero polynomial has empty support. -/
theorem coeffMass_zero (w : R → ℕ) : coeffMass w 0 = 0 :=
  sum_zero_index _

/-- A monomial has exactly the weight of its coefficient if zero has weight zero. -/
theorem coeffMass_monomial {w : R → ℕ} (h₀ : w 0 = 0) (i : ℕ) (a : R) :
    coeffMass w (monomial i a) = w a :=
  sum_monomial_index a (fun _ b => w b) h₀

/-- Each individual coefficient contributes at most the total weight. -/
theorem weight_coeff_le {w : R → ℕ} (h₀ : w 0 = 0) (p : R[X]) (i : ℕ) :
    w (p.coeff i) ≤ coeffMass w p := by
  by_cases h : i ∈ p.support
  · exact single_le_sum (f := fun j => w (p.coeff j)) (fun _ _ => Nat.zero_le _) h
  · have h' : p.coeff i = 0 := by simpa using h
    simp [h', h₀]

/-- A subadditive coefficient weight lifts to a subadditive polynomial weight. -/
theorem coeffMass_add {w : R → ℕ} (h₀ : w 0 = 0)
    (hadd : ∀ a b, w (a + b) ≤ w a + w b) (p q : R[X]) :
    coeffMass w (p + q) ≤ coeffMass w p + coeffMass w q := by
  let f : ℕ → R → ℕ := fun _ a => w a
  have h : ∀ i, f i 0 = 0 := fun _ => h₀
  change (p + q).sum f ≤ p.sum f + q.sum f
  rw [sum_eq_of_subset f h support_add,
      sum_eq_of_subset f h (subset_union_left : p.support ⊆ p.support ∪ q.support),
      sum_eq_of_subset f h (subset_union_right : q.support ⊆ p.support ∪ q.support),
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add]
  exact hadd _ _

/-- Subadditivity for a finite sum of polynomials. -/
theorem coeffMass_sum {w : R → ℕ} (h₀ : w 0 = 0)
    (hadd : ∀ a b, w (a + b) ≤ w a + w b)
    {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    coeffMass w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffMass w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffMass_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (coeffMass_add h₀ hadd _ _).trans (Nat.add_le_add_left ih _)

/-- Submultiplicativity follows by expanding all pairs of monomials. -/
theorem coeffMass_mul {w : R → ℕ} (h₀ : w 0 = 0)
    (hadd : ∀ a b, w (a + b) ≤ w a + w b)
    (hmul : ∀ a b, w (a * b) ≤ w a * w b) (p q : R[X]) :
    coeffMass w (p * q) ≤ coeffMass w p * coeffMass w q := by
  rw [mul_eq_sum_sum]
  refine (coeffMass_sum h₀ hadd _ _).trans ?_
  change _ ≤ (∑ i ∈ p.support, w (p.coeff i)) * (∑ j ∈ q.support, w (q.coeff j))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Polynomial.sum_def, Finset.mul_sum]
  refine (coeffMass_sum h₀ hadd _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [coeffMass_monomial h₀]
  exact hmul _ _

end Weight

/-- The ℓ¹ norm of the coefficient vector of a univariate integer polynomial. -/
@[expose] noncomputable def mass (p : ℤ[X]) : ℕ :=
  coeffMass Int.natAbs p

/-- The ℓ¹ norm of all coefficients of a bivariate integer polynomial. -/
@[expose] noncomputable def mass₂ (p : ℤ[X][X]) : ℕ :=
  coeffMass mass p

/-- The ℓ¹ norm of zero vanishes. -/
theorem mass_zero : mass 0 = 0 := coeffMass_zero _

/-- The univariate coefficient norm is subadditive. -/
theorem mass_add (p q : ℤ[X]) : mass (p + q) ≤ mass p + mass q :=
  coeffMass_add (w := Int.natAbs) rfl Int.natAbs_add_le p q

/-- The univariate coefficient norm is submultiplicative. -/
theorem mass_mul (p q : ℤ[X]) : mass (p * q) ≤ mass p * mass q :=
  coeffMass_mul (w := Int.natAbs) rfl Int.natAbs_add_le
    (fun a b => (Int.natAbs_mul a b).le) p q

/-- The univariate coefficient norm is invariant under negation. -/
theorem mass_neg (p : ℤ[X]) : mass (-p) = mass p := by
  simp only [mass, coeffMass, Polynomial.sum_def, support_neg, coeff_neg, Int.natAbs_neg]

/-- The bivariate coefficient norm is subadditive. -/
theorem mass₂_add (p q : ℤ[X][X]) : mass₂ (p + q) ≤ mass₂ p + mass₂ q :=
  coeffMass_add mass_zero mass_add p q

/-- The bivariate coefficient norm is submultiplicative. -/
theorem mass₂_mul (p q : ℤ[X][X]) : mass₂ (p * q) ≤ mass₂ p * mass₂ q :=
  coeffMass_mul mass_zero mass_add mass_mul p q

/-- The bivariate coefficient norm is invariant under negation. -/
theorem mass₂_neg (p : ℤ[X][X]) : mass₂ (-p) = mass₂ p := by
  simp only [mass₂, coeffMass, Polynomial.sum_def, support_neg, coeff_neg, mass_neg]

/-- An upper bound on the q-degree of each t-coefficient and on their total ℓ¹ norm. -/
@[expose] def Bounded (p : ℤ[X][X]) (d w : ℕ) : Prop :=
  (∀ j, (p.coeff j).natDegree ≤ d) ∧ mass₂ p ≤ w

namespace Bounded

variable {p q : ℤ[X][X]} {d e u v : ℕ}

/-- Both certified bounds can be increased. -/
theorem mono (hp : Bounded p d u) (hd : d ≤ e) (hu : u ≤ v) :
    Bounded p e v :=
  ⟨fun j => (hp.1 j).trans hd, hp.2.trans hu⟩

/-- The zero polynomial admits zero bounds. -/
theorem zero : Bounded 0 0 0 :=
  ⟨fun _ => by simp, (coeffMass_zero mass).le⟩

/-- For a single monomial the t-exponent is unrestricted. -/
theorem monomial (i j : ℕ) (a : ℤ) :
    Bounded (Polynomial.monomial j (Polynomial.monomial i a)) i a.natAbs := by
  constructor
  · intro k
    rw [coeff_monomial]
    split
    · exact natDegree_monomial_le _
    · simp
  · rw [mass₂, coeffMass_monomial mass_zero, mass, coeffMass_monomial (w := Int.natAbs) rfl]

/-- The constant polynomial one has ℓ¹ norm one. -/
theorem one : Bounded 1 0 1 := by
  simpa using monomial 0 0 1

/-- Addition takes the maximum degree bound and adds the norm budgets. -/
theorem add (hp : Bounded p d u) (hq : Bounded q e v) :
    Bounded (p + q) (max d e) (u + v) := by
  refine ⟨?_, (mass₂_add _ _).trans (Nat.add_le_add hp.2 hq.2)⟩
  intro j
  rw [coeff_add]
  exact natDegree_add_le_of_le (hp.1 _) (hq.1 _)

/-- Negation changes neither bound. -/
theorem neg (hp : Bounded p d u) : Bounded (-p) d u := by
  constructor
  · intro j
    simpa only [coeff_neg, natDegree_neg] using hp.1 j
  · rw [mass₂_neg]
    exact hp.2

/-- Subtraction has the same bound as addition. -/
theorem sub (hp : Bounded p d u) (hq : Bounded q e v) :
    Bounded (p - q) (max d e) (u + v) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- Multiplication adds the degree bounds and multiplies the norm bounds. -/
theorem mul (hp : Bounded p d u) (hq : Bounded q e v) :
    Bounded (p * q) (d + e) (u * v) := by
  refine ⟨?_, (mass₂_mul _ _).trans (Nat.mul_le_mul hp.2 hq.2)⟩
  intro j
  rw [coeff_mul]
  generalize antidiagonal j = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact natDegree_add_le_of_degree_le
      (natDegree_mul_le_of_le (hp.1 _) (hq.1 _)) ih

/-- Natural powers multiply the degree bound by the exponent. -/
theorem pow (hp : Bounded p d u) (n : ℕ) :
    Bounded (p ^ n) (n * d) (u ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, pow_succ]
    exact ih.mul hp

/-- Combine a finite sum whose terms share a common degree bound. -/
theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X][X]) (w : ι → ℕ)
    (hf : ∀ i ∈ s, Bounded (f i) d (w i)) :
    Bounded (∑ i ∈ s, f i) d (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero.mono (Nat.zero_le _) le_rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hi := ih fun i h => hf i (mem_insert_of_mem h)
    simpa only [max_self] using (hf a (mem_insert_self _ _)).add hi

/-- Combine a finite product with independent degree and norm bounds. -/
theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X][X]) (D w : ι → ℕ)
    (hf : ∀ i ∈ s, Bounded (f i) (D i) (w i)) :
    Bounded (∏ i ∈ s, f i) (∑ i ∈ s, D i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (mem_insert_self _ _)).mul (ih fun i h => hf i (mem_insert_of_mem h))

end Bounded

/-- A zero integer evaluation forces each coefficient to vanish when all
coefficient magnitudes are smaller than the magnitude of the radix. -/
theorem eq_zero_of_eval_eq_zero {p : ℤ[X]} {b : ℤ}
    (hsmall : ∀ i, (p.coeff i).natAbs < b.natAbs) (hroot : p.eval b = 0) :
    p = 0 := by
  have hb : b ≠ 0 := by
    intro h
    simpa [h] using hsmall 0
  apply Polynomial.ext
  intro i
  rw [coeff_zero]
  induction i generalizing p with
  | zero =>
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (Polynomial.IsRoot.dvd_coeff_zero hroot) (hsmall 0)
  | succ i ih =>
    have h₀ : p.coeff 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (Polynomial.IsRoot.dvd_coeff_zero hroot) (hsmall 0)
    have h' : p.divX.eval b = 0 := by
      have he : eval b (p.divX * X + C (p.coeff 0)) = 0 := by
        rw [divX_mul_X_add, hroot]
      rw [eval_add, eval_mul, eval_X, eval_C, h₀, add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right hb
    rw [← coeff_divX]
    exact ih (fun j => by rw [coeff_divX]; exact hsmall _) h'

/-- Evaluating a univariate polynomial is controlled by its ℓ¹ norm times
the highest allowed power of the radix. -/
theorem natAbs_eval_le {p : ℤ[X]} {b : ℤ} {d : ℕ}
    (hb : 0 < b.natAbs) (hd : p.natDegree ≤ d) :
    (p.eval b).natAbs ≤ mass p * b.natAbs ^ d := by
  rw [eval_eq_sum, Polynomial.sum_def, mass, coeffMass, Polynomial.sum_def, Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hb ((le_natDegree_of_mem_supp _ hi).trans hd))

/-- A single substitution q ↦ b and t ↦ b^stride. -/
@[expose] noncomputable def encode (b : ℤ) (stride : ℕ) : ℤ[X][X] →+* ℤ :=
  eval₂RingHom (evalRingHom b) (b ^ stride)

/-- The encoded value of a coefficient times q^i t^j. -/
theorem encode_monomial (b : ℤ) (stride i j : ℕ) (a : ℤ) :
    encode b stride (monomial j (monomial i a)) = a * b ^ (i + stride * j) := by
  rw [encode, coe_eval₂RingHom, eval₂_monomial, coe_evalRingHom, eval_monomial,
      pow_add, pow_mul, mul_assoc]

/-- If the q-degree and coefficient bounds fit in the chosen encoding,
a zero encoded value certifies the zero bivariate polynomial. -/
theorem Bounded.eq_zero_of_encode_eq_zero {p : ℤ[X][X]} {d w stride : ℕ} {b : ℤ}
    (hp : Bounded p d w) (hd : d < stride) (hw : w < b.natAbs)
    (he : encode b stride p = 0) : p = 0 := by
  have hb : 0 < b.natAbs := lt_of_le_of_lt (Nat.zero_le _) hw
  have hmass (j : ℕ) : mass (p.coeff j) < b.natAbs :=
    lt_of_le_of_lt ((weight_coeff_le mass_zero p j).trans hp.2) hw
  have hmap : p.map (evalRingHom b) = 0 := by
    apply eq_zero_of_eval_eq_zero (b := b ^ stride)
    · intro j
      rw [coeff_map, coe_evalRingHom, Int.natAbs_pow]
      calc
        (eval b (p.coeff j)).natAbs ≤ mass (p.coeff j) * b.natAbs ^ d :=
          natAbs_eval_le hb (hp.1 j)
        _ < b.natAbs * b.natAbs ^ d :=
          Nat.mul_lt_mul_of_pos_right (hmass j) (Nat.pow_pos hb)
        _ = b.natAbs ^ (d + 1) := (pow_succ' _ _).symm
        _ ≤ b.natAbs ^ stride := Nat.pow_le_pow_right hb hd
    · rw [eval_map]
      exact he
  apply Polynomial.ext
  intro j
  rw [coeff_zero]
  apply eq_zero_of_eval_eq_zero (b := b)
  · intro i
    exact lt_of_le_of_lt (weight_coeff_le (w := Int.natAbs) rfl _ i) (hmass j)
  · have h := congrArg (fun f : ℤ[X] => f.coeff j) hmap
    simpa only [coeff_map, coe_evalRingHom, coeff_zero] using h

/-- Kronecker substitution detects equality using one integer comparison.
The strict bound is imposed on the sum of both ℓ¹ budgets, so signed
coefficients cannot hide a difference by carrying into the next place. -/
theorem eq_of_encode_eq {p q : ℤ[X][X]} {d e u v stride : ℕ} {b : ℤ}
    (hp : Bounded p d u) (hq : Bounded q e v)
    (hd : max d e < stride) (hw : u + v < b.natAbs)
    (he : encode b stride p = encode b stride q) : p = q := by
  apply sub_eq_zero.mp
  apply (hp.sub hq).eq_zero_of_encode_eq_zero hd hw
  rw [map_sub, he, sub_self]

end LeanSF.IntegerPolynomialKronecker
