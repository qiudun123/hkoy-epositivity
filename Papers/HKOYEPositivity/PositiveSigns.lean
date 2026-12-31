module

public import Papers.HKOYEPositivity.CellWeights
public import Papers.HKOYEPositivity.RealObstruction
import Mathlib.Tactic.Ring

/-! # Signs of individual paths at positive powers

The cleared contribution is a monomial times a product of ordinary
q-integers up to the parity of the used cells. Positive real evaluation
of this product proves that the indicated sign is strict.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open FiniteGeometric Finset

/-- Exponent left by the monomial of an exit at t=xᵏ. -/
def positiveShift (k : ℕ) (e : Exit) : ℕ :=
  e.beta + k * (e.epsilon * e.h)

/-- The magnitude polynomial can be constructed over the naturals. -/
def positiveMagnitude {R : Type*} [CommSemiring R] (x : R) (k : ℕ)
    (D : YoungDiagram) (es : List Exit) : R :=
  (∏ u ∈ unused D es, qInteger x (cellArm D u + k * cellHeight D u)) *
    pathWeight (fun e => x ^ positiveShift k e) es

/-- The sign on all exit factors is the parity of their number. -/
theorem exit_sign {R : Type*} [CommRing R] (x : R) (k : ℕ) (es : List Exit) :
    pathWeight (exitFactor x (x^k)) es =
      pathWeight (fun _ => 1-x) es *
        ((-1 : R)^es.length * pathWeight (fun e => x ^ positiveShift k e) es) := by
  induction es with
  | nil => simp [pathWeight]
  | cons e es ih =>
    simp only [pathWeight, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    rw [ih, positiveShift, pow_add x, pow_mul x, pow_succ, exitFactor]
    ring

/-- A retained hook gives a positive q-integer after extracting 1−x. -/
theorem hook_sign {R : Type*} [CommRing R] (x : R) (k : ℕ) (D : YoungDiagram) (u : ℕ × ℕ) :
    hookFactor x (x^k) D u =
      (1-x)*qInteger x (cellArm D u+k*cellHeight D u) := by
  rw [qInteger, mul_neg_geom_sum, pow_add, pow_mul, hookFactor]

/-- The signed elementary formula in Section 6 holds in polynomial form without division,
with the sign determined by the cardinality of the actual set of used boxes. -/
theorem Trace.positive_power {R : Type*} [CommRing R] (x : R) (k : ℕ)
    {D : YoungDiagram} {b : Bool} {m : ℕ} {W : Columns} {es : List Exit}
    (p : Trace b m W es) (s : Profile D m W) :
    pathTerm x (x^k) D es =
      (1-x)^D.card * ((-1 : R)^(used es).card * positiveMagnitude x k D es) := by
  have hu : (used es).card = es.length := by
    rw [used, List.toFinset_card_of_nodup p.nodup, List.length_map]
  have hx : (1-x)^D.card = ∏ _u ∈ D.cells, (1-x) := (prod_const _).symm
  rw [hu, hx, p.split_prod s, pathTerm, positiveMagnitude, exit_sign]
  simp only [hook_sign, prod_mul_distrib]
  ring

/-- Every q-integer of positive length is strictly positive at positive real x. -/
theorem geometric_pos {x : ℝ} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    0 < qInteger x d := by
  apply Finset.sum_pos (fun i _ => pow_pos hx i)
  exact ⟨0,mem_range.mpr hd⟩

/-- The magnitude is strictly positive at every positive real x for k ≥ 1. -/
theorem magnitude_pos {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k)
    (D : YoungDiagram) (es : List Exit) : 0 < positiveMagnitude x k D es := by
  refine mul_pos (Finset.prod_pos ?_) ?_
  · intro u hu
    exact geometric_pos hx (Nat.add_pos_right _ (Nat.mul_pos hk (cellHeight_pos (mem_sdiff.mp hu).1)))
  · induction es with
    | nil => exact one_pos
    | cons e es ih => exact mul_pos (pow_pos hx _) ih

/-- The actual quotient has the asserted strict sign at every positive real x ≠ 1. -/
theorem Trace.strict_sign {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    {D : YoungDiagram} {b : Bool} {m : ℕ} {W : Columns} {es : List Exit}
    (p : Trace b m W es) (s : Profile D m W) :
    0 < (-1 : ℝ)^(used es).card * (pathTerm x (x^k) D es / (1-x)^D.card) := by
  rw [p.positive_power x k s, mul_div_cancel_left₀ _
    (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h1))), ← mul_assoc, ← mul_pow, neg_mul_neg,
    mul_one, one_pow, one_mul]
  exact magnitude_pos hx hk D es

/-- The polynomial underlying the magnitude has nonnegative integer coefficients.
The sign of each coefficient can therefore also be read before evaluation. -/
theorem Trace.signed_polynomial (k : ℕ)
    {D : YoungDiagram} {b : Bool} {m : ℕ} {W : Columns} {es : List Exit}
    (p : Trace b m W es) (s : Profile D m W) :
    ∃ f : Polynomial ℕ, pathTerm (Polynomial.X : Polynomial ℤ) (Polynomial.X^k) D es =
      (1-Polynomial.X)^D.card * ((-1 : Polynomial ℤ)^(used es).card *
        f.map (Nat.castRingHom ℤ)) := by
  refine ⟨positiveMagnitude Polynomial.X k D es, ?_⟩
  rw [p.positive_power _ _ s]
  have h : (positiveMagnitude Polynomial.X k D es).map (Nat.castRingHom ℤ) =
      positiveMagnitude Polynomial.X k D es := by
    change Polynomial.mapRingHom (Nat.castRingHom ℤ) _ = _
    simp only [positiveMagnitude, qInteger, pathWeight, map_mul, map_prod, map_sum,
      map_list_prod, List.map_map, Function.comp_def, map_pow]
    simp
  rw [h]

end LeanSF.HKOYEPositivity
