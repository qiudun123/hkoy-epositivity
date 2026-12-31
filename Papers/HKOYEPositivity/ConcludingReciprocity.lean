module

public import Papers.HKOYEPositivity.NormalizedVector
public import Papers.HKOYEPositivity.WordReduction
public import SymmetricFunctions.Core.MacdonaldEvaluation
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Simultaneous inversion and the symmetry of the normalized coordinates

The hook product gives a monomial factor under simultaneous inversion. We
transport the identity for the integral form through the two-variable polynomial
representative, so that substituting dependent parameters requires no evaluation
of a rational function at a pole.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction LowDegree

variable {n k : ℕ}

/-- The total arm length, excluding the starting box. -/
def armWeight (D : YoungDiagram) : ℕ := ∑ u ∈ D.cells, cellArm D u

/-- Twice the symmetry center. This is defined even for a zero coefficient. -/
def reciprocitySpan (μ : Nat.Partition n) (k : ℕ) : ℕ :=
  let D := YoungDiagram.ofPartition μ
  ∑ u ∈ D.cells, (k * cellHeight D u + cellArm D u - 1)

/-- Each cell contributes a nonnegative exponent for k positive. -/
theorem reciprocitySpan_add (μ : Nat.Partition n) (hk : 1 ≤ k) :
    let D := YoungDiagram.ofPartition μ
    reciprocitySpan μ k + n = k * rowWeight D + armWeight D := by
  let D := YoungDiagram.ofPartition μ
  have hc : ∑ _u ∈ D.cells, 1 = n := by
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    exact YoungDiagram.card_ofPartition μ
  change (∑ u ∈ D.cells, (k * cellHeight D u + cellArm D u - 1)) + n =
    k * rowWeight D + armWeight D
  rw [← hc, ← sum_cellHeight, Finset.mul_sum, armWeight, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel ?_
  have hp : 0 < k * cellHeight D u := Nat.mul_pos hk (cellHeight_pos hu)
  omega

/-- Simultaneous inversion of the genuine Macdonald normalization product. -/
theorem parameterInversion_macdonaldC (μ : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    parameterInversion (macdonaldC μ) =
      (-1)^n * macdonaldC μ *
        ∏ u ∈ D.cells, ((q^cellArm D u)⁻¹ * (t^cellHeight D u)⁻¹) := by
  let D := YoungDiagram.ofPartition μ
  have hc : D.cells.card = n := YoungDiagram.card_ofPartition μ
  have hf (u : ℕ × ℕ) : parameterInversion (hookFactor q t D u) =
      (-1) * hookFactor q t D u * ((q^cellArm D u)⁻¹ * (t^cellHeight D u)⁻¹) := by
    rw [hookFactor, map_sub, map_one, map_mul, map_pow, map_pow,
      parameterInversion_q, parameterInversion_t, inv_pow, inv_pow]
    field_simp [independent_q_ne_zero, show t ≠ 0 from parameter_ne_zero 1]
    ring
  dsimp only
  rw [ASEP.macdonaldC_hooks, map_prod]
  change (∏ u ∈ D.cells, parameterInversion (hookFactor q t D u)) = _
  simp only [hf, Finset.prod_mul_distrib, Finset.prod_const, hc]
  rfl

/-- The inversion formula for the integral form, with all denominators cleared. -/
theorem coefficientInversion_macdonaldJ (μ : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (q^armWeight D * t^rowWeight D) • coefficientInversion (macdonaldJ μ) =
      ((-1 : RationalFunction)^n) • macdonaldJ μ := by
  dsimp only
  rw [macdonaldJ, coefficientInversion_smul, coefficientInversion_macdonaldP,
    parameterInversion_macdonaldC, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    sum_cellHeight, armWeight, smul_smul, smul_smul]
  congr 1
  field_simp [independent_q_ne_zero, show t ≠ 0 from parameter_ne_zero 1]

/-- Evaluation at the two inverted independent parameters realizes the involution. -/
theorem evalParameters_both_inverse (p : ParameterPolynomial) :
    evalParameters q⁻¹ t⁻¹ p = parameterInversion (evalParameters q t p) := by
  rw [evalParameters_independent]
  have hf : (fun i : Fin 2 => (parameter i)⁻¹) = ![q⁻¹,t⁻¹] := by
    funext i
    fin_cases i <;> rfl
  have he := (inverseParametersHom_algebraMap p).symm
  rw [inverseParameterPolynomial, hf] at he
  exact he

/-- Simultaneous inversion introduces at most a common monomial denominator. -/
theorem evalParameters_both_clear (p : ParameterPolynomial) :
    ∃ (m : ℕ) (P : ParameterPolynomial),
      ∀ {R : Type} [Field R] [Algebra ℚ R] (x y : R), x ≠ 0 → y ≠ 0 →
        (x*y)^m * evalParameters x⁻¹ y⁻¹ p = evalParameters x y P := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, MvPolynomial.C c, ?_⟩
    intro R _ _ x y _ _
    simp [evalParameters]
  | add p q hp hq =>
    obtain ⟨m, P, hP⟩ := hp
    obtain ⟨n, Q, hQ⟩ := hq
    let Z : ParameterPolynomial := MvPolynomial.X 0 * MvPolynomial.X 1
    refine ⟨m+n, Z^n * P + Z^m * Q, ?_⟩
    intro R _ _ x y hx hy
    have hZ : evalParameters x y Z = x*y := by
      unfold Z
      rw [map_mul, evalParameters_X, evalParameters_X]
      rfl
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hZ,
      ← hP x y hx hy, ← hQ x y hx hy, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m, P, hP⟩ := hp
    fin_cases i
    · refine ⟨m+1, P * MvPolynomial.X 1, ?_⟩
      intro R _ _ x y hx hy
      rw [map_mul, map_mul, evalParameters_X, evalParameters_X, ← hP x y hx hy, pow_succ]
      change _ * (x*y) * (_ * x⁻¹) = _ * y
      field_simp
    · refine ⟨m+1, P * MvPolynomial.X 0, ?_⟩
      intro R _ _ x y hx hy
      rw [map_mul, map_mul, evalParameters_X, evalParameters_X, ← hP x y hx hy, pow_succ]
      change _ * (x*y) * (_ * y⁻¹) = _ * x
      field_simp

variable {K : Type} [Field K] [Algebra ℚ K]

/-- An identity with inverted parameters extends from the independent pair to
every pair of nonzero values. -/
theorem evalParameters_both_transfer {P U Q : ParameterPolynomial}
    (h : evalParameters q t P = evalParameters q t U * evalParameters q⁻¹ t⁻¹ Q)
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    evalParameters x y P = evalParameters x y U * evalParameters x⁻¹ y⁻¹ Q := by
  obtain ⟨m, A, hA⟩ := evalParameters_both_clear Q
  let Z : ParameterPolynomial := MvPolynomial.X 0 * MvPolynomial.X 1
  have hZ {F : Type} [Field F] [Algebra ℚ F] (x y : F) :
      evalParameters x y Z = x*y := by
    unfold Z
    rw [map_mul, evalParameters_X, evalParameters_X]
    rfl
  have he : Z^m * P = U * A := by
    apply (show Function.Injective (evalParameters q t) by
      rw [evalParameters_independent]; exact polynomialEmbedding_injective)
    rw [map_mul, map_mul, map_pow, hZ,
      ← hA q t independent_q_ne_zero (parameter_ne_zero 1), h, mul_left_comm]
  have hv := congrArg (evalParameters x y) he
  rw [map_mul, map_mul, map_pow, hZ, ← hA x y hx hy] at hv
  apply mul_left_cancel₀ (pow_ne_zero m (mul_ne_zero hx hy))
  rw [mul_left_comm ((x*y)^m) (evalParameters x y U)]
  exact hv

/-- Simultaneous inversion of an elementary coefficient of the integral form.
This includes dependent specializations. -/
theorem elementaryPolynomial_inverse (μ ν : Nat.Partition n) (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    let D := YoungDiagram.ofPartition μ
    (-1)^n * atParameters x y (elementaryPolynomial μ ν) =
      x^armWeight D * y^rowWeight D * atParameters x⁻¹ y⁻¹ (elementaryPolynomial μ ν) := by
  let D := YoungDiagram.ofPartition μ
  let p := Certificate.parameterLift (elementaryPolynomial μ ν)
  let U : ParameterPolynomial := MvPolynomial.X 0 ^ armWeight D * MvPolynomial.X 1 ^ rowWeight D
  have hu {F : Type} [Field F] [Algebra ℚ F] (x y : F) :
      evalParameters x y U = x^armWeight D * y^rowWeight D := by
    unfold U
    rw [map_mul, map_pow, map_pow, evalParameters_X, evalParameters_X]
    rfl
  have hp : evalParameters q t p = (macdonaldJ μ).coeff (partitionExponent ν) := by
    rw [← macdonaldJAt_parameters, macdonaldJAt, mapCoefficients, MvPolynomial.coeff_map,
      macdonaldJPolynomial_elementary]
  have he : evalParameters q t ((-1)^n * p) =
      evalParameters q t U * evalParameters q⁻¹ t⁻¹ p := by
    rw [map_mul, map_pow, map_neg, map_one, hu, evalParameters_both_inverse, hp]
    have h := congrArg (fun f : Symmetric => f.coeff (partitionExponent ν))
      (coefficientInversion_macdonaldJ μ).symm
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, coefficientInversion_apply,
      mapCoefficients, MvPolynomial.coeff_map] at h
    exact h
  have ht := evalParameters_both_transfer he x y hx hy
  rw [map_mul, map_pow, map_neg, map_one, hu] at ht
  dsimp only
  rw [← evalParameters_parameterLift, ← evalParameters_parameterLift,
    RingHom.comp_apply, RingHom.comp_apply]
  exact ht

/-- The normalized natural-coefficient polynomial is invariant under
inversion followed by multiplication by the indicated monomial. -/
theorem positiveElementary_inverse (μ ν : Nat.Partition n) (hk : 1 ≤ k) (x : K)
    (hx : x ≠ 0) (h1 : x ≠ 1) :
    naturalAt x (positiveElementary μ ν hk) =
      x ^ reciprocitySpan μ k * naturalAt x⁻¹ (positiveElementary μ ν hk) := by
  have hi := elementaryPolynomial_inverse μ ν x (x^k)⁻¹ hx (inv_ne_zero (pow_ne_zero _ hx))
  have hr := elementary_cleared x⁻¹ (inv_ne_zero hx) μ ν hk
  rw [inv_pow, inv_pow] at hr
  dsimp only at hi
  rw [inv_pow, ← pow_mul, mul_assoc, hr] at hi
  apply mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr h1))
  apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)))
  rw [← elementary_cleared x hx μ ν hk, mul_left_comm, hi, ← mul_assoc, ← pow_add,
    ← reciprocitySpan_add μ hk, pow_add]
  have hinv : x⁻¹ - 1 = -1 * (x-1) / x := by field_simp; ring
  rw [hinv, div_pow, mul_pow]
  field_simp

/-- The identity in the concluding remarks, on the actual elementary
coordinates of the homogeneous vector F at inverse parameters. -/
theorem normalizedF_reciprocal (μ ν : Nat.Partition n) (hk : 1 ≤ k) (x : K)
    (hx : x ≠ 0) (h1 : x ≠ 1) :
    (elementaryBasis K n).repr (normalizedF μ k x) ν =
      x ^ reciprocitySpan μ k * (elementaryBasis K n).repr (normalizedF μ k x⁻¹) ν := by
  rw [normalizedF_elementary x hx h1 μ ν hk,
    normalizedF_elementary x⁻¹ (inv_ne_zero hx) (by simpa using h1) μ ν hk]
  exact positiveElementary_inverse μ ν hk x hx h1

/-- A reciprocal identity at the independent parameter determines all
coefficients, including the vanishing beyond the span. No degree bound or
nonvanishing assumption on the polynomial is needed. -/
theorem naturalAt_reciprocal_coeff {p : Polynomial ℕ} {d : ℕ}
    (h : naturalAt q p = q^d * naturalAt q⁻¹ p) (j : ℕ) :
    p.coeff j = if j ≤ d then p.coeff (d-j) else 0 := by
  let N := p.natDegree
  have he : Polynomial.X^N * p = ∑ i ∈ p.support,
      Polynomial.C (p.coeff i) * Polynomial.X^(N+d-i) := by
    apply naturalAt_q_injective
    rw [map_mul, map_pow, naturalAt_X, h,
      congrArg (naturalAt q⁻¹) p.as_sum_support_C_mul_X_pow, map_sum, map_sum,
      ← mul_assoc, ← pow_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i ≤ N := Polynomial.le_natDegree_of_mem_supp i hi
    have hc : Polynomial.C (p.coeff i) = (p.coeff i : Polynomial ℕ) :=
      Polynomial.C_eq_natCast _
    rw [map_mul, map_mul, map_pow, map_pow, naturalAt_X, naturalAt_X,
      pow_sub₀ q independent_q_ne_zero (show i ≤ N+d by omega), inv_pow, hc,
      map_natCast, map_natCast]
    ring
  have hc := congrArg (fun f : Polynomial ℕ => f.coeff (j+N)) he
  rw [Polynomial.coeff_X_pow_mul, Polynomial.finsetSum_coeff] at hc
  rw [hc]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split
  · rename_i hj
    rw [Finset.sum_eq_single (d-j)]
    · rw [ite_eq_left (by omega)]
    · intro i hi hne
      have hiN : i ≤ N := Polynomial.le_natDegree_of_mem_supp i hi
      exact ite_eq_right (by omega)
    · intro h0
      simp [Polynomial.notMem_support_iff.mp h0]
  · refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
    omega

/-- Palindromicity as an equality of natural coefficients at every index
in the entire prescribed interval. -/
theorem positiveElementary_reciprocal (μ ν : Nat.Partition n) (hk : 1 ≤ k) (j : ℕ)
    (hj : j ≤ reciprocitySpan μ k) :
    (positiveElementary μ ν hk).coeff j =
      (positiveElementary μ ν hk).coeff (reciprocitySpan μ k - j) := by
  rw [naturalAt_reciprocal_coeff
    (positiveElementary_inverse μ ν hk q independent_q_ne_zero independent_q_ne_one) j, ite_eq_left hj]

/-- Every coordinate vanishes strictly above the specified span. -/
theorem positiveElementary_zero_above (μ ν : Nat.Partition n) (hk : 1 ≤ k) (j : ℕ)
    (hj : reciprocitySpan μ k < j) :
    (positiveElementary μ ν hk).coeff j = 0 := by
  rw [naturalAt_reciprocal_coeff
    (positiveElementary_inverse μ ν hk q independent_q_ne_zero independent_q_ne_one) j,
    ite_eq_right (not_le.mpr hj)]

end LeanSF.HKOYEPositivity
