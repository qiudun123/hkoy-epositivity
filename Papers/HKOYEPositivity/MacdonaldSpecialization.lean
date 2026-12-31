module

public import Papers.HKOYEPositivity.GarsiaTesler
public import Papers.HKOYEPositivity.SortedRows
public import Papers.QtKostka.OriginalNormalization
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # The two Kostka normalizations and specialization on permuted shifted rows

Power sums of the diagram alphabet give one polynomial for every fixed Schur
coordinate after clearing the negative exponents of the two parameters.
The specialization t = q^k therefore depends only on the shifted row multiset.
All coefficient substitutions are made in polynomial representatives.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- The faithful rational-polynomial representative of the modified Kostka coefficient. -/
noncomputable def modifiedKostkaPolynomial {n : ℕ} (τ μ : Nat.Partition n) : ParameterPolynomial :=
  MvPolynomial.map (Nat.castRingHom ℚ) (QtKostka.kostkaPositivity n τ μ).exists.choose

/-- The lift represents the independent modified Schur coordinate. -/
theorem modifiedKostkaPolynomial_spec {n : ℕ} (τ μ : Nat.Partition n) :
    algebraMap ParameterPolynomial RationalFunction (modifiedKostkaPolynomial τ μ) =
      modifiedKostka τ μ :=
  (QtKostka.kostkaPositivity n τ μ).exists.choose_spec

/-- The j-th power sum of the diagram alphabet at independent polynomial parameters. -/
noncomputable def diagramPowerCoordinates (D : YoungDiagram) (j : ℕ+) : ParameterPolynomial :=
  diagramWeightSum ParameterPolynomial (MvPolynomial.X 0 ^ (j : ℕ))
    (MvPolynomial.X 1 ^ (j : ℕ)) D

/-- The genuine polynomial power sums agree with the Adams action on B. -/
theorem diagramPowerCoordinates_spec (D : YoungDiagram) (j : ℕ+) :
    algebraMap ParameterPolynomial RationalFunction (diagramPowerCoordinates D j) =
      adams j (diagramB D) := by
  rw [diagramPowerCoordinates, diagramWeightSum, map_sum, adams_diagramB]
  apply Finset.sum_congr rfl
  intro c _
  simp only [map_mul, map_pow, cellParameterWeight, mul_pow, ← pow_mul]
  rw [Nat.mul_comm (j : ℕ) c.1, Nat.mul_comm (j : ℕ) c.2]
  rfl

/-- The elementary evaluation is the polynomial power-sum evaluation on these coordinates. -/
theorem diagramPowerCoordinates_eval (D : YoungDiagram) (F : SymmetricFunction ParameterPolynomial) :
    diagramEvaluation (MvPolynomial.X 0) (MvPolynomial.X 1) D F =
      MvPolynomial.aeval (diagramPowerCoordinates D)
        ((positivePowerSumAlgEquiv ParameterPolynomial).symm F) := by
  have hh : diagramEvaluation (MvPolynomial.X 0) (MvPolynomial.X 1) D =
      powerEvaluationInto ParameterPolynomial ParameterPolynomial (diagramPowerCoordinates D) := by
    apply powerEvaluationInto_unique
    intro j
    apply polynomialEmbedding_injective
    rw [← diagramEvaluation_map, diagramPowerCoordinates_spec]
    change diagramEvaluation q t D (coefficientBaseChange ParameterPolynomial RationalFunction
      (powerSum ParameterPolynomial j)) = _
    rw [diagramEvaluation_eq_diagramAlphabet, coefficientBaseChange_powerSum]
    exact scalarAlphabet_powerSum _ _
  rw [hh]
  rfl

/-- In the power sums, a single polynomial with coefficients in ℚ[q,t] suffices
after clearing the negative exponents by one fixed power of qt. -/
theorem modifiedKostkaPolynomial_powerSums {n : ℕ} (τ : Nat.Partition n) :
    ∃ (m : ℕ) (P : MvPolynomial ℕ+ ParameterPolynomial), ∀ μ : Nat.Partition n,
      (MvPolynomial.X 0 * MvPolynomial.X 1)^m * modifiedKostkaPolynomial τ μ =
        MvPolynomial.aeval (diagramPowerCoordinates (YoungDiagram.ofPartition μ)) P := by
  obtain ⟨K, ⟨m, F, hF⟩, he⟩ := modifiedKostka_garsiaTesler τ
  let G := MvPolynomial.map (MvPolynomial.map (Int.castRingHom ℚ)) F
  have hG : MvPolynomial.map (algebraMap ParameterPolynomial RationalFunction) G =
      MvPolynomial.C ((q*t)^m) * K := by
    unfold G
    rw [MvPolynomial.map_map]
    exact hF
  refine ⟨m, (positivePowerSumAlgEquiv ParameterPolynomial).symm G, ?_⟩
  intro μ
  rw [← diagramPowerCoordinates_eval]
  apply polynomialEmbedding_injective
  rw [map_mul, modifiedKostkaPolynomial_spec, he, ← diagramEvaluation_map, hG,
    map_pow, map_mul]
  change (q*t)^m * diagramAlphabet (YoungDiagram.ofPartition μ) K =
    diagramEvaluation q t (YoungDiagram.ofPartition μ) _
  rw [diagramEvaluation_eq_diagramAlphabet, map_mul, MvPolynomial.C_eq_smul_one, map_smul,
    map_one (diagramAlphabet _), smul_eq_mul, mul_one]

/-- Under the substitution t = q^k, rearranging the shifted rows preserves every
power-sum generator, with no denominator or nonzero condition needed here. -/
theorem shifted_diagramPowerCoordinates {R : Type*} [CommRing R] [IsDomain R]
    (φ : ParameterPolynomial →+* R) {n k : ℕ}
    (hφ : φ (MvPolynomial.X 1) = φ (MvPolynomial.X 0)^k) (μ ν : Nat.Partition n)
    (e : Equiv.Perm (Fin (n+1))) (he : shifted ν k = shifted μ k ∘ e) (j : ℕ+) :
    φ (diagramPowerCoordinates (YoungDiagram.ofPartition μ) j) =
      φ (diagramPowerCoordinates (YoungDiagram.ofPartition ν) j) := by
  simp only [diagramPowerCoordinates, diagramWeightSum, map_sum, map_mul, map_pow, hφ]
  rw [← pow_mul, Nat.mul_comm k (j : ℕ), pow_mul]
  exact shifted_diagram_eq _ μ ν e he

/-- All modified Schur coordinates agree under a rearrangement of shifted rows
after setting t = q^k at a nonzero value of q. -/
theorem shifted_modifiedKostkaPolynomial {R : Type*} [CommRing R] [IsDomain R]
    (φ : ParameterPolynomial →+* R) {n k : ℕ}
    (hφ : φ (MvPolynomial.X 1) = φ (MvPolynomial.X 0)^k)
    (h0 : φ (MvPolynomial.X 0) ≠ 0) (τ μ ν : Nat.Partition n)
    (e : Equiv.Perm (Fin (n+1))) (he : shifted ν k = shifted μ k ∘ e) :
    φ (modifiedKostkaPolynomial τ μ) = φ (modifiedKostkaPolynomial τ ν) := by
  obtain ⟨m, P, hp⟩ := modifiedKostkaPolynomial_powerSums τ
  have h : φ.comp (MvPolynomial.aeval (R := ParameterPolynomial)
        (diagramPowerCoordinates (YoungDiagram.ofPartition μ))).toRingHom =
      φ.comp (MvPolynomial.aeval (R := ParameterPolynomial)
        (diagramPowerCoordinates (YoungDiagram.ofPartition ν))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    intro i
    change φ (MvPolynomial.aeval (R := ParameterPolynomial)
        (diagramPowerCoordinates (YoungDiagram.ofPartition μ)) (MvPolynomial.X i)) =
      φ (MvPolynomial.aeval (R := ParameterPolynomial)
        (diagramPowerCoordinates (YoungDiagram.ofPartition ν)) (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact shifted_diagramPowerCoordinates φ hφ μ ν e he i
  have hd : φ ((MvPolynomial.X 0 * MvPolynomial.X 1)^m) ≠ 0 := by
    rw [map_pow, map_mul, hφ]
    exact pow_ne_zero _ (mul_ne_zero h0 (pow_ne_zero _ h0))
  apply mul_left_cancel₀ hd
  rw [← map_mul, ← map_mul, hp, hp]
  exact DFunLike.congr_fun h P

/-- A polynomial representative in the two independent parameters, expanded
in the stable Schur basis. -/
noncomputable def modifiedMacdonaldPolynomial {n : ℕ} (μ : Nat.Partition n) :
    SymmetricFunction ParameterPolynomial :=
  ∑ τ : Nat.Partition n, modifiedKostkaPolynomial τ μ • schur ParameterPolynomial τ

/-- Evaluating the modified lift at any pair of parameters amounts to evaluating
the polynomial Schur coordinates one by one. -/
theorem map_modifiedMacdonaldPolynomial {R : Type*} [CommRing R] (φ : ParameterPolynomial →+* R)
    {n : ℕ} (μ : Nat.Partition n) :
    mapCoefficients φ (modifiedMacdonaldPolynomial μ) =
      ∑ τ : Nat.Partition n, φ (modifiedKostkaPolynomial τ μ) • schur R τ := by
  simp only [modifiedMacdonaldPolynomial, map_sum, mapCoefficients_smul, mapCoefficients_schur]

/-- The polynomial lift agrees with the normalized modified Macdonald eigenfunction. -/
theorem modifiedMacdonaldPolynomial_spec {n : ℕ} (μ : Nat.Partition n) :
    mapCoefficients (algebraMap ParameterPolynomial RationalFunction)
      (modifiedMacdonaldPolynomial μ) = modifiedMacdonald μ := by
  rw [map_modifiedMacdonaldPolynomial]
  simp only [modifiedKostkaPolynomial_spec]
  have he := congrArg (fun x : homogeneousSubmodule RationalFunction n => x.val)
    ((schurBasis RationalFunction n).sum_repr (modifiedMacdonaldBasis n μ))
  simp only [Submodule.coe_sum, Submodule.coe_smul, schurBasis_coe] at he
  exact he

/-- Any specialization of the polynomial lift is still homogeneous of the original degree. -/
theorem modifiedMacdonaldPolynomial_specialized_homogeneous {R : Type*} [CommRing R]
    (φ : ParameterPolynomial →+* R) {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (mapCoefficients φ (modifiedMacdonaldPolynomial μ)) n := by
  rw [map_modifiedMacdonaldPolynomial]
  exact (homogeneousSubmodule R n).sum_mem fun τ _ =>
    (homogeneousSubmodule R n).smul_mem _ (schur_isHomogeneous R τ)

/-- The evaluation homomorphism on the polynomial parameter ring. -/
noncomputable def evalParameters {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) :
    ParameterPolynomial →+* R := (MvPolynomial.aeval (R := ℚ) ![x,y]).toRingHom

/-- The images of q and t. -/
theorem evalParameters_X {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) (i : Fin 2) :
    evalParameters x y (MvPolynomial.X i) = ![x,y] i :=
  MvPolynomial.aeval_X _ _

/-- Evaluation at the two independent parameters is the faithful embedding. -/
theorem evalParameters_independent :
    evalParameters q t = algebraMap ParameterPolynomial RationalFunction := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change MvPolynomial.aeval (R := ℚ) ![q,t] (MvPolynomial.C c) = _
    rw [MvPolynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply ℚ ParameterPolynomial RationalFunction c
  intro i
  rw [evalParameters_X]
  change ![q,t] i = parameter i
  fin_cases i <;> rfl

/-- Inverting t in the rational function field agrees with evaluating the polynomial
representative at (q,t⁻¹). -/
theorem evalParameters_inversion (P : ParameterPolynomial) :
    evalParameters q t⁻¹ P = tInversion (evalParameters q t P) := by
  rw [evalParameters_independent]
  have he : Function.update parameter 1 t⁻¹ = ![q,t⁻¹] := by
    funext i
    fin_cases i <;> simp [q]
  have h := (tInversionHom_algebraMap P).symm
  rw [he] at h
  exact h

/-- The modified symmetric function at the given parameter values, evaluated
using the polynomial representative before any specialization. -/
noncomputable def modifiedMacdonaldAt {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (μ : Nat.Partition n) (x y : R) : SymmetricFunction R :=
  mapCoefficients (evalParameters x y) (modifiedMacdonaldPolynomial μ)

/-- The independent parameter instance of the two-variable specialization. -/
theorem modifiedMacdonaldAt_parameters {n : ℕ} (μ : Nat.Partition n) :
    modifiedMacdonaldAt μ q t = modifiedMacdonald μ := by
  rw [modifiedMacdonaldAt, evalParameters_independent, modifiedMacdonaldPolynomial_spec]

/-- The modified symmetric function at t = q^k is unchanged by permuting
the shifted rows, for an arbitrary nonzero specialization of q. -/
theorem shifted_modifiedMacdonaldAt {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    (x : R) (hx : x ≠ 0) {n k : ℕ} (μ ν : Nat.Partition n)
    (e : Equiv.Perm (Fin (n+1))) (he : shifted ν k = shifted μ k ∘ e) :
    modifiedMacdonaldAt μ x (x^k) = modifiedMacdonaldAt ν x (x^k) := by
  let φ := evalParameters x (x^k)
  have hφ (i : Fin 2) : φ (MvPolynomial.X i) = ![x,x^k] i := MvPolynomial.aeval_X _ _
  have h1 : φ (MvPolynomial.X 1) = φ (MvPolynomial.X 0)^k := by rw [hφ, hφ]; rfl
  have h0 : φ (MvPolynomial.X 0) ≠ 0 := by rw [hφ]; exact hx
  unfold modifiedMacdonaldAt
  rw [map_modifiedMacdonaldPolynomial, map_modifiedMacdonaldPolynomial]
  apply Finset.sum_congr rfl
  intro τ _
  exact congrArg (fun a : R => a • schur R τ) (shifted_modifiedKostkaPolynomial φ h1 h0 τ μ ν e he)

/-- Sorting the shifted rows preserves the entire modified function at t = q^k. -/
theorem sigma_modifiedMacdonaldAt {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    (x : R) (hx : x ≠ 0) {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    modifiedMacdonaldAt μ x (x^k) = modifiedMacdonaldAt (sigma μ hk) x (x^k) :=
  shifted_modifiedMacdonaldAt x hx μ _ (Tuple.sort (shifted μ k)) (sigma_shifted μ hk)

/-- A parameter polynomial with t inverted has a single, explicitly clearable
monomial denominator under every nonzero specialization of t. -/
theorem evalParameters_reverse_clear (p : ParameterPolynomial) :
    ∃ (m : ℕ) (P : ParameterPolynomial),
      ∀ {R : Type} [Field R] [Algebra ℚ R] (x y : R), y ≠ 0 →
        y^m * evalParameters x y⁻¹ p = evalParameters x y P := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, MvPolynomial.C c, ?_⟩
    intro R _ _ x y _
    simp [evalParameters]
  | add p q hp hq =>
    obtain ⟨m, P, hP⟩ := hp
    obtain ⟨n, Q, hQ⟩ := hq
    refine ⟨m+n, MvPolynomial.X 1 ^ n * P + MvPolynomial.X 1 ^ m * Q, ?_⟩
    intro R _ _ x y hy
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, evalParameters_X,
      ← hP x y hy, ← hQ x y hy, pow_add]
    change _ = y^n * _ + y^m * _
    ring
  | mul_X p i hp =>
    obtain ⟨m, P, hP⟩ := hp
    fin_cases i
    · refine ⟨m, P * MvPolynomial.X 0, ?_⟩
      intro R _ _ x y hy
      rw [map_mul, map_mul, evalParameters_X, evalParameters_X, ← mul_assoc, hP x y hy]
      rfl
    · refine ⟨m+1, P, ?_⟩
      intro R _ _ x y hy
      rw [map_mul, evalParameters_X, ← hP x y hy, pow_succ]
      change _ * y * (_ * y⁻¹) = _
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hy, mul_one]

/-- Identities between polynomial lifts involving one reversed parameter
extend to every pair of field values with nonzero second coordinate. -/
theorem evalParameters_reverse {P Q : ParameterPolynomial} {r : ℕ}
    (h : evalParameters q t P = t^r * evalParameters q t⁻¹ Q)
    {R : Type} [Field R] [Algebra ℚ R] (x y : R) (hy : y ≠ 0) :
    evalParameters x y P = y^r * evalParameters x y⁻¹ Q := by
  obtain ⟨m, A, hA⟩ := evalParameters_reverse_clear Q
  have he : MvPolynomial.X 1 ^ m * P = MvPolynomial.X 1 ^ r * A := by
    apply (show Function.Injective (evalParameters q t) by
      rw [evalParameters_independent]; exact polynomialEmbedding_injective)
    rw [map_mul, map_mul, map_pow, map_pow, evalParameters_X,
      ← hA q t (parameter_ne_zero 1), h]
    change t^m * _ = t^r * _
    rw [mul_left_comm]
  have hx := congrArg (evalParameters x y) he
  rw [map_mul, map_mul, map_pow, map_pow, evalParameters_X, ← hA x y hy] at hx
  apply mul_left_cancel₀ (pow_ne_zero m hy)
  rw [mul_left_comm (y^m) (y^r)]
  exact hx

/-- The integral row moment in the ordinary normalization counts the zero-based
row indices of all boxes in the diagram. -/
theorem rowMoment_eq_sum_cells {n : ℕ} (μ : Nat.Partition n) :
    QtKostka.rowMoment μ = ∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1 := by
  let D := YoungDiagram.ofPartition μ
  have hf : ∀ c ∈ D.cells, c.1 ∈ Finset.range (partitionLength μ) := by
    intro c hc
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
      (D.up_left_mem (le_refl _) (Nat.zero_le _) hc))
  rw [← Finset.sum_fiberwise_of_maps_to hf (fun c => c.1)]
  change ∑ i : Fin (partitionLength μ), i.val * D.rowLen i.val = _
  rw [Fin.sum_univ_eq_sum_range (fun i => i * D.rowLen i)]
  apply Finset.sum_congr rfl
  intro i _
  change i * D.rowLen i = ∑ c ∈ D.row i, c.1
  rw [YoungDiagram.row_eq_prod]
  simp [Nat.mul_comm]

/-- Evaluating the rational lift of a natural polynomial is ordinary natural-coefficient
evaluation at the very same pair of scalars. -/
theorem evalParameters_natural {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R)
    (p : NaturalParameterPolynomial) :
    evalParameters x y (MvPolynomial.map (Nat.castRingHom ℚ) p) =
      MvPolynomial.eval₂Hom (Nat.castRingHom R) ![x,y] p := by
  have h : (evalParameters x y).comp (MvPolynomial.map (Nat.castRingHom ℚ)) =
      MvPolynomial.eval₂Hom (Nat.castRingHom R) ![x,y] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evalParameters]
    intro i
    rw [RingHom.comp_apply, MvPolynomial.map_X, evalParameters_X, MvPolynomial.eval₂Hom_X']
  exact DFunLike.congr_fun h p

/-- The faithful polynomial representative of the original Kostka coefficient. -/
noncomputable def ordinaryKostkaPolynomial {n : ℕ} (τ μ : Nat.Partition n) : ParameterPolynomial :=
  MvPolynomial.map (Nat.castRingHom ℚ) (QtKostka.originalKostka_positive τ μ).exists.choose

/-- The two polynomial representatives at independent parameters satisfy
the original normalization with only t inverted. -/
theorem ordinaryKostkaPolynomial_spec {n : ℕ} (τ μ : Nat.Partition n) :
    evalParameters q t (ordinaryKostkaPolynomial τ μ) =
      t^(∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) *
        evalParameters q t⁻¹ (modifiedKostkaPolynomial τ μ) := by
  rw [evalParameters_independent, ← rowMoment_eq_sum_cells,
    modifiedKostkaPolynomial, evalParameters_natural]
  exact (QtKostka.originalKostka_positive τ μ).exists.choose_spec

/-- The normalization with inverted t persists at every nonzero t value. -/
theorem ordinaryKostkaPolynomial_eval {n : ℕ} (τ μ : Nat.Partition n)
    {R : Type} [Field R] [Algebra ℚ R] (x y : R) (hy : y ≠ 0) :
    evalParameters x y (ordinaryKostkaPolynomial τ μ) =
      y^(∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) *
        evalParameters x y⁻¹ (modifiedKostkaPolynomial τ μ) :=
  evalParameters_reverse (ordinaryKostkaPolynomial_spec τ μ) x y hy

end LeanSF.HKOYEPositivity
