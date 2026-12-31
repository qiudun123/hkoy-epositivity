module

public import SymmetricFunctions.Core.MacdonaldEvaluation
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Row evaluation and the hook coordinates of the integral form

The product of two differences 1−t and 1−qᵈ is a scaled version of the
product of the corresponding reciprocal differences. The t inversion in
the normalization of J then gives an evaluation on a single virtual
difference. Only hooks survive that evaluation.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Hook

open SymmetricFunction CoefficientField

/-- The hook with j cells to the right of the corner. -/
def shape {n : ℕ} (j : Fin n) : Nat.Partition n := hookPartition n j.rev.val j.rev.isLt

/-- The width of a hook is one more than its horizontal arm. -/
theorem shape_width {n : ℕ} (j : Fin n) :
    partitionLength (shape j).conjugate = j.val+1 := by
  have he := hookPartition_rows n j.rev.val j.rev.isLt
  rw [partitionRow_ofFn] at he
  have h0 := congrArg (fun l : List ℕ => l[0]?.getD 0) he
  rw [List.getElem?_eq_getElem (by rw [he]; simp), Option.getD_some, YoungDiagram.get_rowLens] at h0
  simp only [List.getElem?_cons_zero, Option.getD_some] at h0
  rw [partitionLength, partitionDiagram_conjugate, YoungDiagram.colLen_transpose, shape, h0]
  simp only [Fin.val_rev]
  omega

/-- Every nonempty hook has one of the indicated arms. -/
theorem exists_shape {n : ℕ} (μ : Nat.Partition n) (hμ : IsHookPartition μ) :
    ∃ j : Fin n, μ = shape j := by
  have hl := LeanSF.partitionLength_le_degree μ
  have hp := hμ.1
  let r : Fin n := ⟨partitionLength μ-1,by omega⟩
  refine ⟨r.rev, ?_⟩
  simp only [shape, Fin.rev_rev]
  exact hμ.eq_hookPartition _ (by dsimp only [r]; omega)

/-- Evaluation on 1−u extracts precisely the hook coordinates of any
homogeneous vector, including hooks of arm zero. -/
theorem difference_sum {n : ℕ} {f : Symmetric} (hf : IsHomogeneous f n)
    (hn : 0 < n) (u : RationalFunction) :
    oneMinusLetter RationalFunction u f = ∑ j : Fin n,
      hallForm RationalFunction f (schur RationalFunction (shape j)) *
        ((1-u)*(-u)^j.rev.val) := by
  classical
  have h := congrArg (fun x : homogeneousSubmodule RationalFunction n =>
    oneMinusLetter RationalFunction u x.val)
    ((schurBasis RationalFunction n).sum_repr ⟨f,hf⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, schurBasis_coe, map_sum, map_smul,
    smul_eq_mul] at h
  rw [← h, ← Finset.sum_filter_of_ne (p := IsHookPartition) (by
    intro μ _ hne
    by_contra hn'
    exact hne (by rw [oneMinusLetter_schur_nonhook _ _ μ hn hn', mul_zero]))]
  symm
  refine Finset.sum_bij (fun j _ => shape j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hookPartition_isHook ..⟩
  · intro j _ k _ he
    exact Fin.ext (Nat.add_right_cancel ((shape_width j).symm.trans
      ((congrArg (fun μ => partitionLength μ.conjugate) he).trans (shape_width k))))
  · intro μ hμ
    obtain ⟨j,rfl⟩ := exists_shape μ (Finset.mem_filter.mp hμ).2
    exact ⟨j,Finset.mem_univ _,rfl⟩
  intro j _
  rw [oneMinusLetter_schur_hook _ _ (shape j) (hookPartition_isHook n j.rev.val j.rev.isLt)
    (partitionLength_hookPartition n j.rev.val j.rev.isLt)]
  rw [(hallForm_isSymm RationalFunction).eq]
  exact congrArg (· * _) (hallForm_schur_eq_schurCoeff RationalFunction n (shape j) ⟨f,hf⟩)

/-- The diagram alphabet of a row after multiplication by M. -/
theorem row_alphabet (d : ℕ) :
    M * partitionB (Nat.Partition.indiscrete d) = (1-t)*(1-q^d) := by
  rw [partitionB, partitionDiagram_indiscrete, diagramB_rectangle]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
  rw [← mul_neg_geom_sum, M, mul_left_comm, mul_assoc]

/-- Invert both differences simultaneously, so the scaling is an ordinary
letter and works for every homogeneous symmetric function. -/
theorem row_evaluation {n : ℕ} {f : Symmetric} (hf : IsHomogeneous f n) (d : ℕ) :
    scalarAlphabet (M * partitionB (Nat.Partition.indiscrete d)) f =
      (t*q^d)^n * oneMinusLetter RationalFunction (q^d)⁻¹ (oneMinusInvertedT f) := by
  have h : scalarAlphabet ((1-t)*(1-q^d)) =
      ((oneMinusLetter RationalFunction (q^d)⁻¹).comp oneMinusInvertedT.toAlgHom).comp
        (degreeScale RationalFunction (t*q^d)) := by
    apply power_algHom_ext
    intro k
    simp only [scalarAlphabet_powerSum, map_mul, map_sub, map_one, adams_t, map_pow, adams_q,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, degreeScale_powerSum, map_smul,
      oneMinusInvertedT_powerSum, oneMinusLetter_powerSum, smul_eq_mul, mul_pow,
      inv_pow, ← pow_mul]
    rw [Nat.mul_comm (k : ℕ) d]
    have ht := pow_ne_zero (k : ℕ) (show t ≠ 0 from parameter_ne_zero 1)
    have hq := pow_ne_zero (d*k) (show q ≠ 0 from parameter_ne_zero 0)
    rw [mul_mul_mul_comm, mul_sub (t^_), mul_one, mul_inv_cancel₀ ht,
      mul_sub (q^_), mul_one, mul_inv_cancel₀ hq]
    ring
  rw [row_alphabet, h, AlgHom.comp_apply, degreeScale_of_isHomogeneous _ _ hf, map_smul,
    smul_eq_mul]
  rfl

/-- The raw Schur coordinate with a horizontal arm of length j. -/
noncomputable def coordinate {n : ℕ} (μ : Nat.Partition n) (j : Fin n) : RationalFunction :=
  hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction (shape j))

/-- The normalization that makes the hook generating function a sequence
of geometric moments indexed by the row length d. -/
noncomputable def weight {n : ℕ} (μ : Nat.Partition n) (j : Fin n) : RationalFunction :=
  t ^ (n + ∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) *
    ((-1)^(j.rev.val+1) * tInversion (coordinate μ j))

/-- Reversing the row parameter on the hook of horizontal arm j
converts the power of the leg to a power of the arm. -/
theorem reverse_factor {n : ℕ} (j : Fin n) (d : ℕ) :
    (q^d)^n * ((1-(q^d)⁻¹) * (-(q^d)⁻¹)^j.rev.val) =
      (1-q^d) * ((-1)^(j.rev.val+1) * (q^j.val)^d) := by
  have h : (q^d) ≠ 0 := pow_ne_zero _ (parameter_ne_zero 0)
  have he : (q^d)^n = (q^d)^j.rev.val * q^d * (q^j.val)^d := by
    rw [← pow_succ, ← pow_mul q j.val d, Nat.mul_comm j.val d, pow_mul, ← pow_add]
    congr 1
    simp only [Fin.val_rev]
    omega
  rw [he, neg_pow, pow_succ (-1 : RationalFunction) j.rev.val]
  have hs : (q^d)^j.rev.val * ((q^d)⁻¹)^j.rev.val = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h, one_pow]
  calc
    _ = ((q^d)^j.rev.val * ((q^d)⁻¹)^j.rev.val) *
        (q^d * (1-(q^d)⁻¹)) * ((-1)^j.rev.val * (q^j.val)^d) := by ring
    _ = _ := by rw [hs, mul_sub (q^d), mul_one, mul_inv_cancel₀ h]; ring

/-- The modified evaluation at the diagram of a row is the geometric
moment sequence of the actual integral hook coefficients. -/
theorem row_hook_sum {n : ℕ} (μ : Nat.Partition n) (hn : 0 < n) (d : ℕ) :
    scalarAlphabet (M * partitionB (Nat.Partition.indiscrete d)) (modifiedMacdonald μ) =
      (1-q^d) * ∑ j : Fin n, weight μ j * (q^j.val)^d := by
  let b := ∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1
  have ht : (t^b) ≠ 0 := pow_ne_zero _ (parameter_ne_zero 1)
  have he : oneMinusInvertedT (modifiedMacdonald μ) =
      t^b • coefficientTInversion (macdonaldJ μ) := by
    rw [coefficientTInversion_macdonaldJ, inv_pow, smul_smul,
      show t^b * (t ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1))⁻¹ = 1 from
        mul_inv_cancel₀ ht, one_smul]
  rw [row_evaluation (modifiedMacdonald_isHomogeneous μ), he, map_smul, smul_eq_mul,
    difference_sum (coefficientTInversion_isHomogeneous (macdonaldJ_isHomogeneous μ)) hn,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hc := hallForm_coefficientTInversion (macdonaldJ_isHomogeneous μ)
    (schur_isHomogeneous RationalFunction (shape j))
  rw [coefficientTInversion_schur] at hc
  rw [hc, weight, coordinate, mul_pow, pow_add]
  change _ = (1-q^d) * (t^n * t^b * _ * _)
  linear_combination t^n * t^b * tInversion
    (hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction (shape j))) * reverse_factor j d

end LeanSF.HKOYEPositivity.Hook
