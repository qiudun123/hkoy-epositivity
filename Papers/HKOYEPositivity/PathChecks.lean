module

public import Papers.HKOYEPositivity.QueueBasis
public import Papers.HKOYEPositivity.SchurKostka
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Two supplementary consistency checks from an earlier draft

Change monomial coefficients to elementary coefficients using the inverse
ordinary Kostka matrix twice, once with transposition. Compare the result
with the path algorithm. In the other direction use the orbit-free
recursion on arbitrary balanced arrays to recover the queue polynomials.
Both checks work without bounds on the degree or the number of variables.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

variable {n : ℕ}

namespace PathChecks

/-- Rows index tableau shapes and columns index partition contents. -/
noncomputable def ordinaryKostka (d : ℕ) :
    Matrix (Nat.Partition d) (Nat.Partition d) RationalFunction :=
  Matrix.of fun i j => kostkaNumber i j

theorem ordinaryKostka_eq (d : ℕ) :
    ordinaryKostka d = (schurBasis RationalFunction d).toMatrix
      (completeBasis RationalFunction d) := by
  ext i j
  rw [Module.Basis.toMatrix_apply, ← hallForm_schur_eq_schurCoeff,
    (hallForm_isSymm RationalFunction).eq, completeBasis_eq_product, hall_complete_schur]
  rfl

theorem ordinaryKostka_inverse (d : ℕ) :
    (ordinaryKostka d)⁻¹ = (completeBasis RationalFunction d).toMatrix
      (schurBasis RationalFunction d) := by
  apply Matrix.inv_eq_left_inv
  rw [ordinaryKostka_eq, Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]

theorem ordinaryKostka_left (d : ℕ) :
    (ordinaryKostka d)⁻¹ * ordinaryKostka d = 1 := by
  rw [ordinaryKostka_inverse, ordinaryKostka_eq,
    Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]

/-- Monomials to Schur functions, transpose the Schur shape, and
then use the inverse Kostka matrix to pass to elementary products. -/
noncomputable def changeBasis (v : Nat.Partition n → RationalFunction) :
    Nat.Partition n → RationalFunction :=
  ((ordinaryKostka n)⁻¹).mulVec fun i =>
    (((ordinaryKostka n)⁻¹).transpose.mulVec v) i.conjugate

theorem changeBasis_eq (f : homogeneousSubmodule RationalFunction n) :
    changeBasis (fun i => (monomialBasis RationalFunction n).repr f i) =
      fun j => (elementaryBasis RationalFunction n).repr f j := by
  have h : ((ordinaryKostka n)⁻¹).transpose.mulVec
      (fun i => (monomialBasis RationalFunction n).repr f i) =
      fun i => (schurBasis RationalFunction n).repr f i := by
    rw [ordinaryKostka_inverse]
    exact schurCoeff_eq_complete_mul_monomial f
  have e : (fun i : Nat.Partition n => (schurBasis RationalFunction n).repr f i.conjugate) =
      (ordinaryKostka n).mulVec (fun j => (elementaryBasis RationalFunction n).repr f j) := by
    funext i
    rw [← hallForm_schur_eq_schurCoeff, (hallForm_isSymm RationalFunction).eq,
      schur_eq_kostka_sum, Nat.Partition.conjugate_conjugate]
    rfl
  unfold changeBasis
  rw [h,e,Matrix.mulVec_mulVec, ordinaryKostka_left, Matrix.one_mulVec]

/-- The earlier draft's independent comparison for all pairs of partitions.
The input is the monomial expansion of the ordinary monic form, scaled by
the integral product. -/
theorem compare_monomials (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    changeBasis (fun i => macdonaldC μ *
      (monomialBasis RationalFunction n).repr (homogeneousMacdonaldP μ) i) ν =
      pathSum q t D wordRow (orbitWords (D.rowLen 0) ν) := by
  have e : (fun i => macdonaldC μ *
      (monomialBasis RationalFunction n).repr (homogeneousMacdonaldP μ) i) =
      fun i => (monomialBasis RationalFunction n).repr
        (macdonaldC μ • homogeneousMacdonaldP μ) i := by
    funext i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [e, changeBasis_eq]
  exact elementary_pathSum μ ν

open ASEP

/-- Formula for an inverse coefficient using only reductions and steps. -/
noncomputable def fromRules (w v : List ℕ) : RationalFunction :=
  let W := w.zip v
  ((allPaths (PathCount.budget W) 0 W).map (pathWeight (stepWeight q t))).sum

theorem fromRules_eq {w v : List ℕ} (hl : w.length = v.length) (hs : w.sum = v.sum) :
    fromRules w v = coeff asep (w.zip v) := by
  apply Eq.symm
  apply asep_rules.any_array CoeffRules.independent_denominator
  rwa [Balanced, topWeight, bottomWeight, List.map_fst_zip hl.le,
    List.map_snd_zip hl.symm.le]

/-- In particular, the computed coefficients satisfy equation (17) with
the matching sum from equation (15) on the right. -/
theorem compare_queues (w : List ℕ) :
    (mon w : MvPolynomial ℕ RationalFunction) = ∑ i : Index w.sum w.length, fromRules w i.val •
      ((MLQ.catalog i.val).map fun D =>
        MLQ.displayWeight q t i.val D • (mon (MLQ.displayCounts i.val D) : MvPolynomial ℕ RationalFunction)).sum := by
  rw [MLQ.monomial_expansion]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hl,hs⟩ := mem_block.mp i.property
  rw [MLQ.realize_queues_catalog MLQ.independent_admissible, fromRules_eq hl.symm hs.symm]

/-- Rows are ASEP indices, columns are monomial indices. -/
noncomputable def ruleMatrix (d s : ℕ) :
    Matrix (Index d s) (Index d s) RationalFunction :=
  Matrix.of fun i j => fromRules j.val i.val

theorem ruleMatrix_left (d s : ℕ) :
    blockMatrix (MLQ.queues q t) d s * ruleMatrix d s = 1 := by
  ext i j
  have h := expand_vector asep_laws.homogeneous j.property
  rw [Finset.sum_subtype (p := fun v => v ∈ block d s) _ (fun _ => Iff.rfl)] at h
  have e := congrArg (fun z : Space RationalFunction => z i.val) h
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    asep_apply, Z_apply, ← Subtype.ext_iff] at e
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [eq_comm (a := i) (b := j)]
  rw [e]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨hl,hs⟩ := mem_block.mp j.property
  obtain ⟨hl',hs'⟩ := mem_block.mp k.property
  rw [ruleMatrix, blockMatrix, Matrix.of_apply, Matrix.of_apply,
    fromRules_eq (hl.trans hl'.symm) (hs.trans hs'.symm), mul_comm]

/-- Define the polynomials by inverting the coefficients calculated from
the recurrence, without using a queue or a Macdonald polynomial. -/
noncomputable def reconstructed (w : List ℕ) : Space RationalFunction :=
  ∑ i : Index w.sum w.length, (ruleMatrix w.sum w.length)⁻¹ i
    ⟨w, mem_block.mpr ⟨rfl,rfl⟩⟩ • Z i.val

theorem reconstructed_eq (w : List ℕ) : reconstructed w = MLQ.queues q t w := by
  unfold reconstructed
  rw [Matrix.inv_eq_left_inv (ruleMatrix_left _ _)]
  change ∑ i : Index w.sum w.length, MLQ.queues q t w i.val • Z i.val = _
  rw [← Finset.sum_subtype (p := fun v => v ∈ block w.sum w.length)
      _ (fun _ => Iff.rfl) (fun v => MLQ.queues q t w v • Z v)]
  refine Eq.trans (Finset.sum_subset ?_ ?_).symm (monomial_sum _)
  · intro v hv
    exact mem_block.mpr (MLQ.queues_homogeneous q t w v hv)
  · intro v _ hv
    simp [Finsupp.notMem_support_iff.mp hv]

theorem reconstructed_orbit (s : ℕ) (μ : Nat.Partition n) :
    finiteSwappedP s μ = ∑ w ∈ (orbitWords s μ).toFinset, decode s (reconstructed w) := by
  simpa only [reconstructed_eq] using asep_sum s μ

theorem reconstructed_exchange (L R : List ℕ) (a b : ℕ) :
    T q L.length (realize (reconstructed (L ++ a :: b :: R))) =
      if b < a then realize (reconstructed (L ++ b :: a :: R))
      else if a = b then q • realize (reconstructed (L ++ a :: b :: R))
      else (q-1) • realize (reconstructed (L ++ a :: b :: R)) +
        q • realize (reconstructed (L ++ b :: a :: R)) := by
  simpa only [reconstructed_eq] using MLQ.queue_exchange L R a b

theorem reconstructed_cycle (L : List ℕ) (a : ℕ) :
    MvPolynomial.aeval (rotatedVar t L.length) (realize (reconstructed (a :: L))) =
      t^a • realize (reconstructed (L ++ [a])) := by
  simpa only [reconstructed_eq] using MLQ.queue_cycle L a

end PathChecks

end LeanSF.HKOYEPositivity
