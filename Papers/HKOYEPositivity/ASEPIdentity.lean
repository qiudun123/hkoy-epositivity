module

public import Papers.HKOYEPositivity.QueueRotation
public import Papers.HKOYEPositivity.QueueDelete
public import Papers.HKOYEPositivity.WordTriangle
public import Papers.HKOYEPositivity.WordMaps
public import Papers.HKOYEPositivity.WordReduction

/-! # The actual ASEP basis and the independent-parameter path expansion

All basis vectors come from the multiline-queue matching recursion.
Both triangularity and the specialization at q=1 admit direct proofs.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

namespace MLQ

open ASEP

theorem queues_normalization {K : Type*} [Field K] {a z : K} (h : Admissible a z) :
    RowNormalization (queues a z) where
  homogeneous := queues_homogeneous a z
  empty := queues_zero _ _ rfl
  delete := queues_delete _ _
  raise := queues_raise h

theorem queues_laws {K : Type*} [Field K] {a z : K} (h : Admissible a z) :
    Laws a z (queues_normalization h).basis := by
  apply (queues_normalization h).laws (queues_cycle h)
  · intro L R b c hb
    exact (queues_exchange h.1 z (L ++ b :: c :: R).sum).descending L R b c le_rfl hb
  · intro L R b
    exact (queues_exchange h.1 z (L ++ b :: b :: R).sum).equal L R b le_rfl

theorem independent_admissible : Admissible q t := by
  refine ⟨parameter_ne_zero 0, ?_⟩
  intro r hr n
  rw [mul_comm]
  exact CoeffRules.independent_denominator n r hr

theorem one_admissible : Admissible 1 t := by
  refine ⟨one_ne_zero, ?_⟩
  intro r hr n
  rw [one_pow, mul_one]
  exact one_sub_parameter_pow_ne_zero 1 r hr

/-- The monomials in each degree are indexed by precisely the original words. -/
theorem queue_monomial (w : List ℕ) : queues 1 t w = Z w := queues_one one_admissible w

end MLQ

/-- The ASEP polynomial basis over the field of two independent parameters. -/
noncomputable def asep : ASEP.WordBasis RationalFunction :=
  (MLQ.queues_normalization MLQ.independent_admissible).basis

theorem asep_apply (w : List ℕ) : asep w = MLQ.queues q t w :=
  (MLQ.queues_normalization MLQ.independent_admissible).basis_apply w

theorem asep_laws : ASEP.Laws q t asep := MLQ.queues_laws MLQ.independent_admissible

theorem asep_rules : CoeffRules q t (ASEP.coeff asep) :=
  asep_laws.rules (parameter_ne_zero 0)

/-- Proposition 2.3(a), also valid when the specialized polynomial vanishes. -/
theorem asep_sum {n : ℕ} (s : ℕ) (μ : Nat.Partition n) :
    finiteSwappedP s μ = ∑ w ∈ (orbitWords s μ).toFinset, ASEP.decode s (MLQ.queues q t w) := by
  simpa only [asep_apply] using asep_laws.finiteSwappedP_orbit s μ

/-- Proposition 3.1 for the inverse coefficients of the constructed basis. -/
theorem elementary_reduction {n : ℕ} (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν =
      macdonaldC μ *
        ((orbitWords (D.rowLen 0) ν).map (fun w =>
          ASEP.coeff asep (initialColumns D (wordRow w)))).sum :=
  asep_laws.integral_reduction μ ν

theorem elementary_too_long {n : ℕ} (μ ν : Nat.Partition n)
    (h : (YoungDiagram.ofPartition μ).rowLen 0 < ν.parts.card) :
    (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν = 0 :=
  asep_laws.integral_too_long μ ν h

/-- The independent-parameter path identity for the actual integral Macdonald polynomial. -/
theorem elementary_pathSum {n : ℕ} (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν =
      pathSum q t D wordRow (orbitWords (D.rowLen 0) ν) :=
  asep_laws.integral_pathSum μ ν

end LeanSF.HKOYEPositivity
