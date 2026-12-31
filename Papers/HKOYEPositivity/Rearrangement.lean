module

public import Papers.HKOYEPositivity.RowIdentities
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Recovering the multiset of shifted rows from the normalized Macdonald form -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Finset FiniteGeometric

variable {n k : ℕ}

/-- Equality of natural polynomials ∑ X^{f(i)} is exactly equality of
the multiplicities, giving a bijection preserving the labels. -/
theorem sum_q_pow_eq_iff_perm {m : ℕ} (f g : Fin m → ℕ) :
    (∑ i, q ^ f i) = ∑ i, q ^ g i ↔ ∃ e : Equiv.Perm (Fin m), g = f ∘ e := by
  classical
  constructor
  · intro he
    have hp : (∑ i, (Polynomial.X : Polynomial ℕ) ^ f i) =
        ∑ i, (Polynomial.X : Polynomial ℕ) ^ g i := by
      apply naturalAt_q_injective
      simpa only [map_sum, map_pow, naturalAt_X] using he
    have hc (j : ℕ) : Fintype.card {i // g i = j} = Fintype.card {i // f i = j} := by
      have h := congrArg (fun p : Polynomial ℕ => p.coeff j) hp.symm
      simpa only [Fintype.card_subtype, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
        eq_comm (a := j), Finset.sum_boole, Nat.cast_id] using h
    let e (j : ℕ) := Fintype.equivOfCardEq (hc j)
    exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨e, rfl⟩
    exact (Equiv.sum_comp e (fun i => q ^ f i)).symm

/-- At formal q the diagram alphabet detects exactly the shifted-row multiset. -/
theorem diagram_eq_iff_shifted (μ ν : Nat.Partition n) (k : ℕ) :
    diagramWeightSum RationalFunction q (q^k) (YoungDiagram.ofPartition μ) =
      diagramWeightSum RationalFunction q (q^k) (YoungDiagram.ofPartition ν) ↔
    ∃ e : Equiv.Perm (Fin (n+1)), shifted ν k = shifted μ k ∘ e := by
  constructor
  · intro h
    apply (sum_q_pow_eq_iff_perm _ _).mp
    have h' := congrArg ((1-q) * ·) h
    rw [diagram_specialization_rows, diagram_specialization_rows] at h'
    exact sub_right_inj.mp h'
  · rintro ⟨e,he⟩
    exact shifted_diagram_eq q μ ν e he

/-- Every positive Adams power agrees when the formal B polynomials agree. -/
theorem diagram_power_eq_of_eq (μ ν : Nat.Partition n) (k : ℕ)
    (h : diagramWeightSum RationalFunction q (q^k) (YoungDiagram.ofPartition μ) =
      diagramWeightSum RationalFunction q (q^k) (YoungDiagram.ofPartition ν)) (j : ℕ+) :
    diagramWeightSum RationalFunction (q^j.val) (q^(k*j.val)) (YoungDiagram.ofPartition μ) =
      diagramWeightSum RationalFunction (q^j.val) (q^(k*j.val)) (YoungDiagram.ofPartition ν) := by
  obtain ⟨e,he⟩ := (diagram_eq_iff_shifted μ ν k).mp h
  rw [Nat.mul_comm k j.val, pow_mul]
  exact shifted_diagram_eq _ μ ν e he

/-- At every pair of parameters, the coefficient of a Schur function is
obtained by evaluation of its polynomial lift. -/
theorem modifiedMacdonaldAt_hall (μ τ : Nat.Partition n) (x y : RationalFunction) :
    hallForm RationalFunction (schur RationalFunction τ) (modifiedMacdonaldAt μ x y) =
      evalParameters x y (modifiedKostkaPolynomial τ μ) := by
  classical
  rw [modifiedMacdonaldAt, map_modifiedMacdonaldPolynomial, map_sum]
  simp only [map_smul, hallForm_schur_schur, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]

/-- The first hook recovers B−1 after polynomial specialization, even where
the rational expressions defining ordinary Macdonald polynomials have poles. -/
theorem modifiedMacdonaldAt_first_hook (μ : Nat.Partition n) (hn : 1 < n)
    (x y : RationalFunction) :
    hallForm RationalFunction (schur RationalFunction (hookPartition n 1 hn))
      (modifiedMacdonaldAt μ x y) =
      diagramWeightSum RationalFunction x y (YoungDiagram.ofPartition μ) - 1 := by
  have hp : modifiedKostkaPolynomial (hookPartition n 1 hn) μ =
      diagramBPolynomial (YoungDiagram.ofPartition μ) - 1 := by
    apply polynomialEmbedding_injective
    rw [modifiedKostkaPolynomial_spec, modifiedKostka_eq_hall,
      (hallForm_isSymm RationalFunction).eq, modifiedMacdonald_first_hook_coefficient,
      map_sub, map_one]
    rfl
  rw [modifiedMacdonaldAt_hall, hp, map_sub, map_one, diagramBPolynomial, diagramWeightSum,
    map_sum]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [cellParameterMonomial_eq_powers, map_mul, map_pow, map_pow, evalParameters_X,
    evalParameters_X]
  rfl

/-- The two degrees without a first hook each have a single partition. -/
theorem small_partition_eq (μ ν : Nat.Partition n) (hn : n ≤ 1) : μ = ν := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact Subsingleton.elim _ _
  · have hn' : n = 1 := by omega
    subst n
    exact Subsingleton.elim _ _

/-- At t=qᵏ the modified forms agree exactly when the diagram alphabets agree. -/
theorem modifiedMacdonaldAt_eq_iff_diagram (μ ν : Nat.Partition n) (k : ℕ) :
    modifiedMacdonaldAt μ q (q^k) = modifiedMacdonaldAt ν q (q^k) ↔
    diagramWeightSum RationalFunction q (q^k) (YoungDiagram.ofPartition μ) =
      diagramWeightSum RationalFunction q (q^k) (YoungDiagram.ofPartition ν) := by
  constructor
  · intro he
    by_cases hn : 1 < n
    · suffices hs : diagramWeightSum RationalFunction q (q^k) (YoungDiagram.ofPartition μ) - 1 =
          diagramWeightSum RationalFunction q (q^k) (YoungDiagram.ofPartition ν) - 1 from
        sub_left_inj.mp hs
      rw [← modifiedMacdonaldAt_first_hook μ hn, ← modifiedMacdonaldAt_first_hook ν hn, he]
    · rw [small_partition_eq μ ν (not_lt.mp hn)]
  · intro he
    obtain ⟨e,he⟩ := (diagram_eq_iff_shifted μ ν k).mp he
    exact shifted_modifiedMacdonaldAt q independent_q_ne_zero μ ν e he

/-- Plethysm by (qᵏ−1)X is invertible since every power-sum multiplier qᵏʲ−1 is nonzero. -/
theorem letterMinusOne_bijective (hk : 1 ≤ k) :
    Function.Bijective (letterMinusOneAlphabet RationalFunction (q^k)) := by
  let a (j : ℕ+) : RationalFunctionˣ := Units.mk0 (q^(k*j.val) - 1)
    (sub_ne_zero.mpr (q_pow_ne_one _ (Nat.mul_pos hk j.property)))
  have he : letterMinusOneAlphabet RationalFunction (q^k) =
      (powerScaleEquiv RationalFunction a).toAlgHom := by
    apply power_algHom_ext
    intro j
    rw [letterMinusOne_power, AlgEquiv.coe_toAlgHom, powerScaleEquiv_powerSum]
    rfl
  rw [he]
  exact (powerScaleEquiv RationalFunction a).bijective

/-- The common scalar and the plethysm preserve and reflect vector equality. -/
theorem normalizedF_eq_iff_modified (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    normalizedF μ k q = normalizedF ν k q ↔
      modifiedMacdonaldAt μ q (q^k) = modifiedMacdonaldAt ν q (q^k) := by
  rw [← Subtype.val_inj, normalizedF_modified μ hk, normalizedF_modified ν hk]
  have hq : ((q-1)^n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n (sub_ne_zero.mpr independent_q_ne_one))
  exact (smul_right_injective _ hq).eq_iff.trans (letterMinusOne_bijective hk).1.eq_iff

/-- The complete rearrangement criterion for normalized negative powers. -/
theorem normalizedF_eq_iff_shifted (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    normalizedF μ k q = normalizedF ν k q ↔
    ∃ e : Equiv.Perm (Fin (n+1)), shifted ν k = shifted μ k ∘ e := by
  rw [normalizedF_eq_iff_modified μ ν hk, modifiedMacdonaldAt_eq_iff_diagram,
    diagram_eq_iff_shifted]

end LeanSF.HKOYEPositivity
