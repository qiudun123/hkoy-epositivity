module

public import SymmetricFunctions.Core.MacdonaldEvaluation
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # The defining triangular expansion and orthogonality of ordinary P

The power-sum rule determines the scalar product on the whole algebra. With
this rule the strict-dominance expansion and pairwise orthogonality characterize
the family of ordinary Macdonald functions, even if homogeneity is not assumed
separately. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- The defining power-sum rule, including orthogonality in different degrees.
The multiplicity product is written using the finite support of the part counts. -/
def MacdonaldPowerRule (B : LinearMap.BilinForm RationalFunction Symmetric) : Prop :=
  (∀ {n : ℕ} (μ ν : Nat.Partition n),
    B (powerProduct RationalFunction μ) (powerProduct RationalFunction ν) =
      if μ = ν then
        ((μ.parts.toFinsupp.prod (fun i m => i ^ m * m.factorial) : ℕ) : RationalFunction) *
          (μ.parts.map (fun i => (1 - q ^ i) / (1 - t ^ i))).prod
      else 0) ∧
  (∀ {n m : ℕ} (μ : Nat.Partition n) (ν : Nat.Partition m), n ≠ m →
    B (powerProduct RationalFunction μ) (powerProduct RationalFunction ν) = 0)

/-- The full Macdonald form satisfies the stated rule. -/
theorem macdonaldForm_power_rule : MacdonaldPowerRule macdonaldForm := by
  refine ⟨fun μ ν => macdonaldForm_powerProduct μ ν, ?_⟩
  intro n m μ ν h
  rw [← powerBasis_eq_product, ← powerBasis_eq_product]
  exact macdonaldForm_homogeneous_orthogonal h _ _

/-- Checking the power products in all degrees suffices for any linear functional. -/
theorem eq_of_power_products {M : Type*} [AddCommMonoid M] [Module RationalFunction M]
    (f g : Symmetric →ₗ[RationalFunction] M)
    (h : ∀ {n : ℕ} (μ : Nat.Partition n),
      f (powerProduct RationalFunction μ) = g (powerProduct RationalFunction μ)) : f = g := by
  have hh {n : ℕ} (p : Symmetric) (hp : IsHomogeneous p n) : f p = g p := by
    have he : f.comp (homogeneousSubmodule RationalFunction n).subtype =
        g.comp (homogeneousSubmodule RationalFunction n).subtype := by
      apply (powerBasis RationalFunction n).ext
      intro μ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        powerBasis_eq_product]
      exact h μ
    exact DFunLike.congr_fun he ⟨p,hp⟩
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | monomial d a =>
    exact hh _ (MvPolynomial.isWeightedHomogeneous_monomial Nat.succ _ _ rfl)

/-- Uniqueness of the bilinear form from the power-sum prescription alone. -/
theorem MacdonaldPowerRule.eq {B : LinearMap.BilinForm RationalFunction Symmetric}
    (h : MacdonaldPowerRule B) : B = macdonaldForm := by
  apply eq_of_power_products
  intro n μ
  apply eq_of_power_products
  intro m ν
  by_cases he : n = m
  · subst m
    exact (h.1 μ ν).trans (macdonaldForm_power_rule.1 μ ν).symm
  exact (h.2 μ ν he).trans (macdonaldForm_power_rule.2 μ ν he).symm

open scoped Classical

variable {n : ℕ}

/-- The literal leading monomial plus a sum over strict lower dominance. -/
def OrdinaryTriangle (μ : Nat.Partition n) (f : Symmetric) : Prop :=
  ∃ u : Nat.Partition n → RationalFunction,
    f = monomialSymmetric RationalFunction μ +
      ∑ ν : Nat.Partition n with partitionDominanceLE ν μ ∧ ν ≠ μ,
        u ν • monomialSymmetric RationalFunction ν

/-- The normalized P satisfies the full strict-dominance expansion. -/
theorem macdonaldP_triangle (μ : Nat.Partition n) : OrdinaryTriangle μ (macdonaldP μ) := by
  let b := monomialBasis RationalFunction n
  let u := b.repr (homogeneousMacdonaldP μ)
  refine ⟨u, ?_⟩
  have h := congrArg (fun f : homogeneousSubmodule RationalFunction n => f.val)
    ((monomialBasis RationalFunction n).sum_repr (homogeneousMacdonaldP μ))
  simp only [Submodule.coe_sum, Submodule.coe_smul, monomialBasis_coe] at h
  change (homogeneousMacdonaldP μ).val = _
  refine h.symm.trans ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), macdonaldP_monic, one_smul]
  congr 1
  have he : Finset.univ.filter (fun ν => partitionDominanceLE ν μ ∧ ν ≠ μ) =
      (Finset.univ.erase μ).filter (fun ν => partitionDominanceLE ν μ) := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_comm]
  rw [he, Finset.sum_filter_of_ne]
  intro ν _ hν
  apply macdonaldP_dominance
  exact fun he => hν (by rw [show u ν = 0 from he, zero_smul])

/-- Homogeneity, unit leading coefficient and the dominance support follow from
the expansion, without any auxiliary assumption on the input vector. -/
theorem OrdinaryTriangle.coordinates {μ : Nat.Partition n} {f : Symmetric}
    (h : OrdinaryTriangle μ f) :
    ∃ g : homogeneousSubmodule RationalFunction n, g.val = f ∧
      (monomialBasis RationalFunction n).repr g μ = 1 ∧
      ∀ ν, (monomialBasis RationalFunction n).repr g ν ≠ 0 → partitionDominanceLE ν μ := by
  obtain ⟨u, rfl⟩ := h
  let b := monomialBasis RationalFunction n
  let s := Finset.univ.filter (fun ν => partitionDominanceLE ν μ ∧ ν ≠ μ)
  let g := b μ + ∑ ν ∈ s, u ν • b ν
  have he (ν : Nat.Partition n) : b.repr g ν =
      (if μ = ν then 1 else 0) + (if ν ∈ s then u ν else 0) := by
    simp only [g, map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  refine ⟨g, ?_, ?_, ?_⟩
  · simp only [g, b, s, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, monomialBasis_coe]
  · change b.repr g μ = 1
    simp [he, s]
  intro ν hν
  by_contra h
  have hne : μ ≠ ν := fun heq => h (heq ▸ partitionDominanceLE_refl μ)
  exact hν ((he ν).trans (by simp [hne, s, h]))

/-- For any bilinear form having the prescribed power-sum values, the two
conditions in the manuscript characterize precisely the ordinary P family. -/
theorem ordinaryMacdonald_iff {B : LinearMap.BilinForm RationalFunction Symmetric}
    (hB : MacdonaldPowerRule B) (f : Nat.Partition n → Symmetric) :
    ((∀ μ, OrdinaryTriangle μ (f μ)) ∧
      (∀ μ ν, μ ≠ ν → B (f μ) (f ν) = 0)) ↔ f = macdonaldP := by
  rw [hB.eq]
  constructor
  · rintro ⟨ht,ho⟩
    choose g hg hl hs using (fun μ => (ht μ).coordinates)
    have horth (μ ν : Nat.Partition n) (h : μ ≠ ν) :
        macdonaldForm (g μ).val (g ν).val = 0 := by
      rw [hg, hg]
      exact ho μ ν h
    funext μ
    exact (hg μ).symm.trans (macdonaldP_unique g hl hs horth μ)
  · rintro rfl
    exact ⟨macdonaldP_triangle, fun _ _ h => macdonaldP_orthogonal h⟩

/-- Existence and uniqueness in each degree, including degree zero. -/
theorem ordinaryMacdonald_existsUnique (n : ℕ) :
    ∃! f : Nat.Partition n → Symmetric,
      (∀ μ, OrdinaryTriangle μ (f μ)) ∧
      (∀ μ ν, μ ≠ ν → macdonaldForm (f μ) (f ν) = 0) :=
  ⟨macdonaldP, (ordinaryMacdonald_iff macdonaldForm_power_rule _).mpr rfl,
    fun f => (ordinaryMacdonald_iff macdonaldForm_power_rule f).mp⟩

end LeanSF.HKOYEPositivity
