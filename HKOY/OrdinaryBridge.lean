module

public import HKOY.ChallengeDefs
public import Papers.HKOYEPositivity.OrdinaryDefinition

/-! # Comparison with the ordinary Macdonald specification

The all-alphabet tests determine stable symmetric functions. The two
orthogonality rules then determine the respective bilinear forms. The comparison
ends with unconditional existence and uniqueness of both normalizations. -/

public section

namespace HKOY.Bridge

open Challenge LeanSF LeanSF.SymmetricFunction LeanSF.CoefficientField
open scoped Classical

variable {n : ℕ}

/-- The two parameters have exactly the order used by the coefficient field. -/
theorem parameters_eq :
    Challenge.q = LeanSF.CoefficientField.q ∧ Challenge.t = LeanSF.CoefficientField.t :=
  ⟨rfl,rfl⟩

/-- The finite test computes the stable elementary specialization. -/
theorem letters_eq (m : ℕ) (f : Sym) :
    letters m f = (specialize K m f).val :=
  (specialize_coe K m f).symm

/-- Equality of the finite tests implies equality of the stable functions even
before a common homogeneity hypothesis has been established. -/
theorem letters_ext {f g : Sym} (h : ∀ m, letters m f = letters m g) : f = g := by
  let m := max (degree f) (degree g)
  apply eq_of_specialize_of_degree_le K (le_refl m) (le_max_left _ _) (le_max_right _ _)
  exact Subtype.ext ((letters_eq m f).symm.trans ((h m).trans (letters_eq m g)))

/-- The direct exponent coefficient agrees with the elementary basis coordinate. -/
theorem eCoeff_eq (f : homogeneousSubmodule K n) (ν : Nat.Partition n) :
    eCoeff f.val ν = (elementaryBasis K n).repr f ν :=
  (elementaryBasis_repr_eq_coeff K n f ν).symm

/-- Jacobi–Trudi in every alphabet characterizes the stable Schur element. -/
theorem schur_iff (ν : Nat.Partition n) (g : Sym) :
    IsSchur ν g ↔ g = schur K ν := by
  have h (m : ℕ) : letters m (schur K ν) = schurIn m ν :=
    (letters_eq _ _).trans (specialize_schur K m ν)
  constructor
  · intro hg
    exact letters_ext fun m => (hg.2 m).trans (h m).symm
  · rintro rfl
    exact ⟨schur_isHomogeneous K ν, h⟩

/-- The orbit sums, including those on small alphabets, determine mν. -/
theorem monomial_iff (ν : Nat.Partition n) (g : Sym) :
    IsMonomial ν g ↔ g = monomialSymmetric K ν := by
  have h (m : ℕ) : letters m (monomialSymmetric K ν) = MvPolynomial.msymm (Fin m) K ν :=
    (letters_eq _ _).trans (specialize_monomialSymmetric K m ν)
  constructor
  · intro hg
    exact letters_ext fun m => (hg.2 m).trans (h m).symm
  · rintro rfl
    exact ⟨monomialSymmetric_isHomogeneous K ν, h⟩

/-- Products of the ordinary finite power sums determine pν. -/
theorem powerProduct_iff (ν : Nat.Partition n) (g : Sym) :
    IsPowerProduct ν g ↔ g = powerProduct K ν := by
  have h (m : ℕ) : letters m (powerProduct K ν) = MvPolynomial.psumPart (Fin m) K ν :=
    (letters_eq _ _).trans (specialize_powerProduct K m ν)
  constructor
  · intro hg
    exact letters_ext fun m => (hg.2 m).trans (h m).symm
  · rintro rfl
    refine ⟨?_,h⟩
    rw [← powerBasis_eq_product]
    exact (powerBasis K n ν).property

/-- Agreement on all Schur vectors determines a linear map on the entire
algebra, without restrictions on the input degree. -/
theorem eq_of_schur {M : Type*} [AddCommMonoid M] [Module K M]
    (f g : Sym →ₗ[K] M) (h : ∀ {d : ℕ} (μ : Nat.Partition d), f (schur K μ) = g (schur K μ)) :
    f = g := by
  apply HKOYEPositivity.eq_of_power_products
  intro d μ
  have he : f.comp (homogeneousSubmodule K d).subtype =
      g.comp (homogeneousSubmodule K d).subtype := by
    apply (schurBasis K d).ext
    intro ν
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, schurBasis_coe]
    exact h ν
  rw [← powerBasis_eq_product]
  exact DFunLike.congr_fun he (powerBasis K d μ)

/-- The implemented Hall form passes every independent Schur orthogonality test. -/
theorem hall_spec : IsHall (hallForm K) := by
  constructor
  · intro d μ ν f g hf hg
    rw [(schur_iff _ _).mp hf, (schur_iff _ _).mp hg, hallForm_schur_schur]
  intro d r μ ν f g h hf hg
  rw [(schur_iff _ _).mp hf, (schur_iff _ _).mp hg]
  exact hallForm_homogeneous_orthogonal K h (homogeneousSchur K μ) (homogeneousSchur K ν)

/-- The tests determine the Hall form on arbitrary pairs of vectors. -/
theorem hall_iff (B : LinearMap.BilinForm K Sym) : IsHall B ↔ B = hallForm K := by
  constructor
  · intro h
    apply eq_of_schur
    intro d μ
    apply eq_of_schur
    intro r ν
    have hf := (schur_iff μ _).mpr rfl
    have hg := (schur_iff ν _).mpr rfl
    by_cases he : d = r
    · subst r
      exact (h.1 μ ν _ _ hf hg).trans (hall_spec.1 μ ν _ _ hf hg).symm
    exact (h.2 μ ν _ _ he hf hg).trans (hall_spec.2 μ ν _ _ he hf hg).symm
  · rintro rfl
    exact hall_spec

/-- The independently specified Hall coordinate is the actual Schur coefficient. -/
theorem schurCoeff_iff (f : Sym) (ν : Nat.Partition n) (a : K) :
    IsSchurCoeff f ν a ↔ a = hallForm K f (schur K ν) := by
  constructor
  · rintro ⟨B,g,hB,hg,rfl⟩
    rw [(hall_iff _).mp hB, (schur_iff _ _).mp hg]
  · rintro rfl
    exact ⟨_,_,hall_spec,(schur_iff ν _).mpr rfl,rfl⟩

/-- The power-product tests fix Macdonald's bilinear form in every degree. -/
theorem macdonald_iff (B : LinearMap.BilinForm K Sym) :
    IsMacdonald B ↔ B = macdonaldForm := by
  constructor
  · intro h
    apply HKOYEPositivity.MacdonaldPowerRule.eq
    constructor
    · intro d μ ν
      exact h.1 μ ν _ _ ((powerProduct_iff μ _).mpr rfl) ((powerProduct_iff ν _).mpr rfl)
    intro d r μ ν he
    exact h.2 μ ν _ _ he ((powerProduct_iff μ _).mpr rfl) ((powerProduct_iff ν _).mpr rfl)
  · rintro rfl
    constructor
    · intro d μ ν f g hf hg
      rw [(powerProduct_iff _ _).mp hf, (powerProduct_iff _ _).mp hg]
      exact HKOYEPositivity.macdonaldForm_power_rule.1 μ ν
    intro d r μ ν f g he hf hg
    rw [(powerProduct_iff _ _).mp hf, (powerProduct_iff _ _).mp hg]
    exact HKOYEPositivity.macdonaldForm_power_rule.2 μ ν he

/-- The all-alphabet triangular expansion is equivalent to the stable one.
Both tests use strict dominance and a unit leading coefficient. -/
theorem triangular_iff (μ : Nat.Partition n) (f : Sym) :
    IsTriangular μ f ↔ HKOYEPositivity.OrdinaryTriangle μ f := by
  have hm (m : ℕ) (ν : Nat.Partition n) :
      letters m (monomialSymmetric K ν) = MvPolynomial.msymm (Fin m) K ν :=
    ((monomial_iff ν _).mpr rfl).2 m
  have hs : Finset.univ.filter (fun ν => partitionDominanceLE ν μ ∧ ν ≠ μ) =
      Finset.univ.filter (fun ν => Below ν μ ∧ ν ≠ μ) := by
    ext ν
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  have hsum (u : Nat.Partition n → K) (m : ℕ) :
      letters m (monomialSymmetric K μ +
        ∑ ν : Nat.Partition n with partitionDominanceLE ν μ ∧ ν ≠ μ,
          u ν • monomialSymmetric K ν) =
      MvPolynomial.msymm (Fin m) K μ +
        ∑ ν : Nat.Partition n with Below ν μ ∧ ν ≠ μ, u ν • MvPolynomial.msymm (Fin m) K ν := by
    rw [hs, map_add, map_sum, hm]
    congr 1
    apply Finset.sum_congr rfl
    intro ν _
    rw [map_smul, hm]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u, letters_ext fun m => (hu m).trans (hsum u m).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u, hsum u⟩

/-- Exact comparison of the monic orthogonal family, with no prior choice of
bilinear form in the specification. -/
theorem pFamily_iff (f : Nat.Partition n → Sym) : IsPFamily f ↔ f = macdonaldP := by
  constructor
  · rintro ⟨B,hB,ht,ho⟩
    rw [(macdonald_iff _).mp hB] at ho
    exact (HKOYEPositivity.ordinaryMacdonald_iff HKOYEPositivity.macdonaldForm_power_rule f).mp
      ⟨fun μ => (triangular_iff _ _).mp (ht μ),ho⟩
  · rintro rfl
    exact ⟨macdonaldForm, (macdonald_iff _).mpr rfl,
      fun μ => (triangular_iff _ _).mpr (HKOYEPositivity.macdonaldP_triangle μ),
      fun _ _ h => macdonaldP_orthogonal h⟩

/-- Any member of the specified family is the implementation's ordinary P. -/
theorem p_iff (μ : Nat.Partition n) (g : Sym) : IsP μ g ↔ g = macdonaldP μ := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    rw [(pFamily_iff _).mp hf]
  · rintro rfl
    exact ⟨macdonaldP, (pFamily_iff _).mpr rfl, rfl⟩

/-- Arm and leg in zero-based cells give the same integral multiplier. -/
theorem hookFactor_eq (μ : Nat.Partition n) : Challenge.hookFactor μ = macdonaldC μ := rfl

/-- Exact agreement of the independent and implemented integral forms. -/
theorem j_iff (μ : Nat.Partition n) (g : Sym) : IsJ μ g ↔ g = macdonaldJ μ := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [(p_iff _ _).mp hp, hookFactor_eq, macdonaldJ]
  · rintro rfl
    exact ⟨macdonaldP μ, (p_iff _ _).mpr rfl, rfl⟩

/-- Every Schur test has exactly one solution. -/
theorem schur_existsUnique (ν : Nat.Partition n) : ∃! g, IsSchur ν g :=
  ⟨_,(schur_iff ν _).mpr rfl,fun g => (schur_iff ν g).mp⟩

/-- The monomial test has exactly one solution. -/
theorem monomial_existsUnique (ν : Nat.Partition n) : ∃! g, IsMonomial ν g :=
  ⟨_,(monomial_iff ν _).mpr rfl,fun g => (monomial_iff ν g).mp⟩

/-- The power product test has exactly one solution. -/
theorem powerProduct_existsUnique (ν : Nat.Partition n) : ∃! g, IsPowerProduct ν g :=
  ⟨_,(powerProduct_iff ν _).mpr rfl,fun g => (powerProduct_iff ν g).mp⟩

/-- Existence and uniqueness of the Hall form on the full algebra. -/
theorem hall_existsUnique : ∃! B, IsHall B :=
  ⟨_,hall_spec,fun B => (hall_iff B).mp⟩

/-- Every independent Schur coordinate is well-defined. -/
theorem schurCoeff_existsUnique (f : Sym) (ν : Nat.Partition n) :
    ∃! a, IsSchurCoeff f ν a :=
  ⟨_,(schurCoeff_iff f ν _).mpr rfl,fun a => (schurCoeff_iff f ν a).mp⟩

/-- Existence and uniqueness of Macdonald's scalar product. -/
theorem macdonald_existsUnique : ∃! B, IsMacdonald B :=
  ⟨_,(macdonald_iff _).mpr rfl,fun B => (macdonald_iff B).mp⟩

/-- There is a unique family with the stipulated expansion and orthogonality. -/
theorem ordinary_existsUnique (n : ℕ) : ∃! f : Nat.Partition n → Sym, IsPFamily f :=
  ⟨_,(pFamily_iff _).mpr rfl,fun f => (pFamily_iff f).mp⟩

/-- Independent existence and uniqueness for Pμ. -/
theorem p_existsUnique (μ : Nat.Partition n) : ∃! g, IsP μ g :=
  ⟨_,(p_iff μ _).mpr rfl,fun g => (p_iff μ g).mp⟩

/-- Independent existence and uniqueness for Jμ. -/
theorem j_existsUnique (μ : Nat.Partition n) : ∃! g, IsJ μ g :=
  ⟨_,(j_iff μ _).mpr rfl,fun g => (j_iff μ g).mp⟩

end HKOY.Bridge
