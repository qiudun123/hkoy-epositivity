module

public import HKOY.ChallengeDefs
public import HKOY.SpecializationAux
public import HKOY.OrdinaryBridge
public import HKOY.BlockBridge
public import Papers.HKOYEPositivity.PositiveQuotient
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Comparison of the two specializations and their coordinates -/

@[expose] public section

namespace HKOY.Bridge

open Challenge LeanSF LeanSF.HKOYEPositivity LeanSF.SymmetricFunction

variable {n k : ℕ}

theorem eRep_iff (μ ν : Nat.Partition n) (p : Poly) :
    ERep μ ν p ↔ p = elementaryPolynomial μ ν := by
  have he : eCoeff (CoefficientField.macdonaldJ μ) ν =
      Certificate.realize (elementaryPolynomial μ ν) :=
    (eCoeff_eq ⟨_, CoefficientField.macdonaldJ_isHomogeneous μ⟩ ν).trans
      (elementaryPolynomial_realize μ ν).symm
  simp only [ERep, j_iff, exists_eq_left, evalAt_independent, he]
  exact Certificate.realize_injective.eq_iff

theorem sRep_iff (μ ν : Nat.Partition n) (p : Poly) :
    SRep μ ν p ↔ p = schurPolynomial μ ν := by
  simp only [SRep, j_iff, exists_eq_left, schurCoeff_iff, evalAt_independent]
  rw [← schurPolynomial_realize]
  exact Certificate.realize_injective.eq_iff

theorem specialization_iff (μ : Nat.Partition n) (x y : K) (f : Sym) :
    IsSpecialization μ x y f ↔ f = macdonaldJAt μ x y := by
  constructor
  · rintro ⟨P,h,rfl⟩
    have he : P = elementaryPolynomial μ := funext fun ν => (eRep_iff μ ν _).mp (h ν)
    rw [he, specialization_sum]
  · rintro rfl
    exact ⟨_, fun ν => (eRep_iff μ ν _).mpr rfl, (specialization_sum μ x y).symm⟩

theorem f_iff (μ : Nat.Partition n) (k : ℕ) (f : Sym) :
    IsF μ k f ↔ f = (normalizedF μ k q).val := by
  simp only [IsF, specialization_iff, exists_eq_left, moment_eq, zpow_neg, zpow_natCast,
    normalizedF, Submodule.coe_smul_of_tower]

theorem positive_iff (μ ν : Nat.Partition n) (k : ℕ) :
    Positive μ ν k ↔ HaglundCase μ ν k := by
  rw [haglund_iff]
  simp only [Positive, specialization_iff, schurCoeff_iff, natValue_eq]
  constructor
  · rintro ⟨J,a,rfl,rfl,w,hw⟩
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,_,rfl,rfl,w,hw⟩

theorem blockPositive_iff (μ ν : Nat.Partition n) :
    BlockPositive μ ν ↔ BlockCase μ ν := by
  have hr (p : Poly) : SRep μ ν p ↔ Certificate.realize p =
      hallForm K (CoefficientField.macdonaldJ μ) (schur K ν) := by
    simp only [SRep, j_iff, exists_eq_left, schurCoeff_iff, evalAt_independent]
  simp only [BlockPositive, BlockCase, hr, expansion_iff]

end HKOY.Bridge
