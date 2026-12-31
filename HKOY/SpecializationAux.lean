module

public import HKOY.ChallengeDefs
public import Papers.HKOYEPositivity.NormalizedVector
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Sorted partitions and evaluation of integral representatives -/

@[expose] public section

namespace HKOY.Bridge

open Challenge LeanSF LeanSF.HKOYEPositivity LeanSF.SymmetricFunction

variable {n k : ℕ}

theorem shift_eq (μ : Nat.Partition n) (k : ℕ) : shift μ k = shifted μ k := rfl

theorem moment_eq (μ : Nat.Partition n) :
    moment μ = rowWeight (YoungDiagram.ofPartition μ) := sum_row_index _

theorem sorted_iff (μ σ : Nat.Partition n) (hk : 1 ≤ k) :
    Sorted μ σ k ↔ σ = sigma μ hk := by
  simp only [Sorted, Rearranged, shift_eq]
  constructor
  · rintro ⟨⟨e,he⟩,hmono⟩
    rw [he] at hmono
    have ho : shifted σ k = ordered μ k :=
      he.trans (Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono)
    have hs := ho.trans (sigma_shifted μ hk).symm
    apply partitionPaddedRow_injective _ _ (N := n+1)
      ((partitionLength_le_degree _).trans (Nat.le_succ _))
      ((partitionLength_le_degree _).trans (Nat.le_succ _))
    intro i
    exact Nat.add_right_cancel (congrFun hs i)
  · rintro rfl
    refine ⟨⟨Tuple.sort _, sigma_shifted μ hk⟩, ?_⟩
    rw [sigma_shifted]
    exact ordered_monotone μ k

theorem evalAt_eq {R : Type*} [CommRing R] (x y : R) (p : Poly) :
    evalAt x y p = LowDegree.atParameters x y p := rfl

theorem evalAt_independent (p : Poly) :
    evalAt q t p = Certificate.realize p := rfl

theorem natValue_eq (w : Polynomial ℕ) : natValue w = naturalAt CoefficientField.q w := rfl

theorem eVector_eq (ν : Nat.Partition n) : eVector ν = elementaryProduct K ν :=
  (elementaryProduct_eq_monomial K ν).symm

theorem specialization_sum (μ : Nat.Partition n) (x y : K) :
    (∑ ν, evalAt x y (elementaryPolynomial μ ν) • eVector ν) = macdonaldJAt μ x y := by
  have he := congrArg Subtype.val (integralVector_as_J μ x y)
  simpa only [integralVector, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    elementaryBasis_eq_product, evalAt_eq, eVector_eq] using he

end HKOY.Bridge
