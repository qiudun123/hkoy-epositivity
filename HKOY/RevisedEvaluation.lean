module

public import HKOY.SpecializationBridge
public import Papers.HKOYEPositivity.StableEvaluation
public import Papers.HKOYEPositivity.PlethysticNotation
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Stable Schur interpolation from the finite-alphabet specification -/

@[expose] public section

namespace HKOY.Bridge

open Challenge LeanSF LeanSF.HKOYEPositivity LeanSF.SymmetricFunction

variable {r n : ℕ}

/-- All alphabet sizes determine each positive power sum. -/
theorem power_iff (k : ℕ+) (p : Sym) : IsPower k p ↔ p = powerSum K k := by
  have hp : IsPower k (powerSum K k) := fun m =>
    (letters_eq m _).trans (specialize_powerSum K m k)
  exact ⟨fun h => letters_ext fun m => (h m).trans (hp m).symm, by rintro rfl; exact hp⟩

/-- The power-sum prescription selects exactly the inverted-parameter difference map. -/
theorem difference_iff (U : Sym →ₐ[K] Sym) :
    IsDifferenceMap U ↔ U = CoefficientField.oneMinusInvertedT.toAlgHom := by
  constructor
  · intro h
    apply power_algHom_ext
    intro k
    exact (h k k.property _ ((power_iff k _).mpr rfl)).trans
      (CoefficientField.oneMinusInvertedT_powerSum k).symm
  · rintro rfl j hj p hp
    let k : ℕ+ := ⟨j,hj⟩
    rw [(power_iff k p).mp hp]
    exact CoefficientField.oneMinusInvertedT_powerSum k

/-- Removing the quotient alphabet identifies the modified Macdonald polynomial. -/
theorem modified_iff (μ : Nat.Partition n) (f : Sym) :
    IsModified μ f ↔ f = CoefficientField.modifiedMacdonald μ := by
  let U := CoefficientField.oneMinusInvertedT
  have he : U f = CoefficientField.t^(∑ u ∈ (YoungDiagram.ofPartition μ).cells, u.1) •
      macdonaldJAt μ CoefficientField.q CoefficientField.t⁻¹ ↔
      f = CoefficientField.modifiedMacdonald μ := by
    rw [macdonaldJAt_inversion, CoefficientField.modifiedMacdonald_eq_macdonaldJ,
      ← map_smul CoefficientField.oneMinusInvertedT.symm, AlgEquiv.eq_symm_apply]
  constructor
  · rintro ⟨J,V,hJ,hV,hf⟩
    rw [(specialization_iff _ _ _ _).mp hJ,(difference_iff _).mp hV] at hf
    exact he.mp hf
  · intro hf
    exact ⟨_,_,(specialization_iff _ _ _ _).mpr rfl,(difference_iff _).mpr rfl,he.mpr hf⟩

/-- The independent reader is evaluation at the diagram alphabet. -/
theorem diagramReader_iff (μ : Nat.Partition n) (U : Sym →ₐ[K] K) :
    IsDiagramReader μ U ↔ U = CoefficientField.diagramAlphabet (YoungDiagram.ofPartition μ) := by
  constructor
  · intro h
    apply power_algHom_ext
    intro k
    exact (h k k.property _ ((power_iff k _).mpr rfl)).trans
      (CoefficientField.diagramAlphabet_powerSum _ k).symm
  · rintro rfl j hj p hp
    let k : ℕ+ := ⟨j,hj⟩
    rw [(power_iff k p).mp hp]
    exact CoefficientField.diagramAlphabet_powerSum _ k

/-- The canonical prefixed shape has the prescribed unbounded padded row sequence. -/
theorem augmented_rows (δ : Nat.Partition r) (hn : r + partitionPaddedRow δ 0 ≤ n) :
    IsAugmented δ (stablePartition δ hn) := by
  constructor
  · exact stablePartition_row δ hn 0
  · intro i
    change partitionPaddedRow (stablePartition δ hn) (i+1) = partitionPaddedRow δ i
    by_cases hi : i < partitionLength δ
    · exact stablePartition_row δ hn (Fin.succ ⟨i,hi⟩)
    · have hg := le_of_not_gt hi
      rw [partitionPaddedRow_eq_zero δ hg, partitionPaddedRow_eq_zero _
        ((stablePartition_length δ hn).trans (Nat.succ_le_succ hg))]

/-- Conversely, the row prescription determines the shape uniquely. -/
theorem augmented_iff (δ : Nat.Partition r) (hn : r + partitionPaddedRow δ 0 ≤ n)
    (τ : Nat.Partition n) :
    IsAugmented δ τ ↔ τ = stablePartition δ hn := by
  have hs := augmented_rows δ hn
  constructor
  · intro h
    apply partitionPaddedRow_injective _ _ (partitionLength_le_degree _) (partitionLength_le_degree _)
    rintro ⟨i,hi⟩
    cases i with
    | zero => exact h.1.trans hs.1.symm
    | succ i => exact (h.2 i).trans (hs.2 i).symm
  · rintro rfl
    exact hs

/-- The independent universal test recovers all the intended diagram evaluations. -/
theorem interpolates_iff (δ : Nat.Partition r) (g : Sym) :
    Interpolates δ g ↔ degree g ≤ r ∧ CoefficientField.HasIntegralLaurentCoefficients g ∧
      ∀ (n : ℕ) (hn : r + partitionPaddedRow δ 0 ≤ n) (μ : Nat.Partition n),
        hallForm K (CoefficientField.modifiedMacdonald μ) (schur K (stablePartition δ hn)) =
          CoefficientField.scalarAlphabet (CoefficientField.partitionB μ) g := by
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · intro h n hn μ
    exact ((schurCoeff_iff _ _ _).mp (h n hn μ _ (augmented_rows δ hn) _
      _ ((modified_iff μ _).mpr rfl) ((diagramReader_iff μ _).mpr rfl))).symm
  · intro h n hn μ τ ht f U hf hu
    rw [(augmented_iff δ hn _).mp ht, (modified_iff μ _).mp hf,
      (diagramReader_iff μ _).mp hu, schurCoeff_iff]
    exact (h n hn μ).symm

/-- The filtration bound and density argument give uniqueness in the independent language. -/
theorem interpolant_unique (δ : Nat.Partition r) : ∃! g, Interpolates δ g := by
  simp only [interpolates_iff]
  exact garsiaTesler_unique_bounded δ

end HKOY.Bridge
