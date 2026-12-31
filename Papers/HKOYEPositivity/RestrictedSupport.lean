module

public import Papers.HKOYEPositivity.IntegralUniqueness
public import Papers.HKOYEPositivity.BlockStatistics
public import Papers.HKOYEPositivity.FixedCatalog
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Support sizes and the restricted expansion problem for actual J

The counts refer to pairs of ordinary partitions and nonzero Hall
coefficients in the rational function field. The recovered integer
polynomial is unique. Even unbounded q-exponents cannot rescue the two
excluded pairs in degree six.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Certificate Certificate.Separation Certificate.Statistics

/-- A pure expansion with the prescribed multiset of inclusive leg lengths.
The polynomial must represent the specified Schur coefficient itself. -/
def FixedCase {n : ℕ} (μ ν : Nat.Partition n) : Prop :=
  ∃ p : Certificate.Poly,
    realize p = hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ∧
    FixedBlocks n (legs (partitionRows μ)) (extendCoeffs p)

/-- The computed Laurent coefficient can be substituted without loss of information. -/
theorem fixedCase_table {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    FixedCase μ ν ↔ FixedBlocks n (legs (partitionRows μ))
      (((tableByDegree n).row (partitionRows μ)).laurent (partitionRows ν)) := by
  rw [← integralSchur_laurent hn]
  simp only [FixedCase, representative_iff hn, exists_eq_left]

/-- The earlier draft's fixed-leg classification, including zero coefficients. -/
theorem fixedCase_iff {n : ℕ} (hn : n ≤ 6) (μ ν : Nat.Partition n) :
    FixedCase μ ν ↔ ¬ ExceptionPair (partitionRows μ) (partitionRows ν) :=
  (fixedCase_table (by omega) μ ν).trans (fixed_iff hn (pair_mem μ ν))

/-- Every ordered pair through degree five has the required pure expansion. -/
theorem fixedCase_through_five {n : ℕ} (hn : n ≤ 5) (μ ν : Nat.Partition n) :
    FixedCase μ ν :=
  (fixedCase_table (by omega) μ ν).mpr (fixed_through_five hn μ ν)

/-- The pairing to be counted over ordinary partitions. -/
def NonzeroSchur {n : ℕ} (μ ν : Nat.Partition n) : Prop :=
  hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ≠ 0

/-- The sparse support is exactly the nonzero set of the classical Hall pairing. -/
theorem nonzero_stored {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    NonzeroSchur μ ν ↔ stored n (partitionRows μ,partitionRows ν) = true :=
  (not_congr (schur_zero_iff hn μ ν)).trans (stored_exact hn (pair_mem μ ν)).symm

/-- Count pairs satisfying a condition without choosing an order on partitions. -/
noncomputable def pairCount {n : ℕ} (P : Nat.Partition n → Nat.Partition n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Nat.Partition n × Nat.Partition n => P p.1 p.2)).card

/-- Transport an exact filter count along the bijection between shapes and partitions. -/
theorem pairCount_filter {n : ℕ} (P : Nat.Partition n → Nat.Partition n → Prop)
    (b : Shape × Shape → Bool)
    (h : ∀ μ ν, P μ ν ↔ b (partitionRows μ, partitionRows ν) = true) :
    pairCount P = ((pairs n).filter b).length := by
  classical
  rw [pairCount, ← List.toFinset_card_of_nodup ((nodup_pairs n).filter b)]
  refine Finset.card_bij (fun p _ => (partitionRows p.1, partitionRows p.2)) ?_ ?_ ?_
  · rintro ⟨μ,ν⟩ hp
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨pair_mem μ ν, (h _ _).mp (Finset.mem_filter.mp hp).2⟩)
  · intro p _ r _ he
    exact Prod.ext (partitionRows_injective (congrArg Prod.fst he))
      (partitionRows_injective (congrArg Prod.snd he))
  · rintro ⟨a,c⟩ hp
    obtain ⟨hm,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    obtain ⟨A,hA,hm'⟩ := List.mem_flatMap.mp hm
    obtain ⟨B,hB,he⟩ := List.mem_map.mp hm'
    cases he
    obtain ⟨μ,rfl⟩ := exists_partitionRows hA
    obtain ⟨ν,rfl⟩ := exists_partitionRows hB
    exact ⟨(μ,ν),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h μ ν).mpr hb⟩,rfl⟩

/-- Degree six has exactly 64 nonzero coefficients. Exactly 62 of these
have the prescribed multiset of exponents with pure q-shifts. -/
theorem fixedCase_count :
    pairCount (n := 6) NonzeroSchur = 64 ∧
    pairCount (n := 6) (fun μ ν => NonzeroSchur μ ν ∧ FixedCase μ ν) = 62 := by
  have hs (μ ν : Nat.Partition 6) : NonzeroSchur μ ν ∧ FixedCase μ ν ↔
      (stored 6 (partitionRows μ,partitionRows ν) &&
        !exceptionCheck (partitionRows μ) (partitionRows ν)) = true := by
    rw [degree_six_selected (pair_mem μ ν), fixedCase_table (by decide), NonzeroSchur,
      ne_eq, schur_zero_iff (by decide)]
  rw [pairCount_filter _ _ (nonzero_stored (by decide : 6 ≤ 9)),
    pairCount_filter _ (fun p => stored 6 p && !exceptionCheck p.1 p.2) hs]
  exact degree_six_counts.2

/-- The 900 nonzero ordered pairs in degrees two through nine are counted
in the actual rational-function coefficients. -/
theorem nonzero_count :
    (∑ i ∈ Finset.range 8, pairCount (n := i + 2) NonzeroSchur) = 900 := by
  have he : (∑ i ∈ Finset.range 8, pairCount (n := i + 2) NonzeroSchur) =
      ∑ i ∈ Finset.range 8, ((pairs (i+2)).filter (stored (i+2))).length := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    exact pairCount_filter _ _ (nonzero_stored (by omega))
  rw [he, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  decide +kernel

end LeanSF.HKOYEPositivity
