module

public import HKOY.ChallengeDefs
public import HKOY.SpecializationBridge
public import Papers.HKOYEPositivity.GenuineBlocks
public import Papers.HKOYEPositivity.ProductBounds
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Comparing multiplicities and the two exceptional pairs -/

@[expose] public section

namespace HKOY.Bridge

open Challenge LeanSF LeanSF.HKOYEPositivity LeanSF.HKOYEPositivity.Certificate.Separation

variable {n : ℕ}

theorem unpack_count (bs : List Block) (j : ℕ) :
    ((bs.flatMap unpack).map Prod.fst).count j =
      ((bs.map tripleOf).map (fun B => if B.1 = j then B.2.2 else 0)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.map_append, List.count_append, ih, List.map_cons, List.map_cons,
      List.sum_cons]
    congr 1
    rw [count_as_sum, unpack]
    by_cases he : b.b = j
    · simp [tripleOf, he, Function.comp_def]
    · simp [tripleOf, he, Function.comp_def]

theorem prescribed_iff (μ : Nat.Partition n) (s : BlockTerm n) :
    Prescribed μ (summandOf s) ↔ s.tShift = 0 ∧
      ((s.blocks.flatMap unpack).map Prod.fst).Perm (legs (partitionRows μ)) := by
  rw [Prescribed, List.perm_iff_count]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  rw [unpack_count, count_as_sum]
  change _ ↔ _ = ((legs (YoungDiagram.ofPartition μ).rowLens).map _).sum
  rw [leg_list_sum]
  rfl

theorem fixed_iff (μ ν : Nat.Partition n) : FixedLegs μ ν ↔ FixedCase μ ν := by
  constructor
  · rintro ⟨p,l,hp,h,he⟩
    obtain ⟨L,rfl⟩ := recover_list l (fun s hs => (h s hs).1)
    refine ⟨p,?_,L,?_,?_⟩
    · rw [(sRep_iff μ ν p).mp hp, schurPolynomial_realize]
    · simpa only [List.map_map,Function.comp_def,summandOf_value] using! he
    · intro s hs
      exact (prescribed_iff μ s).mp (h _ (List.mem_map_of_mem hs)).2
  · rintro ⟨p,hp,L,he,h⟩
    refine ⟨p,L.map summandOf,?_,?_,?_⟩
    · exact (sRep_iff μ ν p).mpr (Certificate.realize_injective
        (hp.trans (schurPolynomial_realize μ ν).symm))
    · intro s hs
      obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hs
      exact ⟨summandOf_legal _,(prescribed_iff μ S).mpr (h S hS)⟩
    · simpa only [List.map_map,Function.comp_def,summandOf_value] using! he

theorem nonzero_iff (μ ν : Nat.Partition n) : Nonzero μ ν ↔ NonzeroSchur μ ν := by
  simp only [Nonzero, j_iff, schurCoeff_iff]
  constructor
  · rintro ⟨J,a,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

end HKOY.Bridge
