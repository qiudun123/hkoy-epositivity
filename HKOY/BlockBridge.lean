module

public import HKOY.ChallengeDefs
public import Papers.HKOYEPositivity.BlockExpansion

/-! # Comparison of unrestricted data with checked block terms

Forget all the proof fields in one direction. In the other direction,
reconstruct the proof fields from the predicates on ordinary triples.
Both constructions retain every summand, including empty products.
-/

@[expose] public section

namespace HKOY.Bridge

open Challenge LeanSF.HKOYEPositivity

variable {n : ℕ}

def tripleOf (B : Block) : Triple := (B.b,B.c,B.r)

def summandOf (s : BlockTerm n) : Summand :=
  (s.weight,s.qShift,s.tShift,s.blocks.map tripleOf)

theorem summandOf_legal (s : BlockTerm n) : legal n (summandOf s) := by
  refine ⟨s.weight_pos, ?_, ?_⟩
  · intro B hB
    obtain ⟨B',_,rfl⟩ := List.mem_map.mp hB
    exact ⟨B'.b_pos,B'.c_lower,B'.r_pos⟩
  · simp only [summandOf, List.map_map]
    exact s.length_eq

theorem summandOf_value (s : BlockTerm n) : value (summandOf s) = s.polynomial := by
  simp only [summandOf, value, List.map_map]
  rfl

theorem recover_blocks (l : List Triple) (h : ∀ B ∈ l, admissible B) :
    ∃ L : List Block, L.map tripleOf = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons B l ih =>
    obtain ⟨hb,hc,hr⟩ := h B List.mem_cons_self
    obtain ⟨L, hL⟩ := ih fun B' hB => h B' (List.mem_cons_of_mem B hB)
    refine ⟨⟨B.1,B.2.1,B.2.2,hb,hc,hr⟩ :: L, ?_⟩
    rw [List.map_cons, hL]
    rfl

theorem recover_term (s : Summand) (h : legal n s) :
    ∃ S : BlockTerm n, summandOf S = s := by
  obtain ⟨L,hL⟩ := recover_blocks _ h.2.1
  have hn := h.2.2
  rw [← hL, List.map_map] at hn
  exact ⟨⟨s.1,h.1,s.2.1,s.2.2.1,L,hn⟩, by simp [summandOf, hL]⟩

theorem recover_list (l : List Summand) (h : ∀ s ∈ l, legal n s) :
    ∃ L : List (BlockTerm n), L.map summandOf = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons s l ih =>
    obtain ⟨S,rfl⟩ := recover_term s (h s List.mem_cons_self)
    obtain ⟨L, hL⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    exact ⟨S::L, by rw [List.map_cons, hL]⟩

theorem expansion_iff (p : Poly) : HasExpansion n p ↔ HasBlockExpansion n (extendCoeffs p) := by
  constructor
  · rintro ⟨l,h,he⟩
    obtain ⟨L,rfl⟩ := recover_list l h
    refine ⟨L, ?_⟩
    simpa only [List.map_map, Function.comp_def, summandOf_value] using! he
  · rintro ⟨L,he⟩
    refine ⟨L.map summandOf, ?_, ?_⟩
    · intro s hs
      obtain ⟨S,_,rfl⟩ := List.mem_map.mp hs
      exact summandOf_legal S
    · simpa only [List.map_map, Function.comp_def, summandOf_value] using! he

end HKOY.Bridge
