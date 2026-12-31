module

public import Papers.HKOYEPositivity.WordSpectral
public import Papers.HKOYEPositivity.WordPolynomial

/-! # Stability of the finite summands under cyclic sweeps

A polynomial carries a fixed number of variables and a degree. Keeping
both constraints explicit justifies every passage back and forth
between word operations and ordinary polynomial operators.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

variable {K : Type*} [Field K] {n s i : ℕ} {p r : Space K} {q t : K} {A : WordBasis K}

/-- Support restricted to one degree and length. -/
def InBlock (n s : ℕ) (p : Space K) : Prop := p.support ⊆ block n s

theorem InBlock.length (hp : InBlock n s p) : ∀ w ∈ p.support, List.length w = s :=
  fun _ hw => (mem_block.mp (hp hw)).1

theorem inBlock_iff : InBlock n s p ↔ ∀ w ∉ block n s, p w = 0 := by
  constructor
  · exact fun hp w hw => Finsupp.notMem_support_iff.mp (fun h => hw (hp h))
  · intro h w hw
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hw) (h w hn)

theorem inBlock_zero (n s : ℕ) : InBlock n s (0 : Space K) :=
  inBlock_iff.mpr fun _ _ => rfl

theorem InBlock.smul (hp : InBlock n s p) (a : K) : InBlock n s (a • p) :=
  inBlock_iff.mpr fun w hw => by rw [Finsupp.smul_apply, inBlock_iff.mp hp w hw, smul_zero]

theorem InBlock.add (hp : InBlock n s p) (hr : InBlock n s r) : InBlock n s (p + r) :=
  inBlock_iff.mpr fun w hw => by
    rw [Finsupp.add_apply, inBlock_iff.mp hp w hw, inBlock_iff.mp hr w hw, zero_add]

theorem InBlock.sub (hp : InBlock n s p) (hr : InBlock n s r) : InBlock n s (p - r) :=
  inBlock_iff.mpr fun w hw => by
    rw [Finsupp.sub_apply, inBlock_iff.mp hp w hw, inBlock_iff.mp hr w hw, sub_zero]

theorem inBlock_sum {ι : Type*} {I : Finset ι} {f : ι → Space K}
    (h : ∀ i ∈ I, InBlock n s (f i)) : InBlock n s (∑ i ∈ I, f i) := by
  apply inBlock_iff.mpr
  intro w hw
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => inBlock_iff.mp (h i hi) _ hw

theorem inBlock_Z {w : List ℕ} (hw : w ∈ block n s) : InBlock n s (Z w : Space K) := by
  apply inBlock_iff.mpr
  intro v hv
  rw [Z, Finsupp.single_apply, ite_eq_right (show w ≠ v from fun e => hv (e ▸ hw))]

theorem InBlock.cycle (hp : InBlock n s p) (t : K) : InBlock n s (ASEP.cycle t p) := by
  rw [← monomial_sum p, map_sum]
  apply inBlock_sum
  rintro (_ | ⟨a,L⟩) h
  · rw [map_smul, ASEP.cycle, linear_Z]
    exact (inBlock_Z (hp h)).smul _
  · rw [map_smul, cycle_Z]
    apply InBlock.smul
    apply InBlock.smul
    apply inBlock_Z
    have hm := mem_block.mp (hp h)
    rw [mem_block]
    simpa [add_comm] using hm

theorem Laws.word_inBlock (ha : Laws q t A) {w : List ℕ} (hw : w ∈ block n s) :
    InBlock n s (A w) :=
  fun _ hv => Homogeneous.same_block ha.homogeneous hw hv

theorem Laws.exchange_inBlock (ha : Laws q t A) (hp : InBlock n s p) (hi : i+1 < s) :
    InBlock n s (exchange q i p) := by
  rw [← expand_block ha.homogeneous hp, map_sum]
  apply inBlock_sum
  intro w hw
  obtain ⟨L,a,b,R,hl,rfl⟩ := split_adjacent (hi.trans_eq (mem_block.mp hw).1.symm)
  have hw' : L ++ b :: a :: R ∈ block n s := by
    simpa [mem_block, add_left_comm b a] using hw
  rw [← hl, map_smul, ha.exchange_at]
  apply InBlock.smul
  split
  · exact ha.word_inBlock hw'
  split
  · exact (ha.word_inBlock hw).smul _
  · exact ((ha.word_inBlock hw).smul _).add ((ha.word_inBlock hw').smul _)

theorem Laws.exchange_realize (ha : Laws q t A) (hp : InBlock n s p) (hi : i+1 < s) :
    realize (exchange q i p) = T q i (realize p) := by
  rw [← expand_block ha.homogeneous hp, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨L,a,b,R,hl,rfl⟩ := split_adjacent (hi.trans_eq (mem_block.mp hw).1.symm)
  rw [map_smul, map_smul, map_smul, map_smul, ← hl, ha.exchange_at]
  split
  · next h => rw [ha.descending _ _ _ _ h]
  split
  · next h => subst b; rw [map_smul, ha.equal]
  · rw [map_add, map_smul, map_smul, ha.ascending _ _ _ _ (by omega)]

theorem Laws.sweep_inBlock (ha : Laws q t A) (hp : InBlock n s p)
    {k : ℕ} (hi : i+k < s) : InBlock n s (sweep q i k p) := by
  induction k generalizing i with
  | zero => exact hp
  | succ k ih =>
    rw [sweep, LinearMap.comp_apply]
    exact ha.exchange_inBlock (ih (by omega)) (by omega)

theorem Laws.sweepSum_inBlock (ha : Laws q t A) (hp : InBlock n s p)
    {k : ℕ} (hi : i+k ≤ s) : InBlock n s (sweepSum q i k p) := by
  induction k generalizing i with
  | zero => exact inBlock_zero _ _
  | succ k ih =>
    rw [sweepSum, LinearMap.add_apply]
    exact (ha.sweep_inBlock hp (by omega)).add (ih (by omega))

theorem Laws.decode_symmetric_invariant (ha : Laws q t A) (hq : q ≠ 0)
    (hp : InBlock n s p)
    (hs : ∀ e : Equiv.Perm (Fin s), MvPolynomial.rename e (decode s p) = decode s p) :
    Invariant A s p := by
  apply ha.invariant hq
  intro i hi
  let a : Fin s := ⟨i, by omega⟩
  let b : Fin s := ⟨i+1,hi⟩
  have hs' : MvPolynomial.rename (Equiv.swap i (i+1)) (realize p) = realize p := by
    rw [← rename_decode hp.length, MvPolynomial.rename_rename]
    have he : Equiv.swap i (i+1) ∘ (Fin.val : Fin s → ℕ) = Fin.val ∘ Equiv.swap a b := by
      funext j
      by_cases h : j = a
      · subst j
        simp [a,b]
      by_cases h' : j = b
      · subst j
        simp [a,b]
      have ha' : j.val ≠ i := fun e => h (Fin.ext e)
      have hb' : j.val ≠ i+1 := fun e => h' (Fin.ext e)
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha' hb',
        Equiv.swap_apply_of_ne_of_ne h h']
    rw [he, ← MvPolynomial.rename_rename, hs]
  rw [exchange_long q hi hp.length, T_symmetric q i _ hs', map_smul, recover_realize hp.length]


end LeanSF.HKOYEPositivity.ASEP
