module

public import Papers.HKOYEPositivity.GeneralBlocks
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Products of independently certified block expansions -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Certificate

variable {n m p r w : ℕ}

/-- Combine the two shifts, rational weights, and lists of factors. -/
def BlockTerm.times (u : BlockTerm n) (v : BlockTerm m) : BlockTerm (n+m) where
  weight := u.weight * v.weight
  weight_pos := mul_pos u.weight_pos v.weight_pos
  qShift := u.qShift + v.qShift
  tShift := u.tShift + v.tShift
  blocks := u.blocks ++ v.blocks
  length_eq := by
    rw [totalLength, List.map_append, List.sum_append]
    exact congrArg₂ Nat.add u.length_eq v.length_eq

/-- Multiplicativity of the bivariate Laurent polynomial. -/
theorem BlockTerm.times_polynomial (u : BlockTerm n) (v : BlockTerm m) :
    (u.times v).polynomial = u.polynomial * v.polynomial := by
  simp only [BlockTerm.polynomial, BlockTerm.times, blockProduct, monomial,
    map_mul, List.map_append, List.prod_append, pow_add, LaurentPolynomial.T_add]
  ring

/-- Block expansions distribute over the two lists of terms. -/
theorem HasBlockExpansion.mul {P Q : Bivariate} (hp : HasBlockExpansion n P)
    (hq : HasBlockExpansion m Q) : HasBlockExpansion (n+m) (P*Q) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  refine ⟨a.flatMap (fun u => b.map (BlockTerm.times u)), ?_⟩
  induction a with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons, List.sum_cons, add_mul, ih, List.flatMap_cons, List.map_append, List.sum_append]
    congr 1
    clear ih
    induction b with
    | nil => simp
    | cons v l ih' =>
      rw [List.map_cons, List.sum_cons, mul_add, List.map_cons, List.map_cons,
        List.sum_cons, BlockTerm.times_polynomial]
      exact congrArg (_ + ·) ih'

/-- Integral and Laurent witnesses for a scalar of prescribed block length. -/
def BlockValue (n : ℕ) (z : RationalFunction) : Prop :=
  ∃ P : Poly, realize P = z ∧ HasBlockExpansion n (extendCoeffs P)

/-- Multiplication adds block lengths. -/
theorem BlockValue.mul {a b : RationalFunction} (ha : BlockValue n a) (hb : BlockValue m b) :
    BlockValue (n+m) (a*b) := by
  obtain ⟨P,rfl,hP⟩ := ha
  obtain ⟨Q,rfl,hQ⟩ := hb
  exact ⟨P*Q, map_mul _ _ _, by rw [map_mul]; exact hP.mul hQ⟩

/-- The empty product has length zero. -/
theorem BlockValue.one : BlockValue 0 1 := by
  refine ⟨1, map_one _, ?_⟩
  simpa [monomial, blockProduct] using single_expansion [] (n := 0) rfl 0

/-- Each ordinary arm and inclusive leg contributes one block. -/
theorem BlockValue.simple (a b : ℕ) (hb : 0 < b) : BlockValue 1 (1-q^a*t^b) := by
  refine ⟨simpleFactor a b, realize_simpleFactor a b, ?_⟩
  rw [extend_simpleFactor a b hb]
  simpa [monomial, blockProduct] using single_expansion [simpleBlock a b] (n := 1) rfl 0

/-- Indexed products, allowing each index to account for its own number of cells. -/
theorem BlockValue.prod {ι : Type*} (s : Finset ι) (f : ι → RationalFunction) (l : ι → ℕ)
    (h : ∀ i ∈ s, BlockValue (l i) (f i)) : BlockValue (∑ i ∈ s, l i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end LeanSF.HKOYEPositivity
