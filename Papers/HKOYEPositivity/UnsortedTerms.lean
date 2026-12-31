module

public import Papers.HKOYEPositivity.JackExamples
public import Papers.HKOYEPositivity.NormalizedVector
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Cell factors and negative powers before sorting

The difference quotient makes sense on both sides of the arm bound.
The weak bound allows terms equal to zero. The example at the end
retains the original path and exhibits its exact negative monomial.
-/

@[expose] public section
namespace LeanSF.HKOYEPositivity

open Finset FiniteGeometric CoefficientField SymmetricFunction LowDegree

variable {K : Type*} [Field K] {n k : ℕ}

/-- Distribute the normalization over the cells of the actual diagram. -/
theorem normalization_product (x : K) (k : ℕ) (D : YoungDiagram) :
    x^(k * rowWeight D) / (x-1)^D.card =
      ∏ u ∈ D.cells, x^(k * cellHeight D u) / (x-1) := by
  rw [prod_div_distrib, prod_pow_eq_pow_sum, ← mul_sum, sum_cellHeight, prod_const]

/-- Signed factor for an unused cell, with no truncation of a negative difference. -/
def unsortedHook (x : K) (k : ℕ) (D : YoungDiagram) (u : ℕ × ℕ) : K :=
  (x^(k * cellHeight D u) - x^cellArm D u) / (x-1)

/-- Before any comparison of a and kL, the normalized unused factor
is the difference quotient of two powers. -/
theorem unsortedHook_eq (x : K) (hx : x ≠ 0) (k : ℕ) (D : YoungDiagram) (u : ℕ × ℕ) :
    x^(k * cellHeight D u) / (x-1) * hookFactor x ((x^k)⁻¹) D u =
      unsortedHook x k D u := by
  have hh : x^(k * cellHeight D u) * ((x^k)⁻¹)^cellHeight D u = 1 := by
    rw [pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero k hx), one_pow]
  rw [div_mul_eq_mul_div, hookFactor, mul_sub, mul_one, mul_left_comm _ (x^cellArm D u),
    hh, mul_one, unsortedHook]

/-- For a ≤ kL the difference quotient is a shifted q-integer, including
the case a = kL when the contribution vanishes. -/
theorem unsortedHook_of_le (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) {D : YoungDiagram}
    {u : ℕ × ℕ} (h : cellArm D u ≤ k * cellHeight D u) :
    unsortedHook x k D u = positiveHook x k D u := by
  rw [← unsortedHook_eq x hx, div_mul_eq_mul_div,
    positiveHook_eq x _ k (mul_inv_cancel₀ (pow_ne_zero k hx)) D u h,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr h1)]

/-- The normalized used-cell factor is a single nonnegative power. -/
theorem normalizedExit_eq (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) (k : ℕ) (e : Exit) :
    x^(k * e.h) / (x-1) * exitFactor x ((x^k)⁻¹) e = x^exitExponent k e := by
  rw [div_mul_eq_mul_div, positiveExit_eq x _ k (mul_inv_cancel₀ (pow_ne_zero k hx)) e,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr h1)]

/-- The signed summand on the original diagram. -/
def unsortedTerm (x : K) (k : ℕ) (D : YoungDiagram) (es : List Exit) : K :=
  (∏ u ∈ unused D es, unsortedHook x k D u) * pathWeight (fun e => x^exitExponent k e) es

/-- Group the normalization with the factors of a path without sorting. -/
theorem Trace.unsorted_term (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) (k : ℕ)
    {D : YoungDiagram} {b : Bool} {m : ℕ} {W : Columns} {es : List Exit}
    (p : Trace b m W es) (s : Profile D m W) :
    x^(k * rowWeight D) / (x-1)^D.card * pathTerm x ((x^k)⁻¹) D es =
      unsortedTerm x k D es := by
  rw [normalization_product, p.split_prod s, pathTerm, unsortedTerm, mul_mul_mul_comm]
  congr 1
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun u _ => unsortedHook_eq x hx k D u
  · apply trace_product_mul
    intro e he
    obtain ⟨hv,hp⟩ := p.valid_profile s e he
    obtain ⟨_, hl, _⟩ := Exit.cell_spec hv hp
    rw [cellHeight, hl, normalizedExit_eq x hx h1]

/-- A weak arm bound suffices to replace each signed summand by its
natural-coefficient version in the original diagram. -/
theorem unsortedTerm_of_le (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) {D : YoungDiagram}
    (es : List Exit) (gap : ∀ u ∈ D, cellArm D u ≤ k * cellHeight D u) :
    unsortedTerm x k D es = positivePathTerm x k D es := by
  rw [unsortedTerm, positivePathTerm]
  congr 1
  exact prod_congr rfl fun u hu => unsortedHook_of_le x hx h1 (gap u (mem_sdiff.mp hu).1)

section

variable {L : Type} [Field L] [Algebra ℚ L]

/-- Full expansion of the normalized elementary coordinate on the original
diagram, before applying any inequality. -/
theorem normalizedF_unsorted (x : L) (hx : x ≠ 0) (h1 : x ≠ 1) (μ ν : Nat.Partition n)
    (k : ℕ) :
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis L n).repr (normalizedF μ k x) ν =
      ((pairPaths μ ν).map fun p => unsortedTerm x k D p.2).sum := by
  dsimp only
  rw [normalizedF, map_smul, Finsupp.smul_apply, smul_eq_mul, macdonaldJAt_elementaryPolynomial,
    elementaryPolynomial_eval, pathSum, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨w,es⟩ hp
  simpa only [YoungDiagram.card_ofPartition] using
    Trace.unsorted_term x hx h1 k (mem_orbitPaths.mp hp).2
      (initialColumns_profile (YoungDiagram.ofPartition μ) (wordRow w))

/-- Under the weak bound, the path polynomial on μ itself is a natural
polynomial witness for its normalized coefficient, without sorting. -/
theorem normalizedF_unsorted_of_le (x : L) (hx : x ≠ 0) (h1 : x ≠ 1)
    (μ ν : Nat.Partition n)
    (gap : ∀ u ∈ YoungDiagram.ofPartition μ, cellArm (YoungDiagram.ofPartition μ) u ≤
      k * cellHeight (YoungDiagram.ofPartition μ) u) :
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis L n).repr (normalizedF μ k x) ν =
      naturalAt x (positivePathSum Polynomial.X k D wordRow (orbitWords (D.rowLen 0) ν)) := by
  dsimp only
  rw [normalizedF_unsorted x hx h1, map_positivePathSum, naturalAt_X, positivePathSum]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun p _ => unsortedTerm_of_le x hx h1 p.2 gap

end

namespace PathExamples

/-- Unused cells and powers of the used-cell monomials in the four
successful paths from 3200 for μ = (4,1) and λ = (3,2). -/
theorem fourOne_signed_data :
    (diagramPaths fourOne (wordRow [3,2,0,0])).map
      (fun es => (unused fourOne es, es.map (exitExponent 1))) =
      [({(0,0),(0,3),(1,0)}, [0,1]), ({(0,3),(1,0)}, [0,1,2]),
       ({(0,0),(0,3),(1,0)}, [0,0]), ({(0,3),(1,0)}, [0,0,2])] := by
  obtain ⟨ha,_,hc,hd,he,hf⟩ := fourOne_cells
  rw [diagramPaths, show fourOne.card = 5 by decide +kernel]
  simp only [initialColumns, ha, List.range_succ, List.range_zero,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, hc, hd, he, hf]
  decide +kernel

/-- The three possible unused factors are −x², 1 and 1. In particular
the first factor involves a height of two and an arm of three. -/
theorem fourOne_signed_factors (x : K) (h1 : x ≠ 1) :
    unsortedHook x 1 fourOne (0,0) = -(x^2) ∧
    unsortedHook x 1 fourOne (0,3) = 1 ∧
    unsortedHook x 1 fourOne (1,0) = 1 := by
  obtain ⟨ha,hb,hc,_,_,hf⟩ := fourOne_cells
  simp only [unsortedHook, cellHeight, cellArm, ha, hb, hc, hf, Nat.one_mul,
    div_eq_iff (sub_ne_zero.mpr h1)]
  norm_num
  ring

/-- The negative terms are ordinary signed monomials in the normalized
formula, before any limit is taken. The two other paths give the opposite
monomials. -/
theorem fourOne_signed_terms (x : K) (h1 : x ≠ 1) :
    ((diagramPaths fourOne (wordRow [3,2,0,0])).map fun es => unsortedTerm x 1 fourOne es) =
      [-(x^3), x^3, -(x^2), x^2] := by
  let f (v : Finset (ℕ × ℕ) × List ℕ) :=
    (∏ u ∈ v.1, unsortedHook x 1 fourOne u) * (v.2.map (fun r => x^r)).prod
  have h (es : List Exit) : unsortedTerm x 1 fourOne es =
      f (unused fourOne es, es.map (exitExponent 1)) := by
    simp only [f, List.map_map, Function.comp_def, unsortedTerm, pathWeight]
  obtain ⟨ha,hb,hc⟩ := fourOne_signed_factors x h1
  simp_rw [h]
  have hm := congrArg (List.map f) fourOne_signed_data
  rw [List.map_map] at hm
  refine hm.trans ?_
  simp [f, ha, hb, hc]
  constructor <;> ring

/-- These are genuine summands of the (3,2) coordinate, with the
original specialization x^N/(x−1)^5 and t=x⁻¹. -/
theorem fourOne_negative_example (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) :
    let D := YoungDiagram.ofPartition part41
    let paths := diagramPaths D (wordRow [3,2,0,0])
    (∀ es ∈ paths, ([3,2,0,0], es) ∈ pairPaths part41 part32) ∧
      (paths.map fun es => x^rowWeight D / (x-1)^5 * pathTerm x x⁻¹ D es) =
        [-(x^3), x^3, -(x^2), x^2] := by
  dsimp only
  constructor
  · intro es he
    apply mem_pairPaths.mpr
    rw [fourOne_diagram, fourOne_cells.1]
    rw [fourOne_diagram] at he
    exact ⟨mem_orbitWords.mpr ⟨rfl,rfl,rfl⟩, mem_diagramPaths.mp he⟩
  · rw [fourOne_diagram, ← fourOne_signed_terms x h1]
    apply List.map_congr_left
    intro es he
    simpa only [one_mul, pow_one, show fourOne.card = 5 by decide +kernel] using
      Trace.unsorted_term x hx h1 1 (mem_diagramPaths.mp he)
        (initialColumns_profile fourOne (wordRow [3,2,0,0]))

/-- Neither negative monomial in the preceding example belongs to ℕ[q].
Evaluating a putative identity at one detects the negative coefficient. -/
theorem negative_monomial_not_natural (m : ℕ) :
    ¬ ∃ p : Polynomial ℕ, naturalAt q p = -(q^m) := by
  rintro ⟨p,hp⟩
  have hz : p + Polynomial.X^m = 0 := by
    apply naturalAt_q_injective
    rw [map_add, map_pow, naturalAt_X, hp, neg_add_cancel, map_zero]
  have h := congrArg (Polynomial.eval 1) hz
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Polynomial.eval_zero] at h
  omega

end PathExamples

end LeanSF.HKOYEPositivity
