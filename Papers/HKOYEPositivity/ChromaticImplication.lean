module

public import Papers.HKOYEPositivity.JackVector
public import Mathlib.RingTheory.Binomial

/-! # The chromatic implication for the negative Jack limit

The graph expansion in Question 7.1 of Haglund, Kim, Oh and Yoo and the
unit-interval positivity theorem used in their observation are separate
hypotheses. The implication uses the proper coloring sum on every finite
alphabet. The unconditional path theorem is independent of both hypotheses.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Chromatic

open Filter Topology SymmetricFunction
open scoped Classical

variable {n k : ℕ}

/-- Dyck paths in column-height coordinates. With indices starting at zero,
column i has height h(i)+1, weakly increasing and at least i+1. -/
abbrev Dyck (n : ℕ) := {h : Fin n → Fin n // Monotone h ∧ ∀ i, i ≤ h i}

/-- The associated natural unit interval order, in its strict convention. -/
def precedes (h : Dyck n) (i j : Fin n) : Prop := h.val i < j

/-- Irreflexivity follows from the diagonal bound. -/
theorem precedes_irrefl (h : Dyck n) (i : Fin n) : ¬ precedes h i i :=
  not_lt_of_ge (h.property.2 i)

/-- The interval order is transitive. -/
theorem precedes_trans (h : Dyck n) {i j l : Fin n}
    (hij : precedes h i j) (hjl : precedes h j l) : precedes h i l :=
  lt_trans (lt_of_lt_of_le hij (h.property.2 j)) hjl

/-- The edges of the unit interval graph, as an undirected adjacency relation. -/
def adjacent (h : Dyck n) (i j : Fin n) : Prop :=
  (i < j ∧ j ≤ h.val i) ∨ (j < i ∧ i ≤ h.val j)

/-- The graph is precisely the incomparability graph of this order. -/
theorem adjacent_iff (h : Dyck n) (i j : Fin n) :
    adjacent h i j ↔ i ≠ j ∧ ¬ precedes h i j ∧ ¬ precedes h j i := by
  have hi := h.property.2 i
  have hj := h.property.2 j
  unfold adjacent precedes
  omega

/-- Proper colorings with N colors, using color indices 0 through N−1. -/
abbrev Proper (h : Dyck n) (N : ℕ) :=
  {c : Fin n → Fin N // ∀ i j, adjacent h i j → c i ≠ c j}

/-- The chromatic symmetric function on the first N variables, computed
as a sum of coloring monomials. All finite alphabets are retained. -/
noncomputable def coloringSum (h : Dyck n) (N : ℕ) : MvPolynomial (Fin N) ℝ :=
  ∑ c : Proper h N, ∏ i : Fin n, MvPolynomial.X (c.val i)

/-- An ordered set partition into r nonempty blocks is a surjection to
the r ordered block labels. No quotient by permutations of blocks is taken. -/
abbrev OrderedBlocks (n r : ℕ) := {b : Fin n → Fin r // Function.Surjective b}

/-- One Dyck path for each ordered set partition. The block count is r+1,
running from one through n. The assignment is independent of the parameter. -/
abbrev Assignment (n : ℕ) := (r : Fin n) → OrderedBlocks n (r.val+1) → Dyck n

/-- The graph-side hypothesis used in the observation, namely Hikita's
nonnegativity for these graphs at the chromatic parameter 1. -/
def HikitaInput (n : ℕ) : Prop :=
  ∀ h : Dyck n, ∃ f : homogeneousSubmodule ℝ n,
    (∀ N, homogeneousPolynomialSpecialize ℝ N n f = coloringSum h N) ∧
    (∀ ν, 0 ≤ (elementaryBasis ℝ n).repr f ν)

/-- The requested chromatic expansion, equation (7.2) of Haglund, Kim, Oh
and Yoo, with the left side specified by the real limit in every coordinate.
The same assignment must work at all parameters and in every finite alphabet. -/
def OrderedExpansion (μ : Nat.Partition n) : Prop :=
  ∃ π : Assignment n, ∀ a : ℝ, ∃ g : homogeneousSubmodule ℝ n,
    (∀ ν, Tendsto (fun x : ℝ => realElementary μ ν x (x ^ (-a)) / (x-1)^n)
      (𝓝[≠] 1) (𝓝 ((elementaryBasis ℝ n).repr g ν))) ∧
    (∀ N, homogeneousPolynomialSpecialize ℝ N n g =
      ∑ r : Fin n, Ring.choose a (r.val+1) •
        ∑ S : OrderedBlocks n (r.val+1), coloringSum (π r S) N)

/-- The positive-integer instance still uses all ordered partitions.
Terms with more than k blocks automatically have zero multiplicity. -/
def IntegerExpansion (μ : Nat.Partition n) (k : ℕ) (π : Assignment n) : Prop :=
  ∀ N, homogeneousPolynomialSpecialize ℝ N n (jackHat μ k) =
    ∑ r : Fin n, (Nat.choose k (r.val+1) : ℝ) •
      ∑ S : OrderedBlocks n (r.val+1), coloringSum (π r S) N

/-- Specialization at positive integers identifies the limit with the actual
negative Jack vector and converts the binomial polynomials to natural numbers. -/
theorem OrderedExpansion.integer {μ : Nat.Partition n} (h : OrderedExpansion μ) :
    ∃ π : Assignment n, ∀ k : ℕ, 1 ≤ k → IntegerExpansion μ k π := by
  obtain ⟨π,hπ⟩ := h
  refine ⟨π, ?_⟩
  intro k _
  obtain ⟨g,hg,he⟩ := hπ k
  have hj : jackHat μ k = g := by
    apply (elementaryBasis ℝ n).repr.injective
    ext ν
    have hl : Tendsto (fun x : ℝ => realElementary μ ν x (x^(-(k : ℤ))) / (x-1)^n)
        (𝓝[≠] 1) (𝓝 ((elementaryBasis ℝ n).repr g ν)) := by
      simpa only [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast] using hg ν
    simp only [jackHat, map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hl.limUnder_eq
  intro N
  rw [hj,he]
  simp only [Ring.choose_natCast]

/-- A single integer instance and the graph theorem give the inequality.
Faithfulness in n variables lifts the coloring identity to the degree-n
component before taking its elementary coordinates. -/
theorem IntegerExpansion.nonnegative {μ : Nat.Partition n} {π : Assignment n}
    (he : IntegerExpansion μ k π) (hh : HikitaInput n) (ν : Nat.Partition n) :
    0 ≤ (elementaryBasis ℝ n).repr (jackHat μ k) ν := by
  choose f hf hpos using hh
  have hJ : jackHat μ k = ∑ r : Fin n, (Nat.choose k (r.val+1) : ℝ) •
      ∑ S : OrderedBlocks n (r.val+1), f (π r S) := by
    apply homogeneousPolynomialSpecialize_injective ℝ (le_refl n)
    rw [he n]
    simp only [map_sum, map_smul, hf]
  rw [hJ]
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun r _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => hpos _ _)

/-- Integrality alone follows from the signed path limit on the original
shape. No positivity of these summands or of the sorted expansion is used. -/
theorem jackHat_integer (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    ∃ z : ℤ, (elementaryBasis ℝ n).repr (jackHat μ k) ν = (z : ℝ) := by
  let D := YoungDiagram.ofPartition μ
  let paths := orbitPaths D wordRow (orbitWords (D.rowLen 0) ν)
  refine ⟨(paths.map (fun p =>
    ∏ u ∈ unused D p.2, ((k : ℤ) * cellHeight D u - (cellArm D u : ℤ)))).sum, ?_⟩
  have hl : Tendsto (fun x : ℝ => realElementary μ ν x (x^(-(k : ℤ))) / (x-1)^n)
      (𝓝[≠] 1) (𝓝 (paths.map (fun p => ∏ u ∈ unused D p.2,
        ((k : ℝ) * cellHeight D u - (cellArm D u : ℝ)))).sum) := by
    simpa only [paths, D, realElementary_paths, YoungDiagram.card_ofPartition] using
      jack_signed_limit hk (YoungDiagram.ofPartition μ) wordRow
        (orbitWords ((YoungDiagram.ofPartition μ).rowLen 0) ν)
  simp [-zpow_neg, jackHat, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply,
    hl.limUnder_eq, Int.cast_list_sum, List.map_map, Function.comp_def]

/-- The implication in the concluding remarks. The hypothesized assignment
is independent of k, and the conclusion is an actual natural coefficient. -/
theorem orderedExpansion_implies_positive {μ : Nat.Partition n}
    (hh : HikitaInput n) (he : OrderedExpansion μ) (hk : 1 ≤ k) (ν : Nat.Partition n) :
    ∃ m : ℕ, (elementaryBasis ℝ n).repr (jackHat μ k) ν = (m : ℝ) := by
  obtain ⟨π,hπ⟩ := he.integer
  have hp := (hπ k hk).nonnegative hh ν
  obtain ⟨z,hz⟩ := jackHat_integer μ ν hk
  rw [hz] at hp
  have h : 0 ≤ z := by exact_mod_cast hp
  refine ⟨z.toNat, hz.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg h).symm

/-- An affirmative answer to HKOY Question 7.1, with its positive-size
restriction. The binomial sum starts at one, so size zero is excluded. -/
def Question : Prop :=
  ∀ d : ℕ, 0 < d → ∀ μ : Nat.Partition d, OrderedExpansion μ

/-- HKOY's implication on the original range. Neither of the two
hypotheses is needed for the direct marked-path proof. -/
theorem Question.implies_positive (answer : Question)
    (graphs : ∀ d : ℕ, 0 < d → HikitaInput d)
    (hn : 0 < n) (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    ∃ m : ℕ, (elementaryBasis ℝ n).repr (jackHat μ k) ν = (m : ℝ) :=
  orderedExpansion_implies_positive (graphs n hn) (answer n hn μ) hk ν

end LeanSF.HKOYEPositivity.Chromatic
