module

public import Papers.HKOYEPositivity.NormalizedVector
public import Papers.HKOYEPositivity.JackLimit
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Jack symmetric functions by specialization of the integral form

The real limits are taken in the finite space of elementary coordinates.
Both vectors are defined by limits of the integral form. The path formulas
supply convergence and evaluate the limits, even at exceptional parameters.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open Filter Topology SymmetricFunction

variable {n k : ℕ}

/-- Coordinates in the actual integral specialization. -/
noncomputable def realElementary (μ ν : Nat.Partition n) (x y : ℝ) : ℝ :=
  (elementaryBasis ℝ n).repr ⟨macdonaldJAt μ x y, macdonaldJAt_homogeneous μ x y⟩ ν

theorem realElementary_paths (μ ν : Nat.Partition n) (x y : ℝ) :
    let D := YoungDiagram.ofPartition μ
    realElementary μ ν x y = pathSum x y D wordRow (orbitWords (D.rowLen 0) ν) :=
  (macdonaldJAt_elementaryPolynomial μ ν x y).trans (elementaryPolynomial_eval x y μ ν)

/-- Jack integral form with an arbitrary real parameter. -/
noncomputable def jackJ (μ : Nat.Partition n) (a : ℝ) : homogeneousSubmodule ℝ n :=
  ∑ ν : Nat.Partition n, limUnder (𝓝[≠] (1 : ℝ))
    (fun t : ℝ => realElementary μ ν (t^a) t / (1-t)^n) • elementaryBasis ℝ n ν

/-- The negative-power limit of Haglund, Kim, Oh and Yoo. -/
noncomputable def jackHat (μ : Nat.Partition n) (k : ℕ) : homogeneousSubmodule ℝ n :=
  ∑ ν : Nat.Partition n, limUnder (𝓝[≠] (1 : ℝ))
    (fun x : ℝ => realElementary μ ν x (x^(-(k : ℤ))) / (x-1)^n) • elementaryBasis ℝ n ν

theorem jackJ_limit (μ ν : Nat.Partition n) (a : ℝ) :
    let D := YoungDiagram.ofPartition μ
    Tendsto (fun t : ℝ => realElementary μ ν (t^a) t / (1-t)^n)
      (𝓝[≠] 1) (𝓝 (jackPathSum a D wordRow (orbitWords (D.rowLen 0) ν))) := by
  simpa only [realElementary_paths, YoungDiagram.card_ofPartition] using
    jack_limit a (YoungDiagram.ofPartition μ) wordRow
      (orbitWords ((YoungDiagram.ofPartition μ).rowLen 0) ν)

theorem jackJ_coeff (μ ν : Nat.Partition n) (a : ℝ) :
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis ℝ n).repr (jackJ μ a) ν =
      jackPathSum a D wordRow (orbitWords (D.rowLen 0) ν) := by
  classical
  simp [jackJ, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply,
    (jackJ_limit μ ν a).limUnder_eq]

theorem jackHat_limit (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    Tendsto (fun x : ℝ => realElementary μ ν x (x^(-(k : ℤ))) / (x-1)^n)
      (𝓝[≠] 1) (𝓝 (Fintype.card (MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν)) : ℝ)) := by
  refine jack_sorted_count μ hk (realElementary μ ν) wordRow (orbitWords_nodup _ _) ?_
  filter_upwards [Jack.eventually_positive] with x hx
  have he := congrArg (fun f => (elementaryBasis ℝ n).repr f ν)
    (integralVector_sigma x hx.ne' μ hk)
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, integralVector_coeff,
    realElementary, macdonaldJAt_elementaryPolynomial, elementaryPolynomial_eval,
    zpow_neg, zpow_natCast] using he

theorem jackHat_coeff (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    (elementaryBasis ℝ n).repr (jackHat μ k) ν =
      (Fintype.card (MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν)) : ℝ) := by
  classical
  simp [-zpow_neg, jackHat, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply,
    (jackHat_limit μ ν hk).limUnder_eq]

theorem jackHat_scale (μ : Nat.Partition n) (hk : 1 ≤ k) :
    jackHat μ k = (k : ℝ)^n • jackJ μ (-1 / (k : ℝ)) := by
  apply (elementaryBasis ℝ n).repr.injective
  ext ν
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, jackHat_coeff μ ν hk, jackJ_coeff]
  exact tendsto_nhds_unique (jackHat_limit μ ν hk)
    (Jack.transfer hk (realElementary μ ν) _ (jackJ_limit μ ν _))

theorem jackHat_product (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    (elementaryBasis ℝ n).repr (jackHat μ k) ν =
      (((orbitPaths D wordRow (orbitWords (D.rowLen 0) ν)).map
        (fun p => ∏ u ∈ unused D p.2, (k * cellHeight D u - cellArm D u))).sum : ℕ) := by
  rw [jackHat_coeff μ ν hk, marked_card _ _ _ (orbitWords_nodup _ _)]

theorem jackHat_signed (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis ℝ n).repr (jackHat μ k) ν =
      ((orbitPaths D wordRow (orbitWords (D.rowLen 0) ν)).map
        (fun p => ∏ u ∈ unused D p.2, ((k : ℝ) * cellHeight D u - (cellArm D u : ℝ)))).sum := by
  rw [jackHat_coeff μ ν hk]
  refine tendsto_nhds_unique (jackHat_limit μ ν hk) ?_
  simpa only [realElementary_paths, YoungDiagram.card_ofPartition] using
    jack_signed_limit hk (YoungDiagram.ofPartition μ) wordRow
      (orbitWords ((YoungDiagram.ofPartition μ).rowLen 0) ν)

theorem jackHat_extension (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    (elementaryBasis ℝ n).repr (jackHat μ k) ν = ((positiveElementary μ ν hk).eval 1 : ℕ) := by
  rw [positiveElementary_at_one, jackHat_coeff μ ν hk]

/-- Convergence in the entire finite space of degree-n elementary coordinates. -/
theorem jackJ_converges (μ : Nat.Partition n) (a : ℝ) :
    Tendsto (fun t : ℝ => fun ν => realElementary μ ν (t^a) t / (1-t)^n)
      (𝓝[≠] 1) (𝓝 (fun ν => (elementaryBasis ℝ n).repr (jackJ μ a) ν)) := by
  apply tendsto_pi_nhds.mpr
  intro ν
  rw [jackJ_coeff]
  exact jackJ_limit μ ν a

theorem jackHat_converges (μ : Nat.Partition n) (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ => fun ν => realElementary μ ν x (x^(-(k : ℤ))) / (x-1)^n)
      (𝓝[≠] 1) (𝓝 (fun ν => (elementaryBasis ℝ n).repr (jackHat μ k) ν)) := by
  apply tendsto_pi_nhds.mpr
  intro ν
  rw [jackHat_coeff μ ν hk]
  exact jackHat_limit μ ν hk

end LeanSF.HKOYEPositivity
