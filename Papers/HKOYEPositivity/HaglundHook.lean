module

public import Papers.HKOYEPositivity.HookProduct
public import Papers.HKOYEPositivity.HookPower
public import Papers.HKOYEPositivity.BlockCases
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Supplementary proof of Haglund's conjecture (2) for every hook Schur label

The geometric and integral identities use independent parameters. The
integer polynomial is constructed first and then evaluated at t = qᵏ.
The positive-power specialization includes every positive integer k.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open SymmetricFunction CoefficientField Certificate LowDegree

namespace Hook

/-- Mapping both arguments of the hook product commutes with any ring map. -/
theorem map_product {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x y : R) (D : YoungDiagram) (j : ℕ) :
    φ (cellProduct x y D j) = cellProduct (φ x) (φ y) D j := by
  simp only [cellProduct,cellFactor,map_prod,map_sub,map_mul,map_pow]

/-- The hook coordinate has an explicit polynomial lift if its arm fits
the first row of μ. -/
theorem coordinate_integral {n : ℕ} (μ : Nat.Partition n) (j : Fin n)
    (hj : j.val < (YoungDiagram.ofPartition μ).rowLen 0) :
    ∃ f : Polynomial ℕ, realize (Polynomial.C (f.map (Nat.castRingHom ℤ)) *
      cellProduct qVar tVar (YoungDiagram.ofPartition μ) j.val) = coordinate μ j := by
  obtain ⟨f,hf⟩ := coordinate_product μ j hj
  refine ⟨f,?_⟩
  rw [map_mul, map_product, realize_qVar, realize_tVar, hf]
  have he : realize (Polynomial.C (f.map (Nat.castRingHom ℤ))) =
      Polynomial.eval₂ (Nat.castRingHom RationalFunction) q f := by
    rw [realize, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_map, Subsingleton.elim
        ((Int.castRingHom RationalFunction).comp (Nat.castRingHom ℤ)) (Nat.castRingHom RationalFunction)]
  rw [he]

/-- At each positive power there is an integral quotient with natural
coefficients, even when a factor of the product becomes zero. -/
theorem haglund {n : ℕ} (μ : Nat.Partition n) (j : Fin n) (k : ℕ) (hk : 1 ≤ k) :
    HaglundCase μ (shape j) k := by
  by_cases h : partitionDominanceLE (shape j) μ
  · have hw := partitionDominanceLE_length _ _ (partitionDominanceLE_conjugate h)
    rw [shape_width] at hw
    have hj : j.val < (YoungDiagram.ofPartition μ).rowLen 0 := by
      rw [partitionLength, partitionDiagram_conjugate, YoungDiagram.colLen_transpose] at hw
      exact hw
    obtain ⟨f,hf⟩ := coordinate_integral μ j hj
    obtain ⟨g,hg⟩ := product_positive μ j.val k hk
    refine ⟨_,hf,f*g,?_⟩
    have he := map_product (Polynomial.evalRingHom ((Polynomial.X : Polynomial ℤ)^k))
      qVar tVar (YoungDiagram.ofPartition μ) j.val
    simp only [Polynomial.coe_evalRingHom, qVar, tVar, Polynomial.eval_C, Polynomial.eval_X] at he
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.map_mul, qVar, tVar,
      he, hg, mul_left_comm]
  exact (BlockCase.outside μ (shape j) h).haglund k hk

end Hook

/-- The hook case of Haglund positivity in all degrees. No restriction
is placed on the shape indexing Macdonald's integral form. -/
theorem HaglundCase.hook {n : ℕ} (μ ν : Nat.Partition n) (hν : IsHookPartition ν)
    (k : ℕ) (hk : 1 ≤ k) : HaglundCase μ ν k := by
  obtain ⟨j,rfl⟩ := Hook.exists_shape ν hν
  exact Hook.haglund μ j k hk

end LeanSF.HKOYEPositivity
