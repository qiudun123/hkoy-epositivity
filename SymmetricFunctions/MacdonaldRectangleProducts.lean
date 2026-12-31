module

public import SymmetricFunctions.MacdonaldRectangleEquation
public import SymmetricFunctions.MacdonaldRectangleParameters

import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Complement symmetry of finite Schur and Macdonald polynomials -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K L : Type*} [Field K] [Field L] {N w m n : ℕ}
  {μ : Nat.Partition n} {ν : Nat.Partition m} {P : MvPolynomial (Fin N) K}

/-- The zero weight retains the full equation. -/
theorem lead_zero (D P : MvPolynomial (Fin N) K) : lead (fun _ => 0) D P = P := by
  have hw (d : Fin N →₀ ℕ) : Finsupp.weight (fun _ => (0 : ℕ)) d = 0 := by
    simp [Finsupp.weight_eq_sum]
  have he : weightedTotalDegree (fun _ => (0 : ℕ)) D = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [weightedTotalDegree]
    exact Finset.sup_le_iff.mpr fun i _ => (hw i).le
  ext d
  rw [lead, he, coeff_weightedHomogeneousComponent, ite_eq_left (hw d)]

/-- Full uniqueness, obtained using the trivial first filtration. -/
theorem Regular.unique {a b : K} {Q : MvPolynomial (Fin N) K} (h : Regular a b μ P)
    (h' : Regular a b μ Q) (hs : Separates a b N μ) : P = Q := by
  apply Equation.unique (w := fun _ => 0) (fun _ _ _ => le_rfl) hs h.1 h'.1
  · simp only [lead_zero]
    exact h.2.2
  · simp only [lead_zero]
    exact h'.2.2
  · exact h.2.1.trans h'.2.1.symm

/-- Reflection carries the inverse equation for a symmetric, homogeneous,
monic polynomial to the ordinary equation of its complementary shape. -/
theorem Regular.reflect {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Regular a⁻¹ b⁻¹ μ P) (hc : RectangleComplement N w μ ν) (hp : P.IsSymmetric)
    (hh : P.IsHomogeneous n) : Regular a b ν (reflect w P) :=
  ⟨h.1.reflect hc hh, (coeff_reflect_rows hc h.1 hp).trans h.2.1,
    h.2.2.reflect ha hb hc h.1⟩

open CoefficientField SymmetricFunction

/-- Invert both parameters of an eigenfunction fixed by parameter inversion. -/
theorem Regular.inverse {b : RationalFunction} {P : MvPolynomial (Fin N) RationalFunction}
    (h : Regular q b μ P) (hb : parameterInversion b = b⁻¹)
    (hp : MvPolynomial.map parameterInversion.toRingHom P = P) :
    Regular q⁻¹ b⁻¹ μ P := by
  refine ⟨h.1,h.2.1,?_⟩
  have hh := h.2.2.map parameterInversion.toRingHom
  rw [show parameterInversion.toRingHom q = _ from parameterInversion_q,
    show parameterInversion.toRingHom b = _ from hb, hp] at hh
  exact hh

/-- In a finite alphabet, complementing a partition reflects the Schur polynomial. -/
theorem reflect_schur (h : RectangleComplement N w μ ν) :
    reflect w (finiteSchur RationalFunction N μ) = finiteSchur RationalFunction N ν := by
  have hq : q ≠ 0 := parameter_ne_zero 0
  have hp : MvPolynomial.map parameterInversion.toRingHom (finiteSchur RationalFunction N μ) =
      finiteSchur RationalFunction N μ := by
    rw [← specialize_schur, ← specialize_mapCoefficients, mapCoefficients_schur]
  have hi := (regular_schur _ _ h.1).inverse (by rw [map_inv₀, parameterInversion_q]) hp
  exact (hi.reflect hq (inv_ne_zero hq) h (finiteSchur_isSymmetric _ _ _)
    (finiteSchur_isHomogeneous _ _ _)).unique (regular_schur _ _ h.2.1) (separates_reciprocal _ _)

/-- The corresponding reflection identity for ordinary Macdonald P. -/
theorem reflect_macdonald (h : RectangleComplement N w μ ν) :
    reflect w (finiteMacdonaldP N μ) = finiteMacdonaldP N ν := by
  have hq : q ≠ 0 := parameter_ne_zero 0
  have ht : t ≠ 0 := parameter_ne_zero 1
  have hp : MvPolynomial.map parameterInversion.toRingHom (finiteMacdonaldP N μ) =
      finiteMacdonaldP N μ := by
    rw [finiteMacdonaldP, ← specialize_mapCoefficients, ← coefficientInversion_apply,
      coefficientInversion_macdonaldP]
  have hi := (regular_macdonald _ _ h.1).inverse (by rw [map_inv₀, parameterInversion_t]) hp
  have hh : (finiteMacdonaldP N μ).IsSymmetric := (specialize RationalFunction N (macdonaldP μ)).property
  exact (hi.reflect hq (inv_ne_zero ht) h hh (specialize_isHomogeneous _ (macdonaldP_isHomogeneous μ)
    N)).unique (regular_macdonald _ _ h.2.1) (separates_macdonald _ _)

end LeanSF.FiniteKernel.Prefix
