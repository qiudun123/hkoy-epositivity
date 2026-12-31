module

public import Papers.HKOYEPositivity.JackVector
public import Papers.HKOYEPositivity.JackExamples
public import Papers.HKOYEPositivity.TableExamples

/-! # Jack vectors and normalized integral coefficients in the earlier draft's examples

The evaluations concern the ordinary integral form and its two real
limits. The algebraic expression for F is used away from its singularities.
At one the coefficient refers to its polynomial continuation.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.PathExamples

open Filter Topology SymmetricFunction FiniteGeometric

theorem jack21_limit (a : ℝ) (ν : Nat.Partition 3) :
    Tendsto (fun t : ℝ => realElementary part21 ν (t^a) t / (1-t)^3)
      (𝓝[≠] 1) (𝓝 (if ν = part21 then a + 2 else if ν = part3 then -3*a else 0)) := by
  rw [← jack21 a ν]
  exact jackJ_limit part21 ν a

theorem jack21_coeff (a : ℝ) (ν : Nat.Partition 3) :
    (elementaryBasis ℝ 3).repr (jackJ part21 a) ν =
      if ν = part21 then a + 2 else if ν = part3 then -3*a else 0 :=
  (jackJ_coeff part21 ν a).trans (jack21 a ν)

/-- The complete degree-three vector, including the zero third coordinate. -/
theorem jack21_vector (a : ℝ) :
    jackJ part21 a = (a+2) • elementaryBasis ℝ 3 part21 -
      (3*a) • elementaryBasis ℝ 3 part3 := by
  apply (elementaryBasis ℝ 3).repr.injective
  ext ν
  have hn : part21 ≠ part3 := by decide +kernel
  rw [jack21_coeff, map_sub, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases h : ν = part21
  · subst ν
    simp [hn.symm]
  by_cases h' : ν = part3
  · subst ν
    simp [hn,h]
  simp [h, h', Ne.symm h, Ne.symm h']

theorem table_F {K : Type} [Field K] [Algebra ℚ K] (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) :
    (elementaryBasis K 7).repr (normalizedF part52 2 x) part331 =
      common x * (x + 2*x^2 + 2*x^3 + 2*x^4 + 2*x^5 + x^6) ∧
    (elementaryBasis K 7).repr (normalizedF part52 2 x) part331 =
      x^5 * qInteger x 2 ^ 4 * qInteger x 3 ^ 2 * qInteger x 5 := by
  rw [normalizedF_paths x hx h1 part52 part331 (by decide : 1 ≤ 2)]
  constructor
  · rw [sigma52, big_diagram, big_size.1, table_total]
  · exact table_factored x

theorem table_polynomial :
    positiveElementary part52 part331 (k := 2) (by decide) =
      (Polynomial.X : Polynomial ℕ)^5 * qInteger Polynomial.X 2 ^ 4 *
        qInteger Polynomial.X 3 ^ 2 * qInteger Polynomial.X 5 := by
  simp only [positiveElementary, sigma52, big_diagram, big_size.1]
  exact table_sorted_witness

theorem table_limit :
    Tendsto (fun x : ℝ => realElementary part52 part331 x (x^(-(2 : ℤ))) / (x-1)^7)
      (𝓝[≠] 1) (𝓝 720) := by
  simpa only [sigma52, big_diagram, big_size.1, table_marked, Nat.cast_ofNat] using
    jackHat_limit part52 part331 (by decide : 1 ≤ 2)

theorem table_jack :
    (elementaryBasis ℝ 7).repr (jackHat part52 2) part331 = 720 := by
  rw [jackHat_coeff part52 part331 (by decide : 1 ≤ 2), sigma52, big_diagram,
    big_size.1, table_marked, Nat.cast_ofNat]

theorem table_F_limit :
    Tendsto (fun x : ℝ => (elementaryBasis ℝ 7).repr (normalizedF part52 2 x) part331)
      (𝓝[≠] 1) (𝓝 720) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl := (((h.pow 5).mul ((Jack.qInteger_limit 2).pow 4)).mul
    ((Jack.qInteger_limit 3).pow 2)).mul (Jack.qInteger_limit 5)
  norm_num at hl
  apply hl.congr'
  filter_upwards [Jack.eventually_positive, Jack.eventually_not_one] with x hx hx'
  exact (table_F x hx.ne' hx').2.symm

end LeanSF.HKOYEPositivity.PathExamples
