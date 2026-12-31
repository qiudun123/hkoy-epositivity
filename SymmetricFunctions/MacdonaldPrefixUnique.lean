module

public import SymmetricFunctions.MacdonaldPrefixRank
public import SymmetricFunctions.AlternantCoefficients

/-! # A prescribed dominant coefficient determines a prefix eigenvector -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K : Type*} [Field K] {N r s m n p : ℕ}

/-- The padded row exponent in an arbitrary finite alphabet. -/
noncomputable def rows (N : ℕ) (μ : Nat.Partition n) : Fin N →₀ ℕ :=
  alphabetExponent (fun i => partitionPaddedRow μ i)

/-- Every subset of variables has degree bounded by the corresponding
largest row sum. This condition does not require symmetry. -/
def Dominated (μ : Nat.Partition n) (P : MvPolynomial (Fin N) K) : Prop :=
  ∀ S : Finset (Fin N), weightedTotalDegree (subsetWeight S) P ≤ partitionRowPrefix μ S.card

/-- Spectral separation on the exponents lying below a dominant label. -/
def Separates (a b : K) (N : ℕ) (μ : Nat.Partition n) : Prop :=
  ∀ d : Fin N →₀ ℕ, (∀ S : Finset (Fin N), ∑ i ∈ S, d i ≤ partitionRowPrefix μ S.card) →
    spectrum a b d = spectrum a b (rows N μ) → d = rows N μ

variable {a b c : K} {P Q : MvPolynomial (Fin N) K} {μ : Nat.Partition n}
  {w : Fin N → ℕ}

/-- Explicit coefficient of a rescaled polynomial. -/
theorem coeff_variableRescale (i : Fin N) (a : K) (d : Fin N →₀ ℕ)
    (P : MvPolynomial (Fin N) K) : (variableRescale i a P).coeff d = P.coeff d * a ^ d i := by
  rw [P.as_sum, map_sum, coeff_sum, coeff_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [PolynomialWeight.variableRescale_monomial, coeff_monomial, coeff_monomial]
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

/-- An exponent in the highest rank part of an initial solution has
precisely the given spectrum. -/
theorem Equation.spectrum_of_mem (hw : Antitone w)
    (h : Equation a c (lead w (den K N) (den K N)) (fun i => lead w (den K N) (wt b i)) P)
    {d : Fin N →₀ ℕ} (hd : d ∈ (lead (rankWeight N) P P).support) :
    spectrum a b d = c := by
  have he := congrArg (fun U : MvPolynomial (Fin N) K => U.coeff d) (h.rank hw)
  simp only [coeff_sum, coeff_C_mul, coeff_variableRescale] at he
  apply mul_right_cancel₀ (mem_support_iff.mp hd)
  rw [spectrum, Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  rw [mul_assoc, mul_comm (a ^ d i)]

/-- A spectral label is rigid even in the absence of full symmetry of
the solution, which is important at a cut in the alphabet. -/
theorem Equation.unique (hw : Antitone w) (hs : Separates a b N μ)
    (hP : Dominated μ P) (hQ : Dominated μ Q)
    (ep : Equation a (spectrum a b (rows N μ)) (lead w (den K N) (den K N))
      (fun i => lead w (den K N) (wt b i)) P)
    (eq : Equation a (spectrum a b (rows N μ)) (lead w (den K N) (den K N))
      (fun i => lead w (den K N) (wt b i)) Q)
    (hc : P.coeff (rows N μ) = Q.coeff (rows N μ)) : P = Q := by
  by_contra hne
  have ht := weightedComponent_top_ne_zero K (rankWeight N) (P-Q) (sub_ne_zero.mpr hne)
  obtain ⟨d,hd⟩ := support_nonempty.mpr ht
  have hm : d ∈ (P-Q).support := by
    rw [mem_support_iff] at hd ⊢
    intro h
    rw [coeff_weightedHomogeneousComponent, h, ite_self] at hd
    exact hd rfl
  have hb (S : Finset (Fin N)) : ∑ i ∈ S, d i ≤ partitionRowPrefix μ S.card := by
    rw [← weight_subsetWeight]
    exact (le_weightedTotalDegree _ hm).trans
      ((PolynomialWeight.weightedTotalDegree_sub_le K _ P Q).trans (max_le (hP S) (hQ S)))
  have he := hs d hb ((ep.sub eq).spectrum_of_mem hw hd)
  rw [he, mem_support_iff, coeff_sub, hc] at hm
  exact hm (sub_self _)

end LeanSF.FiniteKernel.Prefix
