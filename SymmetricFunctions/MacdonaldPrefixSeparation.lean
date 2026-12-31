module

public import SymmetricFunctions.MacdonaldPrefixUnique
public import SymmetricFunctions.DiagramSpectralData
public import SymmetricFunctions.SchurAlternant
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Spectral separation for independent and reciprocal parameters -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

open CoefficientField

variable {N n : ℕ}

/-- Each of the distinct monomials on the right must occur on the left. -/
theorem exists_cell_of_sum_eq {ι : Type*} [Fintype ι] (f g : ι → ℕ × ℕ)
    (hg : Function.Injective g)
    (he : ∑ i, cellParameterWeight (f i) = ∑ i, cellParameterWeight (g i)) (i : ι) :
    ∃ j, f j = g i := by
  classical
  have hp : ∑ i, cellParameterMonomial (f i) = ∑ i, cellParameterMonomial (g i) := by
    apply polynomialEmbedding_injective
    simpa only [map_sum, polynomialEmbedding_cellParameterMonomial] using he
  have hc := congrArg (fun P : ParameterPolynomial => P.coeff (cellParameterExponent (g i))) hp
  by_contra! hn
  simp [cellParameterMonomial, coeff_monomial, cellParameterExponent_injective.eq_iff,
    hg.eq_iff, hn] at hc

/-- Independent parameters separate every exponent, without assuming support bounds. -/
theorem separates_independent (N : ℕ) (μ : Nat.Partition n) : Separates q t N μ := by
  intro d _ he
  have hh := exists_cell_of_sum_eq (fun i : Fin N => (i.val, d i))
    (fun i : Fin N => (i.val, rows N μ i))
    (fun _ _ h => Fin.ext (congrArg Prod.fst h)) (by
      simpa only [spectrum, cellParameterWeight, mul_comm] using he)
  ext i
  obtain ⟨j,hj⟩ := hh i
  obtain rfl : j = i := Fin.ext (congrArg Prod.fst hj)
  exact congrArg Prod.snd hj

/-- Reciprocal shift parameters turn the spectrum into the staircase-shifted
power sum, after clearing one common power. -/
theorem spectrum_reciprocal (d : Fin N → ℕ) :
    q ^ (N-1) * spectrum q q⁻¹ d = ∑ i, q ^ (d i + i.rev.val) := by
  rw [spectrum, Finset.mul_sum]
  have hq : q ≠ 0 := parameter_ne_zero 0
  apply Finset.sum_congr rfl
  intro i _
  have h : N - 1 = i.rev.val + i.val := by simp only [Fin.rev, Fin.val_mk]; omega
  rw [h, pow_add, pow_add, inv_pow]
  field_simp

/-- If all earlier entries equal the dominant ones, every later entry is
bounded by the current row. This uses subsets, not just initial segments. -/
theorem entry_le_of_initial {d : Fin N →₀ ℕ} {μ : Nat.Partition n}
    (hd : ∀ S : Finset (Fin N), ∑ i ∈ S, d i ≤ partitionRowPrefix μ S.card)
    {i j : Fin N} (hij : i ≤ j) (h : ∀ k, k < i → d k = rows N μ k) :
    d j ≤ partitionPaddedRow μ i := by
  let S := finitePrefix N i.val
  have hj : j ∉ S := fun hj => (not_lt_of_ge hij) (Finset.mem_filter.mp hj).2
  have he := hd (insert j S)
  have hs : S.card = i.val := card_finitePrefix_val i
  rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, hs, partitionRowPrefix_succ] at he
  have hh : ∑ k ∈ S, d k = partitionRowPrefix μ i := by
    rw [Finset.sum_congr (s₂ := S) rfl (fun k hk => h k (Finset.mem_filter.mp hk).2)]
    simp only [S, finitePrefix, Finset.sum_filter, rows, alphabetExponent_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < i.val then partitionPaddedRow μ k else 0) N]
    rw [← Finset.sum_filter]
    have ht : (Finset.range N).filter (fun k => k < i.val) = Finset.range i.val := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [ht]
    rfl
  rw [hh] at he
  omega

/-- For reciprocal parameters, dominance still separates the extreme row
vector from every other exponent of the polynomial. -/
theorem separates_reciprocal (N : ℕ) (μ : Nat.Partition n) : Separates q q⁻¹ N μ := by
  intro d hd he
  have he' := congrArg (q ^ (N-1) * ·) he
  rw [spectrum_reciprocal, spectrum_reciprocal] at he'
  have hh := exists_cell_of_sum_eq (fun i : Fin N => (0, d i + i.rev.val))
    (fun i : Fin N => (0, partitionAlternantExponent μ N i))
    (fun _ _ h => (partitionAlternantExponent_strictAnti μ N).injective (congrArg Prod.snd h))
    (by simpa only [cellParameterWeight, pow_zero, mul_one, rows, alphabetExponent_apply,
      partitionAlternantExponent] using he')
  ext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨j,hj⟩ := hh i
    have heq : d j + j.rev.val = partitionAlternantExponent μ N i := congrArg Prod.snd hj
    rcases lt_or_ge j i with hj'|hj'
    · rw [ih j hj'] at heq
      exact False.elim ((partitionAlternantExponent_strictAnti μ N hj').ne heq.symm)
    · have hle := entry_le_of_initial hd hj' ih
      have hrev := show (j.rev : ℕ) ≤ i.rev.val from Fin.rev_strictAnti.antitone hj'
      rw [partitionAlternantExponent] at heq
      have hr : j.rev = i.rev := Fin.ext (by omega)
      have hij : j = i := Fin.rev_injective hr
      subst j
      exact Nat.add_right_cancel heq

end LeanSF.FiniteKernel.Prefix
