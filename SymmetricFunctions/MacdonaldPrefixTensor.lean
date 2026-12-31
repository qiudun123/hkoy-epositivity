module

public import SymmetricFunctions.MacdonaldPrefixFactor
public import SymmetricFunctions.MacdonaldPrefixShapes

/-! # Split eigenvectors in the initial equation -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K : Type*} [Field K] {N r s m n p : ℕ}

/-- Rescaling commutes with an injective relabeling. -/
theorem rescale_rename (a : K) {f : Fin r → Fin N} (hf : Function.Injective f)
    (i : Fin r) (P : MvPolynomial (Fin r) K) :
    variableRescale (f i) a (rename f P) = rename f (variableRescale i a P) := by
  have hh : (variableRescale (f i) a).comp (rename f) =
      (rename f).comp (variableRescale i a) := by
    ext j
    by_cases h : j = i
    · subst j
      simp [variableRescale]
    simp [variableRescale, Function.update_of_ne h, Function.update_of_ne (hf.ne h)]
  exact DFunLike.congr_fun hh P

/-- Variables belonging to the other block are fixed. -/
theorem rescale_rename_disjoint (a : K) {i : Fin N} {g : Fin s → Fin N}
    (h : ∀ j, g j ≠ i) (Q : MvPolynomial (Fin s) K) :
    variableRescale i a (rename g Q) = rename g Q := by
  have hh : (variableRescale i a).comp (rename g) = rename g := by
    ext j
    simp [variableRescale, Function.update_of_ne (h j)]
  exact DFunLike.congr_fun hh Q

/-- Transfer an eigen-equation to the contribution from a block of variables,
leaving the remaining variables as parameters. -/
theorem Equation.contribution {a b c : K} {P : MvPolynomial (Fin r) K}
    (h : Equation a c (den K r) (wt b) P) {f : Fin r → Fin N} (hf : Function.Injective f)
    (D R : MvPolynomial (Fin N) K) (W : Fin N → MvPolynomial (Fin N) K)
    (hw : ∀ i, W (f i) * rename f (den K r) = D * rename f (wt b i))
    (hr : ∀ i, variableRescale (f i) a R = R) :
    (∑ i, W (f i) * variableRescale (f i) a (rename f P * R)) =
      C c * (D * (rename f P * R)) := by
  have hne : rename f (den K r) ≠ 0 :=
    mt (rename_eq_zero_iff_of_injective _ hf).mp
      (polynomial_commonDifferenceDenominator_ne_zero K Finset.univ)
  have he := congrArg (rename f)
    (show (∑ i, wt b i * variableRescale i a P) = C c * (den K r * P) from h)
  simp only [map_sum, map_mul, rename_C] at he
  apply mul_right_cancel₀ hne
  calc
    _ = D * (∑ i, rename f (wt b i) * rename f (variableRescale i a P)) * R := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, hr, rescale_rename a hf, mul_right_comm, hw]
      ring
    _ = _ := by rw [he]; ring

/-- Product over disjoint alphabets, with the first r variables on the left. -/
noncomputable def tensor (P : MvPolynomial (Fin r) K) (Q : MvPolynomial (Fin s) K) :
    MvPolynomial (Fin (r+s)) K :=
  rename (Fin.castAdd s) P * rename (Fin.natAdd r) Q

/-- The two blocks of the alphabet are disjoint. -/
theorem blocks_disjoint (i : Fin r) (j : Fin s) : Fin.castAdd s i ≠ Fin.natAdd r j := by
  intro h
  have hh := congrArg Fin.val h
  simp at hh
  omega

/-- A product of two eigenvectors on disjoint alphabets satisfies the
initial equation at the sum of the two shifted eigenvalues. -/
theorem Equation.tensor {a b c d : K} {P : MvPolynomial (Fin r) K} {Q : MvPolynomial (Fin s) K}
    (hp : Equation a c (den K r) (wt b) P) (hq : Equation a d (den K s) (wt b) Q) :
    Equation a (c + b^r*d) (lead (cut (r+s) r) (den K (r+s)) (den K (r+s)))
      (fun i => lead (cut (r+s) r) (den K (r+s)) (wt b i)) (tensor P Q) := by
  let D := lead (cut (r+s) r) (den K (r+s)) (den K (r+s))
  let W (i : Fin (r+s)) := lead (cut (r+s) r) (den K (r+s)) (wt b i)
  have hf : Function.Injective (@Fin.castAdd r s) := Fin.castAdd_injective _ _
  have hg : Function.Injective (@Fin.natAdd s r) := by
    intro i j hij
    apply Fin.ext
    simpa using congrArg Fin.val hij
  have hl := hp.contribution hf D (rename (Fin.natAdd r) Q) W (lead_wt_left b s)
    (fun i => rescale_rename_disjoint a (fun j => blocks_disjoint i j |>.symm) Q)
  have hr := hq.contribution hg (D * C (b^r)) (rename (Fin.castAdd s) P) W (lead_wt_right b r)
    (fun j => rescale_rename_disjoint a (fun i => blocks_disjoint i j) P)
  rw [mul_comm (rename (Fin.natAdd r) Q) (rename (Fin.castAdd s) P)] at hr
  change (∑ i, W i * variableRescale i a (Prefix.tensor P Q)) =
    C (c + b ^ r * d) * (D * Prefix.tensor P Q)
  rw [Fin.sum_univ_add, Prefix.tensor, hl, hr, map_add, map_mul]
  ring

/-- Splitting a row spectrum has the very same shift. -/
theorem spectrum_split (a b : K) {μ : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}
    (h : PartitionRowSplit r μ u v) (s : ℕ) :
    spectrum a b (fun i : Fin (r+s) => partitionPaddedRow μ i) =
    spectrum a b (fun i : Fin r => partitionPaddedRow u i) +
      b^r * spectrum a b (fun i : Fin s => partitionPaddedRow v i) := by
  rw [spectrum, Fin.sum_univ_add, spectrum, spectrum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [h.1, ite_eq_left i.isLt]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [h.2, Fin.val_natAdd, pow_add, mul_assoc]

end LeanSF.FiniteKernel.Prefix
