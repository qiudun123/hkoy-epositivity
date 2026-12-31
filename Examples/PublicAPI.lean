import SymmetricFunctions.Core.Algebra
import SymmetricFunctions.Core.Hall
import SymmetricFunctions.Core.LaurentPolynomials
import SymmetricFunctions.Core.MacdonaldEvaluation
import SymmetricFunctions.Models.SignedAlphabets

open LeanSF LeanSF.SymmetricFunction LeanSF.CoefficientField

-- Sum the two weights attached to a letter before choosing its sign.
example {R : Type*} [CommRing R] (x : R) (i : ℕ) :
    SignedAlphabet.weight x (SignedAlphabet.ofSign i true) +
      SignedAlphabet.weight x (SignedAlphabet.ofSign i false) =
      (MvPolynomial.C x - 1) * MvPolynomial.X i := by
  rw [SignedAlphabet.weight_ofSign, SignedAlphabet.weight_ofSign, sub_mul, one_mul]
  exact (sub_eq_add_neg _ _).symm

-- Recover the factored quadratic relation for a simple Hecke generator.
example {R : Type*} [CommRing R] (u : R) (n : ℕ) (i : Fin (n-1)) :
    let g := TypeAHecke.generator n u i
    (g - algebraMap R (TypeAHecke.Hecke n u) u) * (g + 1) = 0 :=
  (TypeAHecke.quadratic_iff u _).mp ((TypeAHecke.generator_relations n u).1 i)

-- A first difference isolates the final term in a geometric sum.
example {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    FiniteGeometric.qInteger x (m+1) - FiniteGeometric.qInteger x m = x^m :=
  FiniteGeometric.qInteger_sub x m

-- Remove a power of 1-X and recover an ordinary polynomial over the naturals.
example (f : LaurentPolynomial ℚ) (n : ℕ)
    (h : LaurentIntegrality.IntegralPolynomial ((1 - LaurentPolynomial.T 1)^n * f))
    (hp : ∀ i : ℤ, 0 ≤ f.coeff i) :
    ∃ p : Polynomial ℕ, (p.map (Nat.castRingHom ℚ)).toLaurent = f :=
  LaurentIntegrality.exists_nat f (LaurentIntegrality.of_difference_pow f n h) hp

variable {n : ℕ}

-- Distinct Schur functions of the same degree are orthogonal over the rationals.
example (μ ν : Nat.Partition n) (h : μ ≠ ν) :
    hallForm ℚ (schur ℚ μ) (schur ℚ ν) = 0 := by
  rw [hallForm_schur_schur, ite_eq_right h]

-- The row list of a hook records the first row followed by r singletons.
example (r : ℕ) (hr : r < n) :
    List.ofFn (partitionRow (hookPartition n r hr)) = (n-r) :: List.replicate r 1 :=
  hookPartition_rows n r hr

-- Compare the diagonal Schur coefficients in the ordinary and integral forms.
example (μ : Nat.Partition n) :
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction μ) =
      macdonaldC μ * hallForm RationalFunction (macdonaldP μ) (schur RationalFunction μ) := by
  rw [macdonaldJ_schur_diagonal, macdonaldP_schur_diagonal, mul_one]

-- Extract the single-column Schur coefficient as a product over cells.
example (μ : Nat.Partition n) :
    hallForm RationalFunction (macdonaldJ μ)
      (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (q^c.2 - t^(c.1+1)) :=
  macdonaldJ_singleColumn μ

-- For the modified form, the first hook coefficient omits the origin.
example (μ : Nat.Partition n) (hn : 1 < n) :
    hallForm RationalFunction (modifiedMacdonald μ)
      (schur RationalFunction (hookPartition n 1 hn)) = partitionB μ - 1 :=
  modifiedMacdonald_first_hook_coefficient μ hn

-- Adjoining a full column to both shapes preserves the ordinary coefficient.
example (N : ℕ) (μ ν : Nat.Partition n) (hμ : partitionLength μ ≤ N)
    (hν : partitionLength ν ≤ N) :
    hallForm RationalFunction (macdonaldP (partitionColumnShift N μ hμ))
      (schur RationalFunction (partitionColumnShift N ν hν)) =
    hallForm RationalFunction (macdonaldP μ) (schur RationalFunction ν) :=
  macdonaldP_fullColumn_schur N μ ν hμ hν
