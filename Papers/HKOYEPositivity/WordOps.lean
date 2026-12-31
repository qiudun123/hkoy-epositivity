module

public import SymmetricFunctions.Models.MarkedPolynomials
public import Mathlib.Data.List.ToFinsupp
public import Papers.HKOYEPositivity.Cyclic
import Mathlib.Tactic.Ring

/-! # Monomial coordinates for ASEP words

Keep every length in a separate summand, even when two monomials differ
only in trailing zeros.  On a fixed summand the polynomial realization
is faithful.  The ordinary exchange operator uses the existing marked
polynomial Hecke operator with the normalization of Section 2.4.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open Module MvPolynomial

/-- The direct sum of the monomial coefficient spaces over all lengths. -/
abbrev Space (K : Type*) [Zero K] := List ℕ →₀ K

/-- A homogeneous word basis has one vector for each word. -/
abbrev WordBasis (K : Type*) [Field K] := Basis (List ℕ) K (Space K)

variable {K : Type*} [Field K]

/-- A coordinate vector representing one monomial, with length retained. -/
noncomputable def Z (w : List ℕ) : Space K := Finsupp.single w 1

/-- Extract the coefficient of the basis member indexed by the bottom row. -/
noncomputable def coeff (A : WordBasis K) (W : Columns) : K :=
  A.coord (W.map Prod.snd) (Z (W.map Prod.fst))

theorem coord_self (A : WordBasis K) (v w : List ℕ) :
    A.coord v (A w) = if w = v then 1 else 0 := by
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

theorem linear_Z {M : Type*} [AddCommMonoid M] [Module K M]
    (f : List ℕ → M) (w : List ℕ) :
    Finsupp.linearCombination K f (Z w) = f w := by
  rw [Z, Finsupp.linearCombination_single, one_smul]

theorem monomial_sum (v : Space K) : ∑ w ∈ v.support, v w • Z w = v := by
  change (∑ w ∈ v.support, v w • Finsupp.single w (1 : K)) = _
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single _

theorem on_support {M : Type*} [AddCommMonoid M] [Module K M] (v : Space K)
    (f g : Space K →ₗ[K] M)
    (h : ∀ w ∈ v.support, f (Z w) = g (Z w)) : f v = g v := by
  conv => lhs; rw [← monomial_sum v, map_sum]
  conv => rhs; rw [← monomial_sum v, map_sum]
  exact Finset.sum_congr rfl fun w hw => by rw [map_smul, map_smul, h w hw]

/-- The actual monomial in variables indexed from zero. -/
noncomputable def mon (w : List ℕ) : MvPolynomial ℕ K :=
  MvPolynomial.monomial w.toFinsupp 1

/-- Forget the length when viewing a fixed-length vector as a polynomial. -/
noncomputable def realize : Space K →ₗ[K] MvPolynomial ℕ K :=
  Finsupp.linearCombination K mon

theorem realize_Z (w : List ℕ) : realize (Z w) = (mon w : MvPolynomial ℕ K) :=
  linear_Z mon w

/-- Read back the first s exponents of each polynomial monomial. -/
noncomputable def recover (s : ℕ) : MvPolynomial ℕ K →ₗ[K] Space K :=
  (Finsupp.lmapDomain K K (fun d : ℕ →₀ ℕ => (List.range s).map d)).comp
    (MvPolynomial.basisMonomials ℕ K).repr.toLinearMap

theorem recover_mon {s : ℕ} {w : List ℕ} (hw : w.length = s) :
    recover s (mon w : MvPolynomial ℕ K) = Z w := by
  have he : (List.range s).map w.toFinsupp = w := by
    apply List.ext_getElem
    · simp [hw]
    intro i _ hi
    rw [List.getElem_map, List.getElem_range, List.toFinsupp_apply_lt _ _ hi]
  have hm : (mon w : MvPolynomial ℕ K) = MvPolynomial.basisMonomials ℕ K w.toFinsupp := by
    rfl
  rw [hm, recover, LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.repr_self,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, he]
  rfl

theorem recover_realize {s : ℕ} {v : Space K}
    (hv : ∀ w ∈ v.support, w.length = s) : recover s (realize v) = v := by
  apply on_support v ((recover s).comp realize) LinearMap.id
  intro w hw
  rw [LinearMap.comp_apply, realize_Z, recover_mon (hv w hw)]
  rfl

/-- The deletion operator acts by setting one variable to zero. -/
noncomputable def delete (i : ℕ) : Space K →ₗ[K] Space K :=
  Finsupp.linearCombination K fun w =>
    match w.drop i with
    | 0 :: R => Z (w.take i ++ R)
    | _ => 0

/-- Multiplication by all the variables of the current length. -/
noncomputable def raise : Space K →ₗ[K] Space K :=
  Finsupp.linearCombination K fun w => Z (w.map Nat.succ)

/-- Move the first exponent to the end, multiplying by its t-power. -/
noncomputable def cycle (t : K) : Space K →ₗ[K] Space K :=
  Finsupp.linearCombination K fun w =>
    match w with
    | [] => Z []
    | a :: L => t ^ a • Z (L ++ [a])

theorem delete_Z (L R : List ℕ) (b : ℕ) :
    delete L.length (Z (L ++ b :: R) : Space K) =
      if b = 0 then Z (L ++ R) else 0 := by
  rw [delete, linear_Z, List.drop_left, List.take_left]
  cases b <;> simp

theorem delete_short {w : List ℕ} {i : ℕ} (h : w.length ≤ i) :
    delete i (Z w : Space K) = 0 := by
  rw [delete, linear_Z, List.drop_eq_nil_of_le h]

theorem raise_Z (w : List ℕ) : raise (Z w : Space K) = Z (w.map Nat.succ) :=
  linear_Z _ w

theorem cycle_Z (t : K) (a : ℕ) (L : List ℕ) :
    cycle t (Z (a :: L)) = t ^ a • Z (L ++ [a]) := by
  rw [cycle, linear_Z]

open MarkedPolynomial

/-- Exchange operator in equation (13). The existing operator has eigenvalues
1 and -q. Adding q-1 gives eigenvalues q and -1 as required here. -/
noncomputable def T (q : K) (i : ℕ) : MvPolynomial ℕ K →ₗ[K] MvPolynomial ℕ K :=
  hecke (Nat.ne_of_lt (Nat.lt_succ_self i)) q + (q-1) • LinearMap.id

theorem T_apply (q : K) (i : ℕ) (p : MvPolynomial ℕ K) :
    T q i p = hecke (Nat.ne_of_lt (Nat.lt_succ_self i)) q p + (q-1) • p := rfl

theorem quadratic (q : K) (i : ℕ) (p : MvPolynomial ℕ K) :
    T q i (T q i p) = (q-1) • T q i p + q • p := by
  rw [T_apply, T_apply, map_add, map_smul, hecke_quadratic, sub_add_cancel, add_comm]

/-- The cleared equation defining T, avoiding rational functions of the
polynomial variables. -/
theorem T_cleared (q : K) (i : ℕ) (p : MvPolynomial ℕ K) :
    (X i - X (i+1)) * T q i p =
      (X i - X (i+1)) * (q • p) - (q • X i - X (i+1)) *
        (p - MvPolynomial.rename (Equiv.swap i (i+1)) p) := by
  have h := dividedDifference_spec (Nat.ne_of_lt (Nat.lt_succ_self i)) p
  rw [T_apply, hecke_apply]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_one]
  linear_combination (MvPolynomial.C q - 1) * X i * h

/-- Section 2.4 data used for coefficient extraction. All exchange
relations live in the ordinary polynomial ring. There is no condition
on any inverse coefficient or path. -/
structure Laws (q t : K) (A : WordBasis K) : Prop where
  homogeneous : ∀ w, ∀ v ∈ (A w).support, v.length = w.length ∧ v.sum = w.sum
  empty : A [] = Z []
  delete : ∀ (L R : List ℕ) (b : ℕ), ASEP.delete L.length (A (L ++ b :: R)) =
    if b = 0 then A (L ++ R) else 0
  raise : ∀ w : List ℕ, ASEP.raise (A w) = A (w.map Nat.succ)
  cycle : ∀ (a : ℕ) (L : List ℕ), ASEP.cycle t (A (a :: L)) = t ^ a • A (L ++ [a])
  descending : ∀ (L R : List ℕ) (a b : ℕ), b < a →
    T q L.length (realize (A (L ++ a :: b :: R))) = realize (A (L ++ b :: a :: R))
  equal : ∀ (L R : List ℕ) (a : ℕ),
    T q L.length (realize (A (L ++ a :: a :: R))) = q • realize (A (L ++ a :: a :: R))

variable {q t : K} {A : WordBasis K}

/-- The ascending case of Proposition 2.3(b) follows from the descending
case and the quadratic identity. -/
theorem Laws.ascending (h : Laws q t A) (L R : List ℕ) (a b : ℕ) (hab : a < b) :
    T q L.length (realize (A (L ++ a :: b :: R))) =
      (q-1) • realize (A (L ++ a :: b :: R)) + q • realize (A (L ++ b :: a :: R)) := by
  rw [← h.descending L R b a hab, quadratic]

end LeanSF.HKOYEPositivity.ASEP
