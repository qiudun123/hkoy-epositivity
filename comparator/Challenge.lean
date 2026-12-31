module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Defs.Filter

@[expose] public section

/-! # Specification of the ordinary and integral Macdonald polynomials

The elementary generators are independent. Each basis test below uses every
finite alphabet, including the empty alphabet. The only conditions on the
ordinary family are the triangular monomial expansion and orthogonality
for the power-sum prescription.
-/


namespace HKOY.Challenge

noncomputable section

open MvPolynomial
open scoped Classical

/-- The field of rational functions in two independent variables. -/
abbrev K := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The horizontal parameter is the first indeterminate. -/
def q : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0)

/-- The vertical parameter is the second indeterminate. -/
def t : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1)

/-- Stable symmetric functions over the parameter field, with generator i
representing the elementary function of degree i+1. -/
abbrev Sym := MvPolynomial ℕ K

/-- Evaluation in m ordinary variables by elementary symmetric polynomials. -/
def letters (m : ℕ) : Sym →ₐ[K] MvPolynomial (Fin m) K :=
  aeval (fun i => esymm (Fin m) K (i+1))

variable {n : ℕ}

/-- The exponent vector of the elementary product indexed by a partition. -/
def eExponent (ν : Nat.Partition n) : ℕ →₀ ℕ :=
  (ν.parts.map Nat.pred).toFinsupp

/-- The coefficient of the elementary product eν. -/
def eCoeff (f : Sym) (ν : Nat.Partition n) : K := f.coeff (eExponent ν)

/-- Jacobi–Trudi determinant of the complete polynomials in m letters.
A negative index contributes zero. -/
def schurIn (m : ℕ) (ν : Nat.Partition n) : MvPolynomial (Fin m) K :=
  Matrix.det (fun i j : Fin ((YoungDiagram.ofPartition ν).colLen 0) =>
    let d : ℤ := ((YoungDiagram.ofPartition ν).rowLen i : ℤ) - (i : ℕ) + (j : ℕ)
    if 0 ≤ d then hsymm (Fin m) K d.toNat else 0)

/-- The stable Schur function has these determinants in every alphabet. -/
def IsSchur (ν : Nat.Partition n) (g : Sym) : Prop :=
  g.IsWeightedHomogeneous Nat.succ n ∧ ∀ m, letters m g = schurIn m ν

/-- A monomial symmetric function is the distinct orbit sum in each alphabet. -/
def IsMonomial (ν : Nat.Partition n) (g : Sym) : Prop :=
  g.IsWeightedHomogeneous Nat.succ n ∧ ∀ m, letters m g = msymm (Fin m) K ν

/-- A product of power sums, including the empty product. -/
def IsPowerProduct (ν : Nat.Partition n) (g : Sym) : Prop :=
  g.IsWeightedHomogeneous Nat.succ n ∧ ∀ m, letters m g = psumPart (Fin m) K ν

/-- The Hall form is prescribed by orthonormality of the Schur functions. -/
def IsHall (B : LinearMap.BilinForm K Sym) : Prop :=
  (∀ {d : ℕ} (μ ν : Nat.Partition d) (f g : Sym), IsSchur μ f → IsSchur ν g →
    B f g = if μ = ν then 1 else 0) ∧
  (∀ {d r : ℕ} (μ : Nat.Partition d) (ν : Nat.Partition r) (f g : Sym),
    d ≠ r → IsSchur μ f → IsSchur ν g → B f g = 0)

/-- The Schur coefficient is the Hall pairing with the corresponding Schur function. -/
def IsSchurCoeff (f : Sym) (ν : Nat.Partition n) (a : K) : Prop :=
  ∃ B g, IsHall B ∧ IsSchur ν g ∧ a = B f g

/-- The factor zμ is the product of iᵐⁱ mᵢ! over the distinct parts i. -/
def zFactor (μ : Nat.Partition n) : ℕ :=
  μ.parts.toFinsupp.prod (fun i m => i ^ m * m.factorial)

/-- Macdonald's scalar product on all power-sum products in the algebra. -/
def IsMacdonald (B : LinearMap.BilinForm K Sym) : Prop :=
  (∀ {d : ℕ} (μ ν : Nat.Partition d) (f g : Sym),
    IsPowerProduct μ f → IsPowerProduct ν g →
    B f g = if μ = ν then (zFactor μ : K) *
      (μ.parts.map (fun i => (1 - q^i) / (1 - t^i))).prod else 0) ∧
  (∀ {d r : ℕ} (μ : Nat.Partition d) (ν : Nat.Partition r) (f g : Sym),
    d ≠ r → IsPowerProduct μ f → IsPowerProduct ν g → B f g = 0)

/-- Every initial row sum of μ is at most that of ν. -/
def Below (μ ν : Nat.Partition n) : Prop :=
  ∀ k, (∑ i ∈ Finset.range k, (YoungDiagram.ofPartition μ).rowLen i) ≤
       (∑ i ∈ Finset.range k, (YoungDiagram.ofPartition ν).rowLen i)

/-- A unit leading monomial and strict lower dominance terms, with the same
coefficients in every finite alphabet. -/
def IsTriangular (μ : Nat.Partition n) (f : Sym) : Prop :=
  ∃ u : Nat.Partition n → K, ∀ m, letters m f = msymm (Fin m) K μ +
    ∑ ν : Nat.Partition n with Below ν μ ∧ ν ≠ μ, u ν • msymm (Fin m) K ν

/-- The ordinary Macdonald family in degree n. -/
def IsPFamily (f : Nat.Partition n → Sym) : Prop :=
  ∃ B, IsMacdonald B ∧ (∀ μ, IsTriangular μ (f μ)) ∧
    ∀ μ ν, μ ≠ ν → B (f μ) (f ν) = 0

/-- One member of a family satisfying the ordinary Macdonald conditions. -/
def IsP (μ : Nat.Partition n) (g : Sym) : Prop :=
  ∃ f, IsPFamily f ∧ g = f μ

/-- Product of the factors 1−qᵃtˡ⁺¹ over the cells of μ in zero-based indexing. -/
def hookFactor (μ : Nat.Partition n) : K :=
  let D := YoungDiagram.ofPartition μ
  ∏ c ∈ D.cells, (1 - q ^ (D.rowLen c.1 - c.2 - 1) * t ^ (D.colLen c.2 - c.1 - 1 + 1))

/-- The integral form Jμ is the ordinary polynomial times its hook factor. -/
def IsJ (μ : Nat.Partition n) (g : Sym) : Prop :=
  ∃ p, IsP μ p ∧ g = hookFactor μ • p

end

end HKOY.Challenge

/-! # Earlier draft supplement on the two-parameter block conjecture

The block data are ordinary triples, with no proof fields.
Every combinatorial restriction appears in the predicate on the expansion.
-/


namespace HKOY.Challenge

noncomputable section

/-- A triple consists of the t-exponent, the largest q-exponent and the length. -/
abbrev Triple := ℕ × ℤ × ℕ

/-- Each summand gives the weight, two shifts and the list of blocks. -/
abbrev Summand := ℚ × ℤ × ℕ × List Triple

/-- An integral polynomial in q and t, in this order. -/
abbrev Poly := Polynomial (Polynomial ℤ)

/-- The ambient ring allows negative powers of q only. -/
abbrev Laurent := Polynomial (LaurentPolynomial ℚ)

/-- Retain both variables when extending the coefficient ring. -/
def extend (p : Poly) : Laurent :=
  p.map (Polynomial.toLaurent.comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))

/-- A legal triple has positive length and its largest exponent is at least −b. -/
def admissible (B : Triple) : Prop :=
  1 ≤ B.1 ∧ -(B.1 : ℤ) ≤ B.2.1 ∧ 1 ≤ B.2.2

/-- Earlier draft, Definition 7.2, with i running from zero through r−1. -/
def block (B : Triple) : Laurent :=
  ∏ i ∈ Finset.range B.2.2,
    (1 - Polynomial.C (LaurentPolynomial.T (B.2.1 - (i : ℤ))) * Polynomial.X ^ B.1)

/-- Check the strict weight, all lower bounds and the total length. -/
def legal (n : ℕ) (s : Summand) : Prop :=
  0 < s.1 ∧ (∀ B ∈ s.2.2.2, admissible B) ∧ (s.2.2.2.map fun B => B.2.2).sum = n

/-- Weight times the shifting monomial times the block product. -/
def value (s : Summand) : Laurent :=
  Polynomial.C (LaurentPolynomial.C s.1) *
    (Polynomial.C (LaurentPolynomial.T s.2.1) * Polynomial.X ^ s.2.2.1) *
    (s.2.2.2.map block).prod

/-- Existence of the expansion in the earlier draft’s Conjecture 7.4 for an integral input. -/
def HasExpansion (n : ℕ) (p : Poly) : Prop :=
  ∃ l : List Summand, (∀ s ∈ l, legal n s) ∧ extend p = (l.map value).sum

end

end HKOY.Challenge

/-! # Independent integral representatives and specializations

Evaluation is defined on integer polynomials, including at dependent pairs
of scalars. Neither the path construction nor the tables of low-degree
coefficients enter the definition of a specialization.
-/


namespace HKOY.Challenge

open scoped Classical
noncomputable section

variable {n : ℕ}

/-- First evaluate q, then t. -/
def evalAt {R : Type*} [CommRing R] (x y : R) (p : Poly) : R :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) x) y p

/-- Natural polynomials in the indeterminate q. -/
def natValue (w : Polynomial ℕ) : K := Polynomial.eval₂ (Nat.castRingHom K) q w

/-- An integral representative of one elementary coordinate. -/
def ERep (μ ν : Nat.Partition n) (p : Poly) : Prop :=
  ∃ J, IsJ μ J ∧ evalAt q t p = eCoeff J ν

/-- An integral representative of one Schur coordinate. -/
def SRep (μ ν : Nat.Partition n) (p : Poly) : Prop :=
  ∃ J, IsJ μ J ∧ IsSchurCoeff J ν (evalAt q t p)

/-- The product of elementary generators with precisely these multiplicities. -/
def eVector (ν : Nat.Partition n) : Sym := MvPolynomial.monomial (eExponent ν) 1

/-- Specialize all independent elementary coordinates simultaneously. -/
def IsSpecialization (μ : Nat.Partition n) (x y : K) (f : Sym) : Prop :=
  ∃ P : Nat.Partition n → Poly, (∀ ν, ERep μ ν (P ν)) ∧
    f = ∑ ν, evalAt x y (P ν) • eVector ν

/-- N counts each cell with its one-based row index. -/
def moment (μ : Nat.Partition n) : ℕ :=
  ∑ c ∈ (YoungDiagram.ofPartition μ).cells, (c.1 + 1)

/-- The vector F for the negative specialization. -/
def IsF (μ : Nat.Partition n) (k : ℕ) (f : Sym) : Prop :=
  ∃ J, IsSpecialization μ q (q^(-(k : ℤ))) J ∧
    f = (q^(k * moment μ) / (q-1)^n) • J

/-- The n+1 shifted coordinates before any sorting. -/
def shift (μ : Nat.Partition n) (k : ℕ) (i : Fin (n+1)) : ℕ :=
  (YoungDiagram.ofPartition μ).rowLen i + k * (i : ℕ)

/-- Retain exactly the same multiset of shifted rows. -/
def Rearranged (μ σ : Nat.Partition n) (k : ℕ) : Prop :=
  ∃ e : Equiv.Perm (Fin (n+1)), shift μ k = shift σ k ∘ e

/-- Characterization of the output of sorting, without a sorting algorithm. -/
def Sorted (μ σ : Nat.Partition n) (k : ℕ) : Prop :=
  Rearranged σ μ k ∧ Monotone (shift σ k)

/-- Haglund’s conjecture at one pair and one positive power. -/
def Positive (μ ν : Nat.Partition n) (k : ℕ) : Prop :=
  ∃ J a, IsSpecialization μ q (q^k) J ∧ IsSchurCoeff J ν a ∧
    ∃ w : Polynomial ℕ, natValue w = a / (1-q)^n

/-- Earlier draft, Conjecture 7.4 at one pair. The expansion is a Laurent identity. -/
def BlockPositive (μ ν : Nat.Partition n) : Prop :=
  ∃ p, SRep μ ν p ∧ HasExpansion n p

end

end HKOY.Challenge

/-! # Paths of pairs of partitions

This specification is relational. A path records the top word and a
finite chronological list of steps, with a successful reduction at
the end. Simplifications are witnesses, so different orders of erasing
zero columns do not count as different paths. The sums use the set of
all successful records, without a search algorithm or length cutoff.
-/


namespace HKOY.Challenge

/-- Ordered pairs of top and bottom entries, read from left to right. -/
abbrev TwoRows := List (ℕ × ℕ)

/-- A state consists of the cumulative number of subtractions and the two rows.
A simplification erases one double zero or subtracts one from every entry. -/
def Simplify (u v : ℕ × TwoRows) : Prop :=
  (∃ L R : TwoRows, u.2 = L ++ (0,0) :: R ∧ v = (u.1, L ++ R)) ∨
  (u.2 ≠ [] ∧ (∀ c ∈ u.2, c.1 > 0 ∧ c.2 > 0) ∧
    v = (u.1+1, u.2.map fun c => (c.1-1,c.2-1)))

/-- The left, middle and right blocks are the original three stretches
outside the moving and target columns. Their lengths may be zero.
The marker leftward means that the target precedes the moving column.
The transfer amount is the target's full top entry for an exchange. -/
structure Step where
  removed : ℕ
  leftBlock : TwoRows
  middle : TwoRows
  rightBlock : TwoRows
  leftward : Bool
  height : ℕ
  target : ℕ × ℕ
  amount : ℕ

namespace Step

/-- The two distinguished columns separated by the middle block. -/
def start (e : Step) : TwoRows :=
  let z := (0,e.height)
  e.leftBlock ++ [if e.leftward then e.target else z] ++ e.middle ++
    [if e.leftward then z else e.target] ++ e.rightBlock

/-- Delete the moving column and replace the target by two columns. -/
def finish (e : Step) : TwoRows :=
  let replacement := [(e.amount,e.height),(e.target.1-e.amount,e.target.2)]
  if e.leftward then e.leftBlock ++ replacement ++ e.middle ++ e.rightBlock
  else e.leftBlock ++ e.middle ++ replacement ++ e.rightBlock

def beforeMoving (e : Step) : TwoRows :=
  if e.leftward then e.leftBlock ++ [e.target] ++ e.middle else e.leftBlock

/-- The moving column must be the leftmost zero at the minimum height.
The last disjunction distinguishes a split and a permitted exchange. -/
def Allowed (e : Step) : Prop :=
  (∀ c ∈ e.start, 0 < c.2) ∧
  (∀ c ∈ e.start, c.1 = 0 → e.height ≤ c.2) ∧
  (∀ c ∈ e.beforeMoving, c.1 = 0 → e.height < c.2) ∧
  ((1 ≤ e.amount ∧ e.amount < e.target.1) ∨
    (1 ≤ e.target.1 ∧ e.target.2 > e.height ∧ e.amount = e.target.1))

/-- Columns strictly before the target in the cyclic scan. -/
def passed (e : Step) : TwoRows :=
  if e.leftward then e.rightBlock ++ e.leftBlock else e.middle

/-- The paper's label (j,x), with none denoting an exchange. -/
def letter (e : Step) : ℕ × Option ℕ :=
  (e.passed.length+1, if e.amount = e.target.1 then none else some e.amount)

def beta (e : Step) : ℕ :=
  e.passed.countP fun c => 0 < c.1 ∧ c.2 ≤ e.height

/-- A wrap occurs when the scan goes past the last linear position. -/
def epsilon (e : Step) : ℕ :=
  if e.letter.1 ≤ e.start.length - (e.beforeMoving.length+1) then 0 else 1

/-- Count the positive-top columns at height at most h. -/
def d (e : Step) : ℕ := e.start.countP fun c => 0 < c.1 ∧ c.2 ≤ e.height

/-- The cell (m+1,s-d) in zero-based diagram coordinates. -/
def cell (e : Step) : ℕ × ℕ := (e.removed, e.start.length - e.d - 1)

end Step

/-- Each simplification sequence ends either at the array of a legal
step or at the empty array. Thus a stuck nonempty array never succeeds. -/
def Succeeds (m : ℕ) (W : TwoRows) : List Step → Prop
  | [] => ∃ r, Relation.ReflTransGen Simplify (m,W) (r,[])
  | e :: es => e.Allowed ∧ Relation.ReflTransGen Simplify (m,W) (e.removed,e.start) ∧
    Succeeds e.removed e.finish es

variable {n : ℕ}

/-- The word is a rearrangement of the parts with padding by zeroes. -/
def IsOrbitWord (ν : Nat.Partition n) (s : ℕ) (γ : List ℕ) : Prop :=
  γ.length = s ∧ (γ : Multiset ℕ).filter (· ≠ 0) = ν.parts

/-- Put the conjugate of the input shape below the top word. -/
def firstArray (D : YoungDiagram) (γ : List ℕ) : TwoRows :=
  γ.zip ((List.range (D.rowLen 0)).map D.colLen)

/-- Retain the top word even if two different words have identical steps. -/
abbrev Successful (μ ν : Nat.Partition n) :=
  {p : List ℕ × List Step // IsOrbitWord ν (YoungDiagram.ofPartition μ |>.rowLen 0) p.1 ∧
    Succeeds 0 (firstArray (YoungDiagram.ofPartition μ) p.1) p.2}

/-- The arm and the leg plus one refer to the original diagram. -/
def pathArm (D : YoungDiagram) (u : ℕ × ℕ) : ℕ := D.rowLen u.1 - u.2 - 1

def pathHeight (D : YoungDiagram) (u : ℕ × ℕ) : ℕ := D.colLen u.2 - u.1

/-- The complement of the set of step cells. -/
def untouched (D : YoungDiagram) (es : List Step) : Finset (ℕ × ℕ) :=
  D.cells.filter fun u => u ∉ es.map Step.cell

def stepPower (D : YoungDiagram) (k : ℕ) (e : Step) : ℕ :=
  e.beta + k * (1-e.epsilon) * pathHeight D e.cell

/-- Independent-parameter product, without denominators. -/
def independentProduct {K : Type*} [CommRing K] (D : YoungDiagram) (x y : K) (es : List Step) : K :=
  (∏ u ∈ untouched D es, (1 - x ^ pathArm D u * y ^ pathHeight D u)) *
    (es.map fun e => (x-1) * x^e.beta * y^(e.epsilon * pathHeight D e.cell)).prod

/-- Sum before either parameter is specialized. -/
noncomputable def pathSumIndependent (μ ν : Nat.Partition n) {K : Type*} [CommRing K]
    (x y : K) : K :=
  ∑ᶠ p : Successful μ ν, independentProduct (YoungDiagram.ofPartition μ) x y p.val.2

/-- Positive product for the input diagram. The natural differences
use truncated subtraction. The shape is supplied by the caller. -/
def positiveProduct {K : Type*} [CommSemiring K] (D : YoungDiagram) (k : ℕ)
    (x : K) (es : List Step) : K :=
  (∏ u ∈ untouched D es, x ^ pathArm D u *
    (∑ j ∈ Finset.range (k * pathHeight D u - pathArm D u), x^j)) *
    (es.map fun e => x ^ stepPower D k e).prod

noncomputable def pathSumPositive (μ ν : Nat.Partition n) (k : ℕ)
    {K : Type*} [CommSemiring K] (x : K) : K :=
  ∑ᶠ p : Successful μ ν, positiveProduct (YoungDiagram.ofPartition μ) k x p.val.2

/-- The Jack formula in the original shape, at arbitrary real parameter
or more generally at a parameter in any commutative ring. -/
noncomputable def pathSumJack (μ ν : Nat.Partition n) {K : Type*} [CommRing K] (a : K) : K :=
  let D := YoungDiagram.ofPartition μ
  ∑ᶠ p : Successful μ ν, (-a)^p.val.2.length *
    ∏ u ∈ untouched D p.val.2, (a * (pathArm D u : K) + (pathHeight D u : K))

/-- The unsorted signed sum takes the difference in the coefficient
ring, even when k times the cell height is smaller than its arm. -/
noncomputable def pathSumSigned (μ ν : Nat.Partition n) (k : ℕ)
    (K : Type*) [CommRing K] : K :=
  let D := YoungDiagram.ofPartition μ
  ∑ᶠ p : Successful μ ν, ∏ u ∈ untouched D p.val.2,
    ((k : K) * pathHeight D u - (pathArm D u : K))

/-- A mark is the actual label between the arm and kL-1. -/
abbrev Labels (D : YoungDiagram) (k : ℕ) (U : Finset (ℕ × ℕ)) :=
  {f : ↥U → ℕ // ∀ u, pathArm D u.val ≤ f u ∧ f u < k * pathHeight D u.val}

abbrev Marked (μ ν : Nat.Partition n) (k : ℕ) :=
  Σ p : Successful μ ν, Labels (YoungDiagram.ofPartition μ) k
    (untouched (YoungDiagram.ofPartition μ) p.val.2)

def markedWeight {μ ν : Nat.Partition n} {k : ℕ} (p : Marked μ ν k) : ℕ :=
  (p.1.val.2.map (stepPower (YoungDiagram.ofPartition μ) k)).sum + ∑ u, p.2.val u

noncomputable def markedCount (μ ν : Nat.Partition n) (k j : ℕ) : ℕ :=
  Nat.card {p : Marked μ ν k // markedWeight p = j}

noncomputable def markedTotal (μ ν : Nat.Partition n) (k : ℕ) : ℕ :=
  Nat.card (Marked μ ν k)

end HKOY.Challenge

/-! # Real limits in Section 5

The two limit predicates use the elementary coefficients of the integral
form over independent parameters. The approach to one is punctured.
-/


namespace HKOY.Challenge

open Filter Topology

variable {n : ℕ}

/-- The elementary coordinate of the Jack integral form. -/
def IsJack (μ ν : Nat.Partition n) (a L : ℝ) : Prop :=
  ∃ p, ERep μ ν p ∧
    Tendsto (fun t : ℝ => evalAt (t^a) t p / (1-t)^n) (𝓝[≠] 1) (𝓝 L)

/-- The negative specialization has the opposite sign in its denominator. -/
def IsHat (μ ν : Nat.Partition n) (k : ℕ) (L : ℝ) : Prop :=
  ∃ p, ERep μ ν p ∧
    Tendsto (fun x : ℝ => evalAt x (x^(-(k : ℤ))) p / (x-1)^n) (𝓝[≠] 1) (𝓝 L)

end HKOY.Challenge

/-! # Earlier draft supplement on restricted blocks in degree six

Compare multiplicities independently for every positive t-degree.
No artificial cutoff is imposed on the q-exponents.
-/


namespace HKOY.Challenge

noncomputable section

open scoped Classical
variable {n : ℕ}

/-- A pure shift uses no t-power, and the t-exponents reproduce the inclusive legs. -/
def Prescribed (μ : Nat.Partition n) (s : Summand) : Prop :=
  s.2.2.1 = 0 ∧ ∀ j : ℕ,
    (s.2.2.2.map fun B => if B.1 = j then B.2.2 else 0).sum =
      let D := YoungDiagram.ofPartition μ
      ∑ c ∈ D.cells, if D.colLen c.2 - c.1 = j then 1 else 0

/-- The restricted variant in the earlier draft’s Remark 7.10. -/
def FixedLegs (μ ν : Nat.Partition n) : Prop :=
  ∃ (p : Poly) (l : List Summand), SRep μ ν p ∧
    (∀ s ∈ l, legal n s ∧ Prescribed μ s) ∧ extend p = (l.map value).sum

/-- A nonzero coefficient in the original Hall pairing. -/
def Nonzero (μ ν : Nat.Partition n) : Prop :=
  ∃ J a, IsJ μ J ∧ IsSchurCoeff J ν a ∧ a ≠ 0

/-- Number of ordered pairs at a given size. -/
def countPairs (P : Nat.Partition n → Nat.Partition n → Prop) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n × Nat.Partition n => P p.1 p.2)).card

end

end HKOY.Challenge

/-! # Modified Macdonald polynomials and stable Schur interpolation

The two alphabet maps are specified on the ordinary power sums through
their values in every finite alphabet. The modified form is characterized
by removing the quotient alphabet after specialization of the integral form.
-/

namespace HKOY.Challenge

noncomputable section

variable {n r : ℕ}

/-- The power sum of a single positive degree, in all finite alphabets. -/
def IsPower (d : ℕ) (p : Sym) : Prop :=
  ∀ m, letters m p = MvPolynomial.psum (Fin m) K d

/-- The virtual alphabet (1−t⁻¹)X. -/
def IsDifferenceMap (U : Sym →ₐ[K] Sym) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ p, IsPower d p → U p = (1 - (t⁻¹)^d) • p

/-- The modified form in the independent parameters. -/
def IsModified (μ : Nat.Partition n) (f : Sym) : Prop :=
  ∃ J U, IsSpecialization μ q t⁻¹ J ∧ IsDifferenceMap U ∧
    U f = t^(∑ u ∈ (YoungDiagram.ofPartition μ).cells, u.1) • J

/-- Read a symmetric function at the diagram alphabet Bμ. -/
def IsDiagramReader (μ : Nat.Partition n) (U : Sym →ₐ[K] K) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ p, IsPower d p →
    U p = ∑ u ∈ (YoungDiagram.ofPartition μ).cells, (q^u.2 * t^u.1)^d

/-- Prepend n−r to δ, using the zero-padded row sequence. -/
def IsAugmented (δ : Nat.Partition r) (τ : Nat.Partition n) : Prop :=
  (YoungDiagram.ofPartition τ).rowLen 0 = n-r ∧
    ∀ i : ℕ, (YoungDiagram.ofPartition τ).rowLen (i+1) =
      (YoungDiagram.ofPartition δ).rowLen i

/-- One power of qt clears all negative exponents in every coefficient. -/
def IntegralLaurent (f : Sym) : Prop :=
  ∃ (m : ℕ) (p : MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ)),
    MvPolynomial.map ((algebraMap (MvPolynomial (Fin 2) ℚ) K).comp
      (MvPolynomial.map (Int.castRingHom ℚ))) p = MvPolynomial.C ((q*t)^m) * f

/-- One polynomial of degree at most r works for all admissible n and all μ. -/
def Interpolates (δ : Nat.Partition r) (g : Sym) : Prop :=
  g.weightedTotalDegree Nat.succ ≤ r ∧ IntegralLaurent g ∧
    ∀ n : ℕ, r + (YoungDiagram.ofPartition δ).rowLen 0 ≤ n →
      ∀ μ : Nat.Partition n, ∀ τ : Nat.Partition n, IsAugmented δ τ →
        ∀ f U, IsModified μ f → IsDiagramReader μ U → IsSchurCoeff f τ (U g)

end

end HKOY.Challenge

/-! # Reciprocity, unimodality and the signed positive-power formula -/

namespace HKOY.Challenge

noncomputable section

variable {n : ℕ}

/-- Twice the symmetry center. Zero coefficients are allowed at either end. -/
def spanDegree (μ : Nat.Partition n) (k : ℕ) : ℕ :=
  let D := YoungDiagram.ofPartition μ
  ∑ u ∈ D.cells, (k * pathHeight D u + pathArm D u - 1)

/-- The functional equation for a polynomial centered at d/2. -/
def Centered (w : Polynomial ℕ) (d : ℕ) : Prop :=
  natValue w = q^d * Polynomial.eval₂ (Nat.castRingHom K) q⁻¹ w

/-- The coefficients rise weakly to a mode and then fall weakly. -/
def Unimodal (w : Polynomial ℕ) : Prop :=
  ∃ c : ℕ, (∀ j : ℕ, j < c → w.coeff j ≤ w.coeff (j+1)) ∧
    ∀ j : ℕ, c ≤ j → w.coeff (j+1) ≤ w.coeff j

/-- For t=qᵏ the sign is the parity of the number of selected cells. -/
def positivePowerTerm (D : YoungDiagram) (k : ℕ) (es : List Step) : K :=
  (-1 : K) ^ (es.map Step.cell).toFinset.card *
    ((∏ u ∈ untouched D es, ∑ j ∈ Finset.range (pathArm D u + k * pathHeight D u), q^j) *
      (es.map fun e => q ^ (e.beta + k * (e.epsilon * pathHeight D e.cell))).prod)

/-- The signed sum uses the original partition. -/
def positivePowerSum (μ ν : Nat.Partition n) (k : ℕ) : K :=
  ∑ᶠ p : Successful μ ν, positivePowerTerm (YoungDiagram.ofPartition μ) k p.val.2

/-- Unused cells supply the lengths of the intervals of possible marks. -/
def sortedJackSum (σ ν : Nat.Partition n) (k : ℕ) : ℕ :=
  let D := YoungDiagram.ofPartition σ
  ∑ᶠ p : Successful σ ν, ∏ u ∈ untouched D p.val.2, (k * pathHeight D u - pathArm D u)

end

end HKOY.Challenge

namespace HKOY.Challenge

open scoped Classical

/-- Non-vacuity of the standard bases and the two pairings. -/
theorem coordinates_exist {n : ℕ} (μ : Nat.Partition n) :
    (∃! g, IsMonomial μ g) ∧ (∃! g, IsPowerProduct μ g) ∧ (∃! g, IsSchur μ g) ∧
    (∃! b, IsHall b) ∧ (∃! b, IsMacdonald b) := by
  sorry

/-- The ordinary polynomials and integral form are uniquely specified. -/
theorem macdonald_exists {n : ℕ} (μ : Nat.Partition n) :
    (∃! f : Nat.Partition n → Sym, IsPFamily f) ∧ (∃! p, IsP μ p) ∧ (∃! g, IsJ μ g) := by
  sorry

/-- The two kinds of coordinates have unique integral polynomial lifts. -/
theorem lifts_exist {n : ℕ} (μ ν : Nat.Partition n) :
    (∃! p, ERep μ ν p) ∧ (∃! p, SRep μ ν p) := by
  sorry

/-- Evaluations exist and are unambiguous at all pairs of parameters. -/
theorem evaluations_exist {n : ℕ} (μ : Nat.Partition n) (x y : K) :
    ∃! g, IsSpecialization μ x y g := by
  sorry

/-- F and the sorted shape exist for every positive exponent. -/
theorem normalized_exists {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    (∃! f, IsF μ k f) ∧ (∃! σ, Sorted μ σ k) := by
  sorry

/-- Conjecture 1.1 and Theorem 1.2, with all parameters unrestricted. -/
theorem elementary_positivity {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (f : Sym) (hf : IsF μ k f) : ∃! w : Polynomial ℕ, natValue w = eCoeff f ν := by
  sorry

/-- Corollary 1.3 in the Hall scalar product. -/
theorem wilson_positivity {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (f : Sym) (hf : IsF μ k f) :
    ∃! w : Polynomial ℕ, IsSchurCoeff f ν (natValue w) := by
  sorry

/-- Lemma 5.1, forward use of the rearrangement criterion. Equality of the multisets is expressed by a permutation. -/
theorem sorting_preserves {n k : ℕ} (μ σ : Nat.Partition n)
    (h : Rearranged μ σ k) (f g : Sym) (hf : IsF μ k f) (hg : IsF σ k g) :
    f = g := by
  sorry

/-- Earlier draft, Proposition 7.6. General integral polynomials, without any shape restriction. -/
theorem block_criterion {n : ℕ} (p : Poly) (h : HasExpansion n p)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : Polynomial ℕ, p.eval (Polynomial.X^k) =
      (1-Polynomial.X)^n * w.map (Nat.castRingHom ℤ) := by
  sorry

/-- Earlier draft supplement. Implication between the two open conjectures, one pair at a time. -/
theorem blocks_imply_positive {n : ℕ} (μ ν : Nat.Partition n)
    (h : BlockPositive μ ν) (k : ℕ) (hk : 1 ≤ k) : Positive μ ν k := by
  sorry

/-- Earlier draft, Theorem 7.8, both statements, without a cutoff in k. -/
theorem through_nine {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    BlockPositive μ ν ∧ ∀ k : ℕ, 1 ≤ k → Positive μ ν k := by
  sorry

/-- All paths and all markings form finite sets, and the empty path occurs
at the conjugate shape. -/
theorem finite_paths {n : ℕ} (μ ν : Nat.Partition n) (k : ℕ) :
    Finite (Successful μ ν) ∧ Finite (Marked μ ν k) ∧
      ∃ p : Successful μ μ.conjugate, p.val.2 = [] := by
  sorry

/-- The step cells are distinct and have the required heights and arms. -/
theorem path_geometry {n : ℕ} {μ ν : Nat.Partition n} (p : Successful μ ν) :
    let D := YoungDiagram.ofPartition μ
    (p.val.2.map Step.cell).Nodup ∧ p.val.2.length ≤ n ∧
    ∀ e ∈ p.val.2, e.cell ∈ D ∧ pathHeight D e.cell = e.height ∧
      pathArm D e.cell = e.d ∧ e.beta ≤ e.d ∧ (e.epsilon = 0 ∨ e.epsilon = 1) := by
  sorry

/-- Theorem 1.4 in the two independent variables. -/
theorem independent_formula {n : ℕ} (μ ν : Nat.Partition n) (J : Sym) (h : IsJ μ J) :
    eCoeff J ν = pathSumIndependent μ ν q t := by
  sorry

/-- Theorem 5.4 using a sorted shape specified up to a permutation. -/
theorem positive_formula {n k : ℕ} (μ ν σ : Nat.Partition n) (hk : 1 ≤ k)
    (hs : Sorted μ σ k) (f : Sym) (hf : IsF μ k f) :
    eCoeff f ν = pathSumPositive σ ν k q := by
  sorry

/-- Corollary 5.5 for every coefficient of the natural polynomial. -/
theorem marked_formula {n k : ℕ} (μ ν σ : Nat.Partition n) (hk : 1 ≤ k)
    (hs : Sorted μ σ k) (f : Sym) (hf : IsF μ k f) (w : Polynomial ℕ)
    (hw : natValue w = eCoeff f ν) (j : ℕ) :
    w.coeff j = markedCount σ ν k j := by
  sorry

/-- Remark 5.7 includes the existence of the real limit. -/
theorem jack_formula {n : ℕ} (μ ν : Nat.Partition n) (a : ℝ) :
    IsJack μ ν a (pathSumJack μ ν a) ∧ ∃! L, IsJack μ ν a L := by
  sorry

/-- Corollary 5.6 and the signed expression in Remark 5.7 give the same limit. -/
theorem negative_limit {n k : ℕ} (μ ν σ : Nat.Partition n) (hk : 1 ≤ k)
    (hs : Sorted μ σ k) :
    IsHat μ ν k (markedTotal σ ν k : ℝ) ∧
    IsHat μ ν k (pathSumSigned μ ν k ℝ) ∧
    IsHat μ ν k ((k : ℝ)^n * pathSumJack μ ν (-1 / (k : ℝ))) ∧
    ∃! L, IsHat μ ν k L := by
  sorry

/-- The two families and the row expansion in the earlier draft’s Proposition 7.7. -/
theorem all_degree_blocks {n : ℕ} (μ : Nat.Partition n) :
    BlockPositive μ μ ∧ BlockPositive μ (Nat.Partition.indiscrete n).conjugate ∧
      BlockPositive (Nat.Partition.indiscrete n) μ := by
  sorry

/-- The positive-power statement cannot be extended to arbitrary real exponents. -/
theorem real_counterexample :
    ∃ p, SRep (Nat.Partition.indiscrete 3) (Nat.Partition.indiscrete 3).conjugate p ∧
    ∀ x k : ℝ, 0 < x → x < 1 → 1 < k → k < 2 →
      0 < (1-x)^3 ∧ evalAt x (x^k) p / (1-x)^3 < 0 := by
  sorry

/-- The number of nonzero coefficients over the independent field. -/
theorem nonzero_pairs :
    (∑ i ∈ Finset.range 8, countPairs (n := i+2) Nonzero) = 900 := by
  sorry

/-- Through degree five every pair admits the prescribed leg multiplicities. -/
theorem fixed_through_five {n : ℕ} (hn : n ≤ 5) (μ ν : Nat.Partition n) :
    FixedLegs μ ν := by
  sorry

/-- Exact support counts in degree six. -/
theorem fixed_counts :
    countPairs (n := 6) Nonzero = 64 ∧
    countPairs (n := 6) (fun μ ν => Nonzero μ ν ∧ FixedLegs μ ν) = 62 := by
  sorry

/-- The two exceptions in the earlier draft’s Remark 7.10, for unrestricted integer shifts. -/
theorem fixed_exceptions (μ ν : Nat.Partition 6) :
    FixedLegs μ ν ↔ ¬ ((μ = Nat.Partition.ofSums 6 ([4,2] : List ℕ) rfl ∧
      ν = Nat.Partition.ofSums 6 ([2,2,2] : List ℕ) rfl) ∨
      (μ = Nat.Partition.ofSums 6 ([3,2,1] : List ℕ) rfl ∧
        ν = Nat.Partition.ofSums 6 ([2,2,1,1] : List ℕ) rfl)) := by
  sorry

/-- Adjoining an equal full column preserves a block expansion. -/
theorem add_column {n N : ℕ} (μ ν : Nat.Partition n)
    (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ N)
    (hν : (YoungDiagram.ofPartition ν).colLen 0 ≤ N) (h : BlockPositive μ ν) :
    ∃ ρ τ : Nat.Partition (n+N),
      (YoungDiagram.ofPartition ρ).colLen 0 = N ∧ (YoungDiagram.ofPartition τ).colLen 0 = N ∧
      (∀ i : Fin N, (YoungDiagram.ofPartition ρ).rowLen i =
        (YoungDiagram.ofPartition μ).rowLen i + 1) ∧
      (∀ i : Fin N, (YoungDiagram.ofPartition τ).rowLen i =
        (YoungDiagram.ofPartition ν).rowLen i + 1) ∧ BlockPositive ρ τ := by
  sorry

/-- The sorted shape has the required row gaps and strict cell inequality. -/
theorem sorted_geometry {n k : ℕ} (μ σ : Nat.Partition n) (hk : 1 ≤ k) (hs : Sorted μ σ k) :
    let D := YoungDiagram.ofPartition σ
    (∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) ∧
      ∀ u ∈ D, pathArm D u < k * pathHeight D u := by
  sorry

/-- Evaluating the sum of products at one counts all choices of labels. -/
theorem count_at_one {n : ℕ} (σ ν : Nat.Partition n) (k : ℕ) :
    pathSumPositive σ ν k (1 : ℕ) = markedTotal σ ν k := by
  sorry

/-- Hook coordinates are positive in every degree. -/
theorem hook_positive {n : ℕ} (μ ν : Nat.Partition n)
    (h : 0 < (YoungDiagram.ofPartition ν).colLen 0 ∧
      ∀ i : Fin ((YoungDiagram.ofPartition ν).colLen 0), 0 < i.val →
        (YoungDiagram.ofPartition ν).rowLen i = 1)
    (k : ℕ) (hk : 1 ≤ k) : Positive μ ν k := by
  sorry

/-- Width at most two suffices for block positivity. -/
theorem two_columns {n : ℕ} (μ ν : Nat.Partition n)
    (h : (YoungDiagram.ofPartition μ.conjugate).colLen 0 ≤ 2) :
    BlockPositive μ ν := by
  sorry

/-- Either unit coefficient in the elementary-to-Schur transition matrix
gives a block expansion, in the two orientations of the Kostka criterion. -/
theorem multiplicity_one {n : ℕ} (μ ν : Nat.Partition n)
    (h : IsSchurCoeff (eVector ν) μ.conjugate 1 ∨
         IsSchurCoeff (eVector μ.conjugate) ν 1) :
    BlockPositive μ ν := by
  sorry

/-- The power and alphabet prescriptions determine the modified form uniquely. -/
theorem modified_exists {n : ℕ} (μ : Nat.Partition n) :
    (∀ d : ℕ, 0 < d → ∃! p, IsPower d p) ∧ (∃! U, IsDifferenceMap U) ∧
    (∃! f, IsModified μ f) ∧ (∃! U, IsDiagramReader μ U) := by
  sorry

/-- The prefixed partition exists at every size tested by the interpolation statement. -/
theorem augmented_exists {n r : ℕ} (δ : Nat.Partition r)
    (hn : r + (YoungDiagram.ofPartition δ).rowLen 0 ≤ n) :
    ∃! τ : Nat.Partition n, IsAugmented δ τ := by
  sorry

/-- Theorem 2.2, including uniqueness, the degree bound, and Laurent integrality. -/
theorem stable_schur {r : ℕ} (δ : Nat.Partition r) : ∃! g, Interpolates δ g := by
  sorry

/-- A reduced balanced array admits a split, even if there is no exchange. -/
theorem splitting_step (W : TwoRows) (hb : (W.map Prod.fst).sum = (W.map Prod.snd).sum)
    (hl : ∀ w ∈ W, 0 < w.2) (hz : ∃ h, (0,h) ∈ W) :
    ∃ e : Step, e.start = W ∧ e.Allowed ∧ e.amount = 1 ∧ 2 ≤ e.target.1 := by
  sorry

/-- Steps in the same row select cells from right to left. -/
theorem path_order {n : ℕ} {μ ν : Nat.Partition n} (p : Successful μ ν) :
    (p.val.2.map Step.cell).Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 < a.2)) := by
  sorry

/-- Both directions of Lemma 5.1 for the independently characterized specializations. -/
theorem shifted_criterion {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (f g : Sym) (hf : IsF μ k f) (hg : IsF ν k g) : f = g ↔ Rearranged μ ν k := by
  sorry

/-- Lemma 5.3 for every diagram, including the empty diagram. -/
theorem row_gap_criterion (D : YoungDiagram) (k : ℕ) :
    (∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) ↔
    ∀ u ∈ D, pathArm D u < k * pathHeight D u := by
  sorry

/-- The exact product and the count in Corollary 5.6. -/
theorem sorted_jack_formula {n k : ℕ} (μ ν σ : Nat.Partition n) (hk : 1 ≤ k)
    (hs : Sorted μ σ k) :
    IsHat μ ν k (sortedJackSum σ ν k : ℝ) ∧ sortedJackSum σ ν k = markedTotal σ ν k := by
  sorry

/-- Section 6. The functional equation, coefficient symmetry and support bound. -/
theorem palindromic {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (f : Sym) (hf : IsF μ k f) (w : Polynomial ℕ) (hw : natValue w = eCoeff f ν) :
    Centered w (spanDegree μ k) ∧
      (∀ j ≤ spanDegree μ k, w.coeff j = w.coeff (spanDegree μ k - j)) ∧
      (∀ j, spanDegree μ k < j → w.coeff j = 0) := by
  sorry

/-- Section 6. Weak unimodality in every reported degree and exponent. -/
theorem small_unimodal {n k : ℕ} (hn : n ≤ 11) (μ ν : Nat.Partition n)
    (hk : 1 ≤ k) (hk' : k ≤ 5) (f : Sym) (hf : IsF μ k f)
    (w : Polynomial ℕ) (hw : natValue w = eCoeff f ν) : Unimodal w := by
  sorry

/-- Section 6. Two distinct summands in the same positive expansion have different centers. -/
theorem different_centers :
    let μ := Nat.Partition.ofSums 2 ([2] : List ℕ) rfl
    let D := YoungDiagram.ofPartition μ
    Sorted μ μ 2 ∧ ∃ p r : Successful μ μ, p ≠ r ∧
      (∀ d, Centered (positiveProduct D 2 Polynomial.X p.val.2) d ↔ d = 5) ∧
      (∀ d, Centered (positiveProduct D 2 Polynomial.X r.val.2) d ↔ d = 1) := by
  sorry

/-- Section 6. The elementary expansion at a positive power of q has signed terms. -/
theorem positive_power_formula {n : ℕ} (μ ν : Nat.Partition n) (k : ℕ)
    (J : Sym) (h : IsSpecialization μ q (q^k) J) :
    eCoeff J ν / (1-q)^n = positivePowerSum μ ν k := by
  sorry

/-- Section 6. The two-box diagonal gives a negative q-integer for every positive k. -/
theorem positive_power_negative {k : ℕ} (hk : 1 ≤ k) :
    let μ := Nat.Partition.ofSums 2 ([2] : List ℕ) rfl
    ∀ J, IsSpecialization μ q (q^k) J →
      eCoeff J μ / (1-q)^2 = -(∑ j ∈ Finset.range (2*k),q^j) ∧
      ¬ ∃ w : Polynomial ℕ, natValue w = eCoeff J μ / (1-q)^2 := by
  sorry

end HKOY.Challenge
