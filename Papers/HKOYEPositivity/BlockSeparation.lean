module

public import Papers.HKOYEPositivity.BlockTable6

/-! # Integer linear functionals for fixed leg multisets

The coefficient weights are periodic in the q-exponent. This gives stronger
obstructions than the bounded-interval tests in the earlier draft. The q-shift
and all factor exponents are arbitrary integers. No grouping of the binomials
into blocks is required for the obstruction.
-/

public section

namespace LeanSF.HKOYEPositivity.Certificate.Separation

open LaurentPolynomial

/-- A pair (b,e) denotes the factor 1 − q^e t^b. -/
abbrev Factor := ℕ × ℤ

/-- Integer weights indexed by q-residue and t-degree. -/
abbrev Weights := ℕ → ℕ → ℤ

/-- Recursively apply the finite differences for a list of binomial factors. -/
@[expose] def score (m : ℕ) (w : Weights) : List Factor → ℤ → ℕ → ℤ
  | [], a, b => w (a % (m : ℤ)).toNat b
  | (d,e) :: l, a, b => score m w l a b - score m w l (a+e) (b+d)

/-- The factors of a given t-degree are selected in increasing q-residue order. -/
@[expose] def allowed (l : List Factor) (b e : ℕ) : Bool :=
  l.all fun v => decide (v.1 = b → v.2 ≤ (e : ℤ))

/-- Enumerate the q-residues for the remaining factors, then the overall
q-shift. The accumulator holds the factors already selected. -/
@[expose] def scan (m : ℕ) (w : Weights) : List ℕ → List Factor → Bool
  | [], l => (List.range m).all fun a => decide (0 ≤ score m w l a 0)
  | b :: bs, l => (List.range m).all fun (e : ℕ) =>
      if allowed l b e then scan m w bs ((b,↑e)::l) else true

/-- Evaluate the periodic integer weights linearly on every Laurent
coefficient of a polynomial in t. -/
@[expose] noncomputable def functional (m : ℕ) (w : Weights) : Bivariate →+ ℚ where
  toFun p := p.sum fun b g => g.coeff.sum fun a v => v * (w (a % (m : ℤ)).toNat b : ℚ)
  map_zero' := by simp
  map_add' p q := by
    apply Polynomial.sum_add_index
    · intro i
      simp
    · intro i a b
      rw [AddMonoidAlgebra.coeff_add]
      apply Finsupp.sum_add_index
      · intro z _
        simp
      · intro z _ x y
        exact add_mul _ _ _

/-- The functional evaluates a scalar multiple of a monomial directly. -/
theorem functional_monomial (m : ℕ) (w : Weights) (x : ℚ) (a : ℤ) (b : ℕ) :
    functional m w (scalar x * monomial a b) = x * (w (a % (m : ℤ)).toNat b : ℚ) := by
  rw [scalar, monomial, ← mul_assoc, ← map_mul, ← single_eq_C_mul_T,
    Polynomial.C_mul_X_pow_eq_monomial]
  change Polynomial.sum (Polynomial.monomial b (AddMonoidAlgebra.single a x : LaurentPolynomial ℚ)) (fun j g =>
    g.coeff.sum fun i v => v * (w (i % (m : ℤ)).toNat j : ℚ)) = _
  rw [Polynomial.sum_monomial_index _ _ (by simp), AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

/-- An arbitrary product of factors with positive t-degrees in the applications. -/
@[expose] noncomputable def factors (l : List Factor) : Bivariate :=
  (l.map fun v => 1 - monomial v.2 v.1).prod

/-- The integer difference recursion computes the value on the full product
without enumerating the polynomial coefficients. -/
theorem functional_factors (m : ℕ) (w : Weights) (x : ℚ) (l : List Factor) (a : ℤ) (b : ℕ) :
    functional m w (scalar x * monomial a b * factors l) = x * (score m w l a b : ℚ) := by
  induction l generalizing a b with
  | nil => rw [factors, List.map_nil, List.prod_nil, mul_one, functional_monomial, score]
  | cons v l ih =>
    obtain ⟨d,e⟩ := v
    have h : factors ((d,e) :: l) = (1 - monomial e d) * factors l := rfl
    rw [h, ← mul_assoc, mul_sub, mul_one, mul_assoc (scalar x) (monomial a b),
      monomial_mul, sub_mul, map_sub, ih, ih, score, Int.cast_sub, mul_sub]

/-- Reordering the factors does not change the product. -/
theorem factors_perm {l k : List Factor} (h : l.Perm k) : factors l = factors k :=
  (h.map _).prod_eq


/-- Replacing every q-exponent by its canonical residue does not change
the value of the functional on the product. -/
theorem score_reduce (m : ℕ) (w : Weights) (l : List Factor) (a c : ℤ) (b : ℕ)
    (ha : a % (m : ℤ) = c % (m : ℤ)) :
    score m w (l.map fun v => (v.1, v.2 % (m : ℤ))) c b = score m w l a b := by
  induction l generalizing a c b with
  | nil => rw [List.map_nil, score, score, ha]
  | cons v l ih =>
    obtain ⟨d,e⟩ := v
    simp only [List.map_cons, score]
    rw [ih a c b ha]
    have hh : (a+e) % (m : ℤ) = (c + e % (m : ℤ)) % (m : ℤ) := by
      rw [Int.add_emod_emod, Int.add_emod, ha, ← Int.add_emod]
    rw [ih _ _ _ hh]

/-- Move a factor of minimal residue among those with a prescribed t-degree
to the front, leaving a permutation of all other factors. -/
theorem extract_min {b : ℕ} {bs : List ℕ} {l : List Factor}
    (h : (l.map Prod.fst).Perm (b::bs)) :
    ∃ (e : ℤ) (k : List Factor), ((b,e)::k).Perm l ∧ (k.map Prod.fst).Perm bs ∧
      ∀ y ∈ k, y.1 = b → e ≤ y.2 := by
  let s := l.toFinset.filter (fun v => v.1 = b)
  have hs : s.Nonempty := by
    obtain ⟨x, hx, hb⟩ := List.mem_map.mp (h.mem_iff.mpr List.mem_cons_self)
    exact ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hb⟩⟩
  obtain ⟨⟨c,e⟩, hm, hmin⟩ := Finset.exists_min_image s Prod.snd hs
  obtain ⟨hx,hc⟩ := Finset.mem_filter.mp hm
  change c = b at hc
  subst c
  obtain ⟨r,t,hr⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hx)
  have hp : ((b,e)::(r ++ t)).Perm l := by
    rw [hr]
    exact List.perm_cons_append_cons _ (List.Perm.refl _)
  refine ⟨e, r ++ t, hp, ?_, ?_⟩
  · have he := (hp.map Prod.fst).trans h
    rw [List.map_cons] at he
    exact he.cons_inv
  · intro y hy hb
    have hv := hp.mem_iff.mp (List.mem_cons_of_mem _ hy)
    exact hmin _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,hb⟩)

/-- Soundness of the ordered enumeration on canonical residues. -/
theorem scan_sound {m : ℕ} {w : Weights} {bs : List ℕ} {acc l : List Factor}
    (h : scan m w bs acc = true)
    (hp : (l.map Prod.fst).Perm bs)
    (hr : ∀ y ∈ l, 0 ≤ y.2 ∧ y.2 < (m : ℤ))
    (hs : ∀ y ∈ l, ∀ x ∈ acc, x.1 = y.1 → x.2 ≤ y.2)
    (a : ℕ) (ha : a < m) :
    0 ≤ functional m w (scalar 1 * monomial a 0 * (factors l * factors acc)) := by
  induction bs generalizing acc l with
  | nil =>
    have hl : l = [] := by simpa using hp.eq_nil
    subst l
    have h₀ : factors [] = 1 := rfl
    rw [h₀, one_mul, functional_factors, one_mul, Int.cast_nonneg_iff]
    rw [scan, List.all_eq_true] at h
    exact of_decide_eq_true (h a (List.mem_range.mpr ha))
  | cons b bs ih =>
    obtain ⟨e,k,hperm,hk,hmin⟩ := extract_min hp
    have he : (b,e) ∈ l := hperm.mem_iff.mp List.mem_cons_self
    have he' : 0 ≤ e ∧ e < (m : ℤ) := hr _ he
    have heq : (↑e.toNat : ℤ) = e := Int.toNat_of_nonneg he'.1
    have hal : allowed acc b e.toNat = true := by
      rw [allowed, List.all_eq_true]
      intro x hx
      apply decide_eq_true
      rw [heq]
      exact hs (b,e) he x hx
    rw [scan, List.all_eq_true] at h
    have ht := h e.toNat (List.mem_range.mpr (by omega))
    rw [ite_eq_left hal, heq] at ht
    have hy : ∀ y ∈ k, y ∈ l := fun y hk' => hperm.mem_iff.mp (List.mem_cons_of_mem _ hk')
    have hafter : ∀ y ∈ k, ∀ x ∈ (b,e)::acc, x.1 = y.1 → x.2 ≤ y.2 := by
      intro y hky x hx hxy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hmin _ hky hxy.symm
      · exact hs y (hy _ hky) x hx hxy
    rw [← factors_perm hperm]
    have hmove : factors ((b,e)::k) * factors acc = factors k * factors ((b,e)::acc) := by
      simp only [factors, List.map_cons, List.prod_cons]
      ac_rfl
    rw [hmove]
    exact ih ht hk (fun y hky => hr y (hy _ hky)) hafter

/-- An ordered finite residue check covers every integer exponent and
arbitrary permutations of the same t-multiset. -/
theorem unrestricted {m : ℕ} {w : Weights} {bs : List ℕ} (hm : 0 < m)
    (h : scan m w bs [] = true) (a : ℤ) (l : List Factor)
    (hl : (l.map Prod.fst).Perm bs) :
    0 ≤ score m w l a 0 := by
  let k := l.map fun v => (v.1, v.2 % (m : ℤ))
  have hm' : 0 < (m : ℤ) := Int.natCast_pos.mpr hm
  have hr : ∀ y ∈ k, 0 ≤ y.2 ∧ y.2 < (m : ℤ) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨Int.emod_nonneg _ hm'.ne', Int.emod_lt_of_pos _ hm'⟩
  have hp : (k.map Prod.fst).Perm bs := by
    simpa only [k, List.map_map, Function.comp_def] using hl
  have h₀ := Int.emod_nonneg a hm'.ne'
  have h₁ := Int.emod_lt_of_pos a hm'
  have hw := scan_sound h hp hr (by simp) (a % (m : ℤ)).toNat (by omega)
  have hnil : factors [] = 1 := rfl
  rw [hnil, mul_one, functional_factors, one_mul, Int.cast_nonneg_iff, Int.toNat_of_nonneg h₀] at hw
  rwa [score_reduce m w l a _ _ (Int.emod_emod a _).symm] at hw

/-- An expansion into pure q-shifts with a prescribed t-exponent multiset.
Allowing arbitrary integer q-exponents and nonnegative rational weights
only enlarges the class that a negative functional value rules out. -/
@[expose] def Fixed (bs : List ℕ) (P : Bivariate) : Prop :=
  ∃ terms : List Bivariate, P = terms.sum ∧
    ∀ g ∈ terms, ∃ (x : ℚ) (a : ℤ) (l : List Factor),
      0 ≤ x ∧ (l.map Prod.fst).Perm bs ∧
        g = scalar x * monomial a 0 * factors l

/-- Nonnegativity on every summand gives nonnegativity on the entire cone. -/
theorem Fixed.nonnegative {m : ℕ} {w : Weights} {bs : List ℕ} {P : Bivariate}
    (hf : Fixed bs P) (hm : 0 < m) (h : scan m w bs [] = true) :
    0 ≤ functional m w P := by
  obtain ⟨terms, rfl, ht⟩ := hf
  rw [map_list_sum]
  apply List.sum_nonneg
  intro v hv
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
  obtain ⟨x, a, l, hx, hl, rfl⟩ := ht g hg
  rw [functional_factors]
  exact mul_nonneg hx (Int.cast_nonneg (unrestricted hm h a l hl))

/-- Flatten a block into its factors, retaining all negative exponents. -/
@[expose] def unpack (B : Block) : List Factor :=
  (List.range B.r).map fun (i : ℕ) => (B.b, B.c - (i : ℤ))

/-- Flattening a block preserves its actual Laurent polynomial. -/
theorem factors_unpack (B : Block) : factors (unpack B) = B.polynomial := by
  rw [factors, unpack, List.map_map, Block.polynomial, ← List.toFinset_range,
    List.prod_toFinset _ List.nodup_range]
  rfl

/-- Flattening the complete list preserves the product. -/
theorem factors_flatMap (l : List Block) : factors (l.flatMap unpack) = blockProduct l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons]
    have h : ∀ r s, factors (r ++ s) = factors r * factors s := by
      intro r s
      rw [factors, List.map_append, List.prod_append]
      rfl
    rw [h, factors_unpack, ih]
    rfl

/-- The earlier draft's fixed-leg expansions, with arbitrary q-shifts. -/
@[expose] def FixedBlocks (n : ℕ) (bs : List ℕ) (P : Bivariate) : Prop :=
  ∃ terms : List (BlockTerm n), P = (terms.map BlockTerm.polynomial).sum ∧
    ∀ t ∈ terms, t.tShift = 0 ∧ ((t.blocks.flatMap unpack).map Prod.fst).Perm bs

/-- Any fixed-leg expansion by genuine blocks is in the larger cone. -/
theorem FixedBlocks.toFixed {n : ℕ} {bs : List ℕ} {P : Bivariate}
    (h : FixedBlocks n bs P) : Fixed bs P := by
  obtain ⟨terms, he, hterms⟩ := h
  refine ⟨terms.map BlockTerm.polynomial, he, ?_⟩
  intro g hg
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hb, hp⟩ := hterms _ ht
  refine ⟨t.weight, t.qShift, t.blocks.flatMap unpack, t.weight_pos.le, hp, ?_⟩
  rw [BlockTerm.polynomial, hb, factors_flatMap]
  rfl

/-- Apply the integer functional to a sparse signed polynomial. -/
@[expose] def sparseValue (m : ℕ) (w : Weights) (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun v => v.2.2 * w ((v.1 : ℤ) % (m : ℤ)).toNat v.2.1).sum

/-- The sparse integer formula gives the value in the rational Laurent ring. -/
theorem functional_sparse (m : ℕ) (w : Weights) (l : List (ℕ × ℕ × ℤ)) :
    functional m w (extendCoeffs (sparse l).poly) = (sparseValue m w l : ℚ) := by
  induction l with
  | nil => simp [sparse, Expr.sum_poly, sparseValue]
  | cons a l ih =>
    have h : (sparse (a::l)).poly = (Expr.atom a.2.2 a.1 a.2.1).poly + (sparse l).poly := rfl
    rw [h, map_add, map_add, ih, extend_atom, functional_monomial]
    simp only [sparseValue, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]

/-- Explicit weight vector for μ = (4,2), periodic in q modulo five. -/
@[expose] def weights42 (a b : ℕ) : ℤ :=
  let rows : List (List ℤ) := [
    [5,-1,8,0,-2,0,0,0,0],
    [5,0,0,2,-3,1,0,0,0],
    [2,0,1,2,-2,0,1,-1,0],
    [5,0,0,0,-1,1,1,0,-1],
    [3,0,8,2,-1,0,0,0,0]]
  ((rows[a]?.getD [])[b]?).getD 0

/-- Explicit weight vector for μ = (3,2,1), periodic in q modulo three. -/
@[expose] def weights321 (a b : ℕ) : ℤ :=
  let rows : List (List ℤ) := [
    [6,-1,0,2,0,0,0,0,0,0,0],
    [6,0,0,1,0,-1,-1,4,0,0,0],
    [6,-1,0,1,0,0,0,0,0,0,0]]
  ((rows[a]?.getD [])[b]?).getD 0

/-- The list of upper-leg lengths, in row-major cell order. -/
@[expose] def legs (μ : Shape) : List ℕ :=
  (hookExponents μ).map Prod.snd

/-- Clearing the unit denominator on a degree-six row. -/
theorem unit_row {r : Row} (h : r.denominator = 1) (ν : Shape) :
    r.laurent ν = extendCoeffs (r.coeff ν) := by
  rw [Row.laurent, Entry.laurent, h]
  simp [scalar, Row.coeff]

/-- The sparse signed polynomial for (4,2) and (2,2,2). -/
@[expose] def support42 : List (ℕ × ℕ × ℤ) :=
  [(0, 3, -1), (0, 4, 2), (0, 5, -1), (1, 1, -1), (1, 2, 4), (1, 3, -4), (1, 5, 1), (2, 0, 1), (2, 1, -3), (2, 2, 4), (2, 3, -2), (2, 4, -3), (2, 5, 5), (2, 6, -2), (3, 1, -3), (3, 2, 4), (3, 3, 4), (3, 4, -9), (3, 5, 6), (3, 6, -2), (3, 7, -1), (3, 8, 1), (4, 0, 1), (4, 1, -1), (4, 2, -2), (4, 3, 6), (4, 4, -9), (4, 5, 4), (4, 6, 4), (4, 7, -3), (5, 2, -2), (5, 3, 5), (5, 4, -3), (5, 5, -2), (5, 6, 4), (5, 7, -3), (5, 8, 1), (6, 3, 1), (6, 5, -4), (6, 6, 4), (6, 7, -1), (7, 3, -1), (7, 4, 2), (7, 5, -1)]

/-- The sparse signed polynomial for (3,2,1) and (2,2,1,1). -/
@[expose] def support321 : List (ℕ × ℕ × ℤ) :=
  [(0, 1, -1), (0, 2, 3), (0, 3, -2), (0, 4, -2), (0, 5, 3), (0, 6, -1), (1, 0, 1), (1, 1, -4), (1, 2, 3), (1, 3, 6), (1, 4, -9), (1, 6, 5), (1, 7, -2), (2, 0, 1), (2, 1, -1), (2, 2, -4), (2, 3, 6), (2, 4, 3), (2, 5, -10), (2, 6, 3), (2, 7, 6), (2, 8, -4), (2, 9, -1), (2, 10, 1), (3, 3, -2), (3, 4, 5), (3, 6, -9), (3, 7, 6), (3, 8, 3), (3, 9, -4), (3, 10, 1), (4, 4, -1), (4, 5, 3), (4, 6, -2), (4, 7, -2), (4, 8, 3), (4, 9, -1)]

/-- The linear functional gives a strictly negative value on the first target. -/
theorem target42 :
    functional 5 weights42 ((table6.row [4,2]).laurent [2,2,2]) = -3 := by
  rw [unit_row (show (table6.row [4,2]).denominator = 1 by decide +kernel), Row.coeff]
  have h := Expr.eq_of_agrees
    (p := ((table6.row [4,2]).entry [2,2,2]).expr) (q := sparse support42)
    (bits := 96) (stride := 8) (by decide +kernel)
  rw [h, functional_sparse, show sparseValue 5 weights42 support42 = -3 by decide +kernel]
  simp

/-- The second target uses a different row from the earlier draft's second expansion. -/
theorem target321 :
    functional 3 weights321 ((table6.row [3,2,1]).laurent [2,2,1,1]) = -4 := by
  rw [unit_row (show (table6.row [3,2,1]).denominator = 1 by decide +kernel), Row.coeff]
  have h := Expr.eq_of_agrees
    (p := ((table6.row [3,2,1]).entry [2,2,1,1]).expr) (q := sparse support321)
    (bits := 96) (stride := 5) (by decide +kernel)
  rw [h, functional_sparse, show sparseValue 3 weights321 support321 = -4 by decide +kernel]
  simp

/-- Enumerate residues modulo three for every distribution with legs (3,2,1). -/
theorem scan321 : scan 3 weights321 (legs [3,2,1]) [] = true := by
  decide +kernel

/-- Enumerate residues modulo five for every distribution with legs (4,2). -/
theorem scan42 : scan 5 weights42 (legs [4,2]) [] = true := by
  decide +kernel

/-- No fixed-multiset expansion for the first pair, even allowing
unbounded integer exponents and arbitrary ungrouped factors. -/
theorem impossible42 : ¬Fixed (legs [4,2]) ((table6.row [4,2]).laurent [2,2,2]) := by
  intro h
  have hh := h.nonnegative (by decide) scan42
  rw [target42] at hh
  exact (by decide : ¬(0 : ℚ) ≤ -3) hh

/-- No fixed-multiset expansion for the second pair, with the same unrestricted
interpretation of the q-exponents. -/
theorem impossible321 : ¬Fixed (legs [3,2,1]) ((table6.row [3,2,1]).laurent [2,2,1,1]) := by
  intro h
  have hh := h.nonnegative (by decide) scan321
  rw [target321] at hh
  exact (by decide : ¬(0 : ℚ) ≤ -4) hh

/-- In particular the original block requirement fails for both pairs,
even before imposing the interval [−3,d+3]. -/
theorem impossible_fixedBlocks :
    (¬ FixedBlocks 6 (legs [4,2]) ((table6.row [4,2]).laurent [2,2,2])) ∧
    (¬ FixedBlocks 6 (legs [3,2,1]) ((table6.row [3,2,1]).laurent [2,2,1,1])) :=
  ⟨fun h => impossible42 h.toFixed, fun h => impossible321 h.toFixed⟩

end LeanSF.HKOYEPositivity.Certificate.Separation
