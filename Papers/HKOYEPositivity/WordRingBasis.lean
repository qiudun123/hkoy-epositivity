module

public import Papers.HKOYEPositivity.ASEPIdentity
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # ASEP basis of the full polynomial ring on a fixed alphabet

The word space keeps the length of a word even when it has trailing zeros.
Restriction to one length and decoding gives a polynomial basis, with no
choice of a homogeneous degree.
-/

@[expose] public section
namespace LeanSF.HKOYEPositivity

open Module MvPolynomial CoefficientField

namespace ASEP

variable {K : Type*} [Field K] {A : WordBasis K} {s : ℕ}

/-- Words of the specified length, allowing arbitrary total degree. -/
abbrev RingWord (s : ℕ) := {w : List ℕ // w.length = s}

/-- The decoded vectors of a homogeneous word basis remain independent
when restricted to any common word length. -/
theorem ringWord_independent (h : Homogeneous A) (s : ℕ) :
    LinearIndependent K (fun w : RingWord s => decode s (A w.val)) := by
  apply LinearIndependent.of_comp (encode s)
  have he : (encode s) ∘ (fun w : RingWord s => decode s (A w.val)) =
      A ∘ Subtype.val := by
    funext w
    exact encode_decode fun _ hw => (h _ _ hw).1.trans w.property
  rw [he]
  exact A.linearIndependent.comp _ Subtype.val_injective

/-- Every monomial and hence every polynomial is a linear combination
of basis vectors indexed by words of length s. -/
theorem ringWord_span (h : Homogeneous A) (s : ℕ) :
    ⊤ ≤ Submodule.span K (Set.range (fun w : RingWord s => decode s (A w.val))) := by
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | monomial d a =>
    have hw : List.ofFn d ∈ block d.degree s :=
      mem_block.mpr ⟨List.length_ofFn, sum_ofFn d⟩
    rw [← decode_encode (MvPolynomial.monomial d a), encode_monomial, map_smul, expand_vector h hw, map_sum]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro v hv
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v,(mem_block.mp hv).1⟩,rfl⟩)

/-- The full polynomial basis at a fixed length, including the zero-letter
polynomial ring. -/
noncomputable def ringWordBasis (h : Homogeneous A) (s : ℕ) :
    Basis (RingWord s) K (MvPolynomial (Fin s) K) :=
  Basis.mk (ringWord_independent h s) (ringWord_span h s)

/-- Every vector in the basis is the corresponding word polynomial. -/
theorem ringWordBasis_apply (h : Homogeneous A) (w : RingWord s) :
    ringWordBasis h s w = decode s (A w.val) := by
  rw [ringWordBasis, Basis.mk_apply]

/-- The basis coordinate in the polynomial ring agrees with the coordinate
in the word space, including on inhomogeneous polynomials. -/
theorem ringWordBasis_coord (h : Homogeneous A) (w : RingWord s) :
    (ringWordBasis h s).coord w = (A.coord w.val).comp (encode s) := by
  apply (ringWordBasis h s).ext
  intro v
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, LinearMap.comp_apply,
    ringWordBasis_apply, encode_decode (fun _ hv => (h _ _ hv).1.trans v.property), coord_self]
  simp only [Subtype.val_inj]

/-- The inverse coefficient C for any pair of words of a common length
is the corresponding coordinate of a genuine finite-variable monomial. -/
theorem ringWordBasis_monomial (h : Homogeneous A) (u v : RingWord s) :
    (ringWordBasis h s).coord v (MvPolynomial.monomial (exponent s u.val) 1) =
      coeff A (u.val.zip v.val) := by
  rw [ringWordBasis_coord, LinearMap.comp_apply, encode_monomial, ofFn_exponent u.property,
    one_smul, coeff_zip A (u.property.trans v.property.symm)]

end ASEP

/-- The ASEP polynomials at independent parameters form a basis of
the entire polynomial ring over ℚ(q,t) on s variables. -/
noncomputable def asepRingBasis (s : ℕ) :
    Basis (ASEP.RingWord s) RationalFunction (MvPolynomial (Fin s) RationalFunction) :=
  ASEP.ringWordBasis asep_laws.homogeneous s

/-- The basis elements are the actual queue polynomials. -/
theorem asepRingBasis_apply {s : ℕ} (w : ASEP.RingWord s) :
    asepRingBasis s w = ASEP.decode s (MLQ.queues q t w.val) := by
  exact (ASEP.ringWordBasis_apply (A := asep) asep_laws.homogeneous w).trans
    (congrArg (ASEP.decode s) (asep_apply w.val))

end LeanSF.HKOYEPositivity
