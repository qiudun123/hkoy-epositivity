module

public import Papers.HKOYEPositivity.WordBlocks
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Finite homogeneous polynomials and word coordinates

The word space retains all lengths. On the summand of length s, its
monomial coordinates identify it with the polynomial ring in s variables.
Restrict the word basis to a basis of Mathlib's homogeneous submodule.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open Module MvPolynomial

variable {s n : ℕ} {K : Type*} [Field K]

/-- Exponent vector of the first s letters of a word. -/
noncomputable def exponent (s : ℕ) (w : List ℕ) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => w.toFinsupp i.val)

theorem exponent_ofFn (d : Fin s →₀ ℕ) : exponent s (List.ofFn d) = d := by
  ext i
  change (List.ofFn d).toFinsupp i.val = d i
  rw [List.toFinsupp_apply_lt _ _ (by simp), List.getElem_ofFn]

theorem ofFn_exponent {w : List ℕ} (h : w.length = s) :
    List.ofFn (exponent s w) = w := by
  subst s
  apply List.ext_getElem
  · simp
  intro i _ hi
  rw [List.getElem_ofFn]
  exact List.toFinsupp_apply_lt _ _ hi

theorem sum_ofFn (d : Fin s →₀ ℕ) : (List.ofFn d).sum = d.degree := by
  rw [List.sum_ofFn, Finsupp.degree_eq_sum]

theorem exponent_degree {w : List ℕ} (h : w.length = s) : (exponent s w).degree = w.sum := by
  rw [← sum_ofFn, ofFn_exponent h]

theorem mapDomain_ofFn (d : Fin s →₀ ℕ) :
    Finsupp.mapDomain Fin.val d = (List.ofFn d).toFinsupp := by
  ext i
  by_cases hi : i < s
  · exact (Finsupp.mapDomain_apply_of_injective Fin.val_injective d ⟨i,hi⟩).trans
      (by rw [List.toFinsupp_apply_lt _ _ (by simp [hi]), List.getElem_ofFn])
  · rw [Finsupp.mapDomain_of_notMem_range d i (by rintro ⟨j,rfl⟩; exact hi j.isLt),
      List.toFinsupp_apply_le _ _ (by simp [Nat.le_of_not_lt hi])]

/-- Encode a polynomial while remembering the number of variables. -/
noncomputable def encode (s : ℕ) : MvPolynomial (Fin s) K →ₗ[K] Space K :=
  (Finsupp.lmapDomain K K (fun d : Fin s →₀ ℕ => List.ofFn d)).comp
    (MvPolynomial.basisMonomials (Fin s) K).repr.toLinearMap

/-- Read word coordinates as a polynomial in s variables. -/
noncomputable def decode (s : ℕ) : Space K →ₗ[K] MvPolynomial (Fin s) K :=
  Finsupp.linearCombination K fun w => monomial (exponent s w) 1

theorem encode_monomial (d : Fin s →₀ ℕ) (a : K) :
    encode s (monomial d a) = a • Z (List.ofFn d) := by
  have he : monomial d (1 : K) = MvPolynomial.basisMonomials (Fin s) K d := rfl
  have hm : monomial d a = a • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, he, encode, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Basis.repr_self, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

theorem encode_apply (p : MvPolynomial (Fin s) K) (d : Fin s →₀ ℕ) :
    encode s p (List.ofFn d) = p.coeff d := by
  rw [encode, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply]
  have hi : Function.Injective (fun e : Fin s →₀ ℕ => List.ofFn e) :=
    fun _ _ h => DFunLike.coe_injective (List.ofFn_injective h)
  exact Finsupp.mapDomain_apply_of_injective hi _ d

theorem encode_support {p : MvPolynomial (Fin s) K} {w : List ℕ} (hw : w ∈ (encode s p).support) :
    ∃ d ∈ p.support, w = List.ofFn d := by
  rw [Finsupp.mem_support_iff] at hw
  by_cases h : w ∈ Set.range (fun d : Fin s →₀ ℕ => List.ofFn d)
  · obtain ⟨d,rfl⟩ := h
    rw [encode_apply] at hw
    exact ⟨d, MvPolynomial.mem_support_iff.mpr hw, rfl⟩
  · rw [encode, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply] at hw
    exact False.elim (hw (Finsupp.mapDomain_of_notMem_range _ w h))

theorem encode_length (p : MvPolynomial (Fin s) K) :
    ∀ w ∈ (encode s p).support, List.length w = s := by
  intro w hw
  obtain ⟨_,_,rfl⟩ := encode_support hw
  exact List.length_ofFn

theorem encode_homogeneous {p : MvPolynomial (Fin s) K} (hp : p.IsHomogeneous n) :
    (encode s p).support ⊆ block n s := by
  intro w hw
  obtain ⟨d,hd,rfl⟩ := encode_support hw
  exact mem_block.mpr ⟨List.length_ofFn, (sum_ofFn d).trans (by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd))⟩

theorem decode_Z (s : ℕ) (w : List ℕ) :
    decode s (Z w : Space K) = monomial (exponent s w) 1 := linear_Z _ w

theorem encode_decode {v : Space K} (hv : ∀ w ∈ v.support, w.length = s) :
    encode s (decode s v) = v := by
  apply on_support v ((encode s).comp (decode s)) LinearMap.id
  intro w hw
  rw [LinearMap.comp_apply, decode_Z, encode_monomial, ofFn_exponent (hv w hw), one_smul]
  rfl

theorem decode_encode (p : MvPolynomial (Fin s) K) : decode s (encode s p) = p := by
  conv => lhs; rw [p.as_sum, map_sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) p.as_sum.symm
  intro d _
  rw [encode_monomial, map_smul, decode_Z, exponent_ofFn, smul_monomial, smul_eq_mul, mul_one]

theorem realize_encode (p : MvPolynomial (Fin s) K) :
    realize (encode s p) = MvPolynomial.rename Fin.val p := by
  rw [p.as_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [encode_monomial, map_smul, realize_Z, mon, smul_monomial, smul_eq_mul, mul_one,
    rename_monomial, mapDomain_ofFn]

theorem rename_decode {v : Space K} (hv : ∀ w ∈ v.support, w.length = s) :
    MvPolynomial.rename Fin.val (decode s v) = realize v := by
  rw [← realize_encode, encode_decode hv]

theorem decode_homogeneous {v : Space K} (hv : v.support ⊆ block n s) :
    (decode s v).IsHomogeneous n := by
  rw [← mem_homogeneousSubmodule, ← monomial_sum v, map_sum]
  apply Submodule.sum_mem
  intro w hw
  rw [map_smul, decode_Z]
  apply Submodule.smul_mem
  obtain ⟨hl,hs⟩ := mem_block.mp (hv hw)
  exact isHomogeneous_monomial _ ((exponent_degree hl).trans hs)

variable {A : WordBasis K}

theorem repr_block (h : Homogeneous A) {p : Space K} (hp : p.support ⊆ block n s) :
    (A.repr p).support ⊆ block n s := by
  intro v hv
  by_contra hv'
  apply (Finsupp.mem_support_iff.mp hv)
  rw [← monomial_sum p, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun w hw => by
    rw [map_smul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp
      (fun e => hv' (repr_supported h (hp hw) e)), smul_zero]

theorem expand_block (h : Homogeneous A) {p : Space K} (hp : p.support ⊆ block n s) :
    ∑ w ∈ block n s, A.coord w p • A w = p := by
  have he := A.linearCombination_repr p
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ (repr_block h hp) _ (by simp)] at he
  exact he

/-- The word vector indexed by v as an actual finite homogeneous polynomial. -/
noncomputable def finiteWord (h : Homogeneous A) (v : Index n s) :
    homogeneousSubmodule (Fin s) K n :=
  ⟨decode s (A v.val), decode_homogeneous (fun _ hv => h.same_block v.property hv)⟩

theorem encode_finiteWord (h : Homogeneous A) (v : Index n s) :
    encode s (finiteWord h v).val = A v.val :=
  encode_decode fun _ hw => (mem_block.mp (h.same_block v.property hw)).1

theorem finiteWord_independent (h : Homogeneous A) (n s : ℕ) :
    LinearIndependent K (fun v : Index n s => finiteWord h v) := by
  apply LinearIndependent.of_comp ((encode s).comp (homogeneousSubmodule (Fin s) K n).subtype)
  have he : ((encode s).comp (homogeneousSubmodule (Fin s) K n).subtype) ∘
      (fun v : Index n s => finiteWord h v) = A ∘ Subtype.val := by
    funext v
    exact encode_finiteWord h v
  rw [he]
  exact A.linearIndependent.comp _ Subtype.val_injective

theorem finiteWord_span (h : Homogeneous A) (n s : ℕ) :
    ⊤ ≤ Submodule.span K (Set.range (fun v : Index n s => finiteWord h v)) := by
  intro p _
  have he := expand_block h (encode_homogeneous (show p.val.IsHomogeneous n from p.property))
  rw [Finset.sum_subtype (p := fun w => w ∈ block n s) _ (fun _ => Iff.rfl)] at he
  have hs : ∑ v : Index n s, A.coord v.val (encode s p.val) • finiteWord h v = p := by
    apply Subtype.ext
    have hd := congrArg (decode s) he
    rw [map_sum, decode_encode] at hd
    simpa only [Submodule.coe_sum, SetLike.val_smul, map_smul, finiteWord] using hd
  rw [← hs]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨v,rfl⟩)

/-- The ASEP basis in s variables, including s=0. -/
noncomputable def finiteBasis (h : Homogeneous A) (n s : ℕ) :
    Basis (Index n s) K (homogeneousSubmodule (Fin s) K n) :=
  Basis.mk (finiteWord_independent h n s) (finiteWord_span h n s)

theorem finiteBasis_apply (h : Homogeneous A) (v : Index n s) :
    (finiteBasis h n s v).val = decode s (A v.val) := by
  rw [finiteBasis, Basis.mk_apply]
  rfl


end LeanSF.HKOYEPositivity.ASEP
