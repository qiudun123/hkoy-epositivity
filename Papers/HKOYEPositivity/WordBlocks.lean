module

public import Papers.HKOYEPositivity.WordOps
public import Papers.HKOYEPositivity.OrbitWords
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Finite homogeneous blocks of the ASEP basis

The columns of each transition matrix are the actual monomial coordinates
of the proposed word vectors. A specialization to the identity certifies
invertibility even for a block with no words. Glue these finite blocks
into a single basis of the direct sum over lengths and degrees.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open Module Matrix

/-- All words of length s and degree n. -/
def block (n s : ℕ) : Finset (List ℕ) :=
  ((wordBox n s).filter (fun w => w.sum = n)).toFinset

theorem mem_block {n s : ℕ} {w : List ℕ} :
    w ∈ block n s ↔ w.length = s ∧ w.sum = n := by
  rw [block, List.mem_toFinset, List.mem_filter, mem_wordBox, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩

abbrev Index (n s : ℕ) := ↥(block n s)

variable {K : Type*} [Field K] {n s : ℕ}

/-- Coefficients of the homogeneous word vectors in the monomial basis. -/
noncomputable def blockMatrix (F : List ℕ → Space K) (n s : ℕ) :
    Matrix (Index n s) (Index n s) K := Matrix.of fun i j => F j.val i.val

/-- Nonvanishing by specialization to the identity. Use a coefficient
ring where the specialization is defined on all matrix entries. -/
theorem block_det_ne_zero {R L : Type*} [CommRing R] [CommRing L] [Nontrivial L]
    (F : List ℕ → Space K) (f : R →+* K) (g : R →+* L) (hf : Function.Injective f)
    (M : Matrix (Index n s) (Index n s) R)
    (hM : f.mapMatrix M = blockMatrix F n s) (hg : g.mapMatrix M = 1) :
    (blockMatrix F n s).det ≠ 0 := by
  rw [← hM, ← f.map_det]
  intro h
  have hz : M.det = 0 := hf (h.trans (map_zero f).symm)
  have he := g.map_det M
  rw [hz, map_zero, hg, Matrix.det_one] at he
  exact zero_ne_one he

/-- A word contributes only to monomials of the same length and degree. -/
def Homogeneous (F : List ℕ → Space K) : Prop :=
  ∀ w, ∀ v ∈ (F w).support, v.length = w.length ∧ v.sum = w.sum

variable {F : List ℕ → Space K}

theorem Homogeneous.same_block (h : Homogeneous F) {u v : List ℕ}
    (hu : u ∈ block n s) (hv : v ∈ (F u).support) : v ∈ block n s := by
  rw [mem_block] at hu ⊢
  exact ⟨(h _ _ hv).1.trans hu.1, (h _ _ hv).2.trans hu.2⟩

theorem Homogeneous.coeff_zero (h : Homogeneous F) {u v : List ℕ}
    (hu : u ∉ block n s) (hv : v ∈ block n s) : F u v = 0 := by
  by_contra he
  obtain ⟨hl,hs⟩ := h u v (Finsupp.mem_support_iff.mpr he)
  rw [mem_block] at hv
  exact hu (mem_block.mpr ⟨hl.symm.trans hv.1, hs.symm.trans hv.2⟩)

theorem Homogeneous.block_apply (h : Homogeneous F) (c : Space K) (i : Index n s) :
    Finsupp.linearCombination K F c i.val =
      (blockMatrix F n s *ᵥ fun j => c j.val) i := by
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset c (Finset.subset_union_left (s₂ := block n s))
      _ (by simp), Finsupp.finsetSum_apply]
  have hs : block n s ⊆ c.support ∪ block n s := Finset.subset_union_right
  rw [← Finset.sum_subset hs
    (f := fun j => (c j • F j) i.val) (fun j _ hj => by
      rw [Finsupp.smul_apply, h.coeff_zero hj i.property, smul_zero])]
  rw [Finset.sum_subtype (p := fun w => w ∈ block n s) _ (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl

theorem Homogeneous.injective (h : Homogeneous F)
    (hd : ∀ n s, (blockMatrix F n s).det ≠ 0) :
    Function.Injective (Finsupp.linearCombination K F) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  ext w
  let i : Index w.sum w.length := ⟨w, mem_block.mpr ⟨rfl,rfl⟩⟩
  have hi := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hd w.sum w.length)))
  have he : (fun j : Index w.sum w.length => c j.val) = 0 := by
    apply hi
    funext j
    rw [← h.block_apply c j, hc, Matrix.mulVec_zero]
    rfl
  exact congrFun he i

/-- The inverse matrix gives the expansion of a monomial in its own block. -/
theorem Homogeneous.expand (h : Homogeneous F) (hd : (blockMatrix F n s).det ≠ 0)
    (i : Index n s) :
    ∑ j : Index n s, (blockMatrix F n s)⁻¹ j i • F j.val = Z i.val := by
  ext w
  rw [Finsupp.finsetSum_apply, Z, Finsupp.single_apply]
  by_cases hw : w ∈ block n s
  · let k : Index n s := ⟨w,hw⟩
    have he := congrArg (fun M : Matrix (Index n s) (Index n s) K => M k i)
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd))
    simp only [Matrix.mul_apply, Matrix.one_apply] at he
    simp only [show i.val = w ↔ k = i from ⟨fun e => Subtype.ext e.symm,
      fun e => (congrArg Subtype.val e).symm⟩]
    rw [← he]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rfl
  · have hne : i.val ≠ w := fun e => hw (e ▸ i.property)
    rw [ite_eq_right hne]
    apply Finset.sum_eq_zero
    intro j _
    have hz : F j.val w = 0 := by
      by_contra hn
      exact hw (h.same_block j.property (Finsupp.mem_support_iff.mpr hn))
    rw [Finsupp.smul_apply, hz, smul_zero]

theorem Homogeneous.surjective (h : Homogeneous F)
    (hd : ∀ n s, (blockMatrix F n s).det ≠ 0) :
    Function.Surjective (Finsupp.linearCombination K F) := by
  let U := LinearMap.range (Finsupp.linearCombination K F)
  have hmem (w : List ℕ) : Z w ∈ U := by
    let i : Index w.sum w.length := ⟨w, mem_block.mpr ⟨rfl,rfl⟩⟩
    change Z i.val ∈ U
    rw [← h.expand (hd _ _) i]
    exact U.sum_mem fun j _ => U.smul_mem _ ⟨Z j.val, linear_Z _ _⟩
  intro v
  change v ∈ U
  rw [← monomial_sum v]
  exact U.sum_mem fun w _ => U.smul_mem _ (hmem w)

/-- Form the direct-sum basis from nonsingular homogeneous blocks. -/
noncomputable def wordBasis (F : List ℕ → Space K) (h : Homogeneous F)
    (hd : ∀ n s, (blockMatrix F n s).det ≠ 0) : WordBasis K :=
  Basis.ofRepr (LinearEquiv.ofBijective (Finsupp.linearCombination K F)
    ⟨h.injective hd, h.surjective hd⟩).symm

theorem wordBasis_apply (F : List ℕ → Space K) (h : Homogeneous F)
    (hd : ∀ n s, (blockMatrix F n s).det ≠ 0) (w : List ℕ) :
    wordBasis F h hd w = F w := by
  exact linear_Z F w

variable {A : WordBasis K}

/-- A word of fixed length can be recovered from polynomial coordinates. -/
theorem Homogeneous.recover_word (h : Homogeneous F) {w : List ℕ} (hw : w.length = s) :
    recover s (realize (F w)) = F w :=
  recover_realize fun _ hv => (h _ _ hv).1.trans hw

theorem coeff_zip (A : WordBasis K) {u v : List ℕ} (hl : u.length = v.length) :
    coeff A (u.zip v) = A.coord v (Z u) := by
  rw [coeff, List.map_fst_zip hl.le, List.map_snd_zip hl.ge]

/-- Equation (17) before forgetting the common word length. -/
theorem expand_vector (h : Homogeneous A) {w : List ℕ} (hw : w ∈ block n s) :
    Z w = ∑ v ∈ block n s, coeff A (w.zip v) • A v := by
  ext x
  rw [Finsupp.finsetSum_apply]
  by_cases hx : x ∈ block n s
  · have hm := h.block_apply (A.repr (Z w)) ⟨x,hx⟩
    rw [A.linearCombination_repr] at hm
    rw [Finset.sum_subtype (p := fun v => v ∈ block n s) _ (fun _ => Iff.rfl)]
    unfold Matrix.mulVec dotProduct at hm
    refine hm.trans (Finset.sum_congr rfl ?_)
    intro j _
    rw [coeff_zip _ ((mem_block.mp hw).1.trans (mem_block.mp j.property).1.symm),
      Finsupp.smul_apply, smul_eq_mul, mul_comm, Basis.coord_apply]
    rfl
  · have hne : w ≠ x := fun e => hx (e ▸ hw)
    rw [Z, Finsupp.single_apply, ite_eq_right hne]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hz : A j x = 0 := by
      by_contra hn
      exact hx (h.same_block hj (Finsupp.mem_support_iff.mpr hn))
    rw [Finsupp.smul_apply, hz, smul_zero]

theorem repr_supported (h : Homogeneous A) {w : List ℕ} (hw : w ∈ block n s) :
    (A.repr (Z w)).support ⊆ block n s := by
  intro v hv
  by_contra hv'
  apply (Finsupp.mem_support_iff.mp hv)
  rw [← Basis.coord_apply, expand_vector h hw, map_sum]
  exact Finset.sum_eq_zero fun u hu => by
    rw [map_smul, coord_self, ite_eq_right (show u ≠ v from fun e => hv' (e ▸ hu)), smul_zero]

/-- Equation (17), with the sum restricted to exactly the specified words. -/
theorem expand_monomial (h : Homogeneous A) {w : List ℕ} (hw : w ∈ block n s) :
    mon w = ∑ v ∈ block n s, coeff A (w.zip v) • realize (A v) := by
  rw [← realize_Z, expand_vector h hw, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

/-- Recover one specified coordinate of a homogeneous polynomial expansion. -/
theorem extract_coordinate (h : Homogeneous A) {v : List ℕ} (hv : v ∈ block n s)
    (c : List ℕ → K) :
    A.coord v (recover s (∑ u ∈ block n s, c u • realize (A u))) = c v := by
  rw [map_sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl (g := fun u => if v = u then c u else 0) ?_)
    (Finset.sum_ite_eq_of_mem _ _ _ hv)
  intro u hu
  rw [map_smul, h.recover_word (mem_block.mp hu).1, map_smul, coord_self]
  by_cases he : v = u
  · rw [he, ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul, mul_one]
  · rw [ite_eq_right he, ite_eq_right (Ne.symm he), smul_zero]

/-- Uniqueness of the inverse coefficients in equation (17). -/
theorem unique_expansion (h : Homogeneous A) {w : List ℕ} (hw : w ∈ block n s)
    (c : List ℕ → K)
    (he : mon w = ∑ u ∈ block n s, c u • realize (A u)) {v : List ℕ} (hv : v ∈ block n s) :
    c v = coeff A (w.zip v) := by
  rw [← extract_coordinate h hv c, ← he, recover_mon (mem_block.mp hw).1,
    coeff_zip A ((mem_block.mp hw).1.trans (mem_block.mp hv).1.symm)]


end LeanSF.HKOYEPositivity.ASEP
