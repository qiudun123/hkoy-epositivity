module

public import Papers.HKOYEPositivity.ASEPIdentity
public import Papers.HKOYEPositivity.QueueDisplays
public import Papers.HKOYEPositivity.MacdonaldSpecialization
import Mathlib.Tactic.Ring

/-! # Specialization of the actual queue transition matrix

A quotient is represented by polynomials with denominator nonzero
after setting q to one. Store the generic value and its specialization
as a pair. Projection to the generic value is injective, so the two
matrix calculations refer to the same rational entries.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP CoefficientField

/-- Regular specialization of a rational function along q = 1. -/
def AtOne (a b : RationalFunction) : Prop :=
  ∃ P D : ParameterPolynomial, evalParameters 1 t D ≠ 0 ∧
    a * evalParameters q t D = evalParameters q t P ∧
    b * evalParameters 1 t D = evalParameters 1 t P

variable {a b c d : RationalFunction}

theorem AtOne.polynomial (P : ParameterPolynomial) :
    AtOne (evalParameters q t P) (evalParameters 1 t P) :=
  ⟨P,1,by simp,by simp,by simp⟩

theorem AtOne.zero : AtOne 0 0 := by simpa using AtOne.polynomial 0

theorem AtOne.one : AtOne 1 1 := by simpa using AtOne.polynomial 1

theorem AtOne.parameter_q : AtOne q 1 := by
  simpa only [evalParameters_X, Matrix.cons_val_zero, Matrix.cons_val_one] using
    AtOne.polynomial (MvPolynomial.X 0)

theorem AtOne.parameter_t : AtOne t t := by
  simpa only [evalParameters_X, Matrix.cons_val_zero, Matrix.cons_val_one] using
    AtOne.polynomial (MvPolynomial.X 1)

theorem AtOne.add (h : AtOne a b) (g : AtOne c d) : AtOne (a+c) (b+d) := by
  obtain ⟨P,D,hD,ha,hb⟩ := h
  obtain ⟨U,V,hV,hc,hd⟩ := g
  refine ⟨P*V + U*D,D*V,by rw [map_mul]; exact mul_ne_zero hD hV,?_,?_⟩
  · rw [map_mul,map_add,map_mul,map_mul,← ha,← hc]
    ring
  · rw [map_mul,map_add,map_mul,map_mul,← hb,← hd]
    ring

theorem AtOne.mul (h : AtOne a b) (g : AtOne c d) : AtOne (a*c) (b*d) := by
  obtain ⟨P,D,hD,ha,hb⟩ := h
  obtain ⟨U,V,hV,hc,hd⟩ := g
  refine ⟨P*U,D*V,by rw [map_mul]; exact mul_ne_zero hD hV,?_,?_⟩
  · rw [map_mul,map_mul,← ha,← hc]
    ring
  · rw [map_mul,map_mul,← hb,← hd]
    ring

theorem AtOne.neg (h : AtOne a b) : AtOne (-a) (-b) := by
  obtain ⟨P,D,hD,ha,hb⟩ := h
  exact ⟨-P,D,hD,by rw [map_neg,neg_mul,ha],by rw [map_neg,neg_mul,hb]⟩

theorem AtOne.sub (h : AtOne a b) (g : AtOne c d) : AtOne (a-c) (b-d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add g.neg

theorem AtOne.pow (h : AtOne a b) (n : ℕ) : AtOne (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact AtOne.one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem AtOne.zero_right (h : AtOne 0 b) : b = 0 := by
  obtain ⟨P,D,hD,ha,hb⟩ := h
  have hP : P = 0 := by
    apply polynomialEmbedding_injective
    rw [← evalParameters_independent,← ha,zero_mul,map_zero]
  rw [hP,map_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_right hD

theorem AtOne.inv (h : AtOne a b) (hb : b ≠ 0) : AtOne a⁻¹ b⁻¹ := by
  have ha : a ≠ 0 := by rintro rfl; exact hb h.zero_right
  obtain ⟨P,D,hD,hu,hv⟩ := h
  exact ⟨D,P,by rw [← hv]; exact mul_ne_zero hb hD,
    by rw [← hu,inv_mul_cancel_left₀ ha],by rw [← hv,inv_mul_cancel_left₀ hb]⟩

theorem wt_specializes {r : ℕ} (hr : 0 < r) (e : Link) :
    AtOne (wt q (t^r) e) (wt 1 (t^r) e) := by
  have ht := AtOne.parameter_t.pow r
  have hx := AtOne.parameter_q
  have hd := (AtOne.one.sub (ht.mul (hx.pow e.1))).inv (one_admissible.2 r hr e.1)
  rw [wt,wt,div_eq_mul_inv,div_eq_mul_inv]
  refine (((AtOne.one.sub hx).mul (hx.pow e.2.1)).mul hd).mul ?_
  split
  · exact ht
  · exact AtOne.one

theorem weight_specializes {r : ℕ} (hr : 0 < r) (H : History) :
    AtOne (weight q (t^r) H) (weight 1 (t^r) H) := by
  induction H with
  | nil => exact AtOne.one
  | cons e H ih => exact (wt_specializes hr e).mul ih

theorem rowProduct_specializes (m : ℕ) (H : Matches) :
    AtOne (rowProduct q t m H) (rowProduct 1 t m H) := by
  induction m generalizing H with
  | zero => exact AtOne.one
  | succ m ih =>
    cases H with
    | nil => exact AtOne.one
    | cons h H => exact (weight_specializes (Nat.succ_pos m) h).mul (ih H)

theorem displayWeight_specializes (v : List ℕ) (D : Display) :
    AtOne (displayWeight q t v D) (displayWeight 1 t v D) := by
  induction D generalizing v with
  | nil => exact AtOne.one
  | cons p D ih => exact (rowProduct_specializes (v.sum-1) p.2).mul (ih p.1)

/-- Every monomial coefficient admits a representative regular at q = 1. -/
theorem queues_specialize (v w : List ℕ) : AtOne (queues q t v w) (queues 1 t v w) := by
  rw [queues_catalog independent_admissible,queues_catalog one_admissible]
  induction catalog v with
  | nil => exact AtOne.zero
  | cons D L ih =>
    simp only [List.map_cons,List.sum_cons,Finsupp.add_apply,displayVector,Finsupp.smul_apply,
      smul_eq_mul,Z,Finsupp.single_apply]
    apply AtOne.add _ ih
    apply (displayWeight_specializes v D).mul
    split
    · exact AtOne.one
    · exact AtOne.zero

/-- The graph of evaluation on the regular entries. -/
def queueScalars : Subring (RationalFunction × RationalFunction) where
  carrier := {p | AtOne p.1 p.2}
  zero_mem' := AtOne.zero
  one_mem' := AtOne.one
  add_mem' := fun h g => AtOne.add h g
  neg_mem' := fun h => AtOne.neg h
  mul_mem' := fun h g => AtOne.mul h g

noncomputable def genericScalar : queueScalars →+* RationalFunction :=
  (RingHom.fst _ _).comp queueScalars.subtype

noncomputable def atOneScalar : queueScalars →+* RationalFunction :=
  (RingHom.snd _ _).comp queueScalars.subtype

theorem genericScalar_injective : Function.Injective genericScalar := by
  intro x y h
  apply Subtype.ext
  refine Prod.ext h (sub_eq_zero.mp ?_)
  have he : x.val.1 = y.val.1 := h
  have hs := AtOne.sub (show AtOne _ _ from x.property) (show AtOne _ _ from y.property)
  rw [he,sub_self] at hs
  exact hs.zero_right

noncomputable def regularMatrix (n s : ℕ) : Matrix (Index n s) (Index n s) queueScalars :=
  Matrix.of fun i j => ⟨(queues q t j.val i.val,queues 1 t j.val i.val),
    queues_specialize j.val i.val⟩

theorem regularMatrix_generic (n s : ℕ) :
    genericScalar.mapMatrix (regularMatrix n s) = blockMatrix (queues q t) n s := rfl

theorem regularMatrix_atOne (n s : ℕ) :
    atOneScalar.mapMatrix (regularMatrix n s) = 1 := by
  ext i j
  change queues 1 t j.val i.val = _
  simp only [queue_monomial,Z,Finsupp.single_apply,Matrix.one_apply,← Subtype.ext_iff,
    eq_comm (a := j) (b := i)]

/-- Nonvanishing by specialization, including an empty homogeneous block. -/
theorem queues_det_ne_zero (n s : ℕ) : (blockMatrix (queues q t) n s).det ≠ 0 :=
  block_det_ne_zero _ _ _ genericScalar_injective _ (regularMatrix_generic n s)
    (regularMatrix_atOne n s)


end LeanSF.HKOYEPositivity.MLQ
