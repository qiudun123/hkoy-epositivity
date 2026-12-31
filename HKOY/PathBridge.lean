module

public import HKOY.ChallengeDefs
public import Papers.HKOYEPositivity.Marked
public import Papers.HKOYEPositivity.JackTerm
public import Papers.HKOYEPositivity.PathBridge

/-! # Comparison of relational paths with the finite enumeration

Compare elementary simplifications and each step before passing to the
successful records. This identifies both sets, proves finiteness and
preserves every product and every weight of a marked path.
-/

@[expose] public section

namespace HKOY.Bridge

open Challenge LeanSF.HKOYEPositivity
open scoped Classical

variable {n : ℕ}

theorem simplify_iff (u v : ℕ × TwoRows) : Simplify u v ↔ Simplifies u v := by
  obtain ⟨m,W⟩ := u
  obtain ⟨r,V⟩ := v
  simp only [Simplify,Simplifies,Prod.mk.injEq,lowerColumns]
  constructor
  · rintro (⟨L,R,hW,hr,hV⟩ | ⟨hne,hp,hr,hV⟩)
    · exact Or.inl ⟨hr.symm,L,R,hW,hV⟩
    · exact Or.inr ⟨hr,hne,hp,hV⟩
  · rintro (⟨hr,L,R,hW,hV⟩ | ⟨hr,hne,hp,hV⟩)
    · exact Or.inl ⟨L,R,hW,hr.symm,hV⟩
    · exact Or.inr ⟨hne,hp,hr,hV⟩

theorem reduction_iff (m r : ℕ) (W V : TwoRows) :
    Relation.ReflTransGen Simplify (m,W) (r,V) ↔ Reduces m W r V := by
  rw [show Simplify = Simplifies from funext fun a => funext fun b =>
    propext (simplify_iff a b)]
  rfl

/-- Preserve all three stretches outside the two distinguished columns. -/
def readStep (e : Exit) : Step :=
  ⟨e.row,e.A,e.B,e.C,e.wrap,e.h,e.target,e.x⟩

def writeStep (e : Step) : Exit :=
  ⟨e.removed,e.height,e.leftward,e.leftBlock,e.middle,e.rightBlock,e.target,e.amount⟩

theorem start_eq (e : Exit) : (readStep e).start = e.src := by
  cases h : e.wrap <;> simp [readStep,Step.start,Exit.src,h]

theorem finish_eq (e : Exit) : (readStep e).finish = e.dest := by
  cases h : e.wrap <;> simp [readStep,Step.finish,Exit.dest,h]

theorem beforeMoving_eq (e : Exit) : (readStep e).beforeMoving = e.left := by
  cases h : e.wrap <;> simp [readStep,Step.beforeMoving,Exit.left,h]

theorem allowed_iff (e : Exit) : (readStep e).Allowed ↔ e.Valid := by
  rw [Step.Allowed,start_eq,beforeMoving_eq]
  simp only [Exit.Valid,Live,readStep]
  apply and_congr_right'
  apply and_congr_right'
  apply and_congr_right'
  omega

theorem letter_eq (e : Exit) : (readStep e).letter = e.label := rfl

theorem beta_eq (e : Exit) : (readStep e).beta = e.beta := rfl

theorem epsilon_eq (e : Exit) : (readStep e).epsilon = e.epsilon := by
  rw [Step.epsilon,letter_eq,start_eq,beforeMoving_eq,Exit.src_length,Exit.label]
  cases h : e.wrap <;> simp [Exit.index,Exit.skipped,Exit.left,h,Exit.epsilon] <;> omega

theorem stepCell_eq {e : Exit} (h : e.Valid) : (readStep e).cell = e.cell := by
  rw [Step.cell,Step.d,start_eq,Exit.cell,Exit.arm_count h]
  rfl

theorem succeeds_iff (m : ℕ) (W : TwoRows) (es : List Exit) :
    Succeeds m W (es.map readStep) ↔ Trace true m W es := by
  induction es generalizing W m with
  | nil => simp only [List.map_nil,Succeeds,Trace,reduction_iff,forall_const]
  | cons e es ih =>
    rw [List.map_cons,Succeeds,allowed_iff,start_eq,finish_eq,reduction_iff,ih,Trace]
    exact and_left_comm

theorem orbit_iff (ν : Nat.Partition n) (s : ℕ) (γ : List ℕ) :
    IsOrbitWord ν s γ ↔ γ ∈ orbitWords s ν := by
  rw [IsOrbitWord,mem_orbitWords]
  refine ⟨fun h => ⟨h.1,?_,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have he : ((γ : Multiset ℕ).filter (· ≠ 0)).sum = γ.sum := by
    clear h
    induction γ with
    | nil => rfl
    | cons a γ ih => by_cases ha : a = 0 <;> simpa [ha] using ih
  rw [← he,h.2,ν.parts_sum]

theorem firstArray_eq (D : YoungDiagram) {γ : List ℕ} (h : γ.length = D.rowLen 0) :
    firstArray D γ = initialColumns D (wordRow γ) := by
  apply List.ext_getElem
  · simp [firstArray,initialColumns,h]
  · intro i hi hj
    have hl : i < γ.length := by simp [firstArray,h] at hi; omega
    simp [firstArray,initialColumns,wordRow,List.getElem?_eq_getElem hl]

noncomputable abbrev Recorded (μ ν : Nat.Partition n) :=
  let _ : DecidableEq (List ℕ) := fun a b => Classical.propDecidable (a = b)
  let D := YoungDiagram.ofPartition μ
  ↥(orbitPaths D wordRow (orbitWords (D.rowLen 0) ν)).toFinset

def readRecord (p : List ℕ × List Exit) : List ℕ × List Step :=
  (p.1,p.2.map readStep)

def recordEquiv : (List ℕ × List Exit) ≃ (List ℕ × List Step) where
  toFun := readRecord
  invFun p := (p.1,p.2.map writeStep)
  left_inv p := by
    simp only [readRecord,List.map_map,show writeStep ∘ readStep = id by rfl,List.map_id]
  right_inv p := by
    simp only [readRecord,List.map_map,show readStep ∘ writeStep = id by rfl,List.map_id]

/-- Recording all blocks and targets introduces no copies or extra paths. -/
noncomputable def pathEquiv (μ ν : Nat.Partition n) : Recorded μ ν ≃ Successful μ ν := by
  let _ : DecidableEq (List ℕ) := fun a b => Classical.propDecidable (a = b)
  refine recordEquiv.subtypeEquiv ?_
  rintro ⟨γ,es⟩
  let D := YoungDiagram.ofPartition μ
  change (γ,es) ∈ (orbitPaths D wordRow (orbitWords (D.rowLen 0) ν)).toFinset ↔
    IsOrbitWord ν (D.rowLen 0) γ ∧ Succeeds 0 (firstArray D γ) (es.map readStep)
  rw [List.mem_toFinset,mem_orbitPaths,orbit_iff,succeeds_iff]
  apply and_congr_right
  intro h
  rw [firstArray_eq D (mem_orbitWords.mp h).1]
  rfl

theorem successful_finite (μ ν : Nat.Partition n) : Finite (Successful μ ν) :=
  (pathEquiv μ ν).finite_iff.mp inferInstance

theorem recorded_trace (μ ν : Nat.Partition n) (p : Recorded μ ν) :
    Path (initialColumns (YoungDiagram.ofPartition μ) (wordRow p.val.1)) p.val.2 := by
  let _ : DecidableEq (List ℕ) := fun a b => Classical.propDecidable (a = b)
  exact (mem_orbitPaths.mp (List.mem_toFinset.mp p.property)).2

theorem usedCells_eq {D : YoungDiagram} {γ : ℕ → ℕ} {es : List Exit}
    (h : Path (initialColumns D γ) es) :
    (es.map readStep).map Step.cell = es.map Exit.cell := by
  rw [List.map_map]
  exact List.map_congr_left fun e he =>
    stepCell_eq (Trace.valid_profile h (initialColumns_profile D γ) e he).1

theorem untouched_eq {D : YoungDiagram} {γ : ℕ → ℕ} {es : List Exit}
    (h : Path (initialColumns D γ) es) :
    untouched D (es.map readStep) = unused D es := by
  rw [untouched,usedCells_eq h]
  ext u
  simp [unused,used]

theorem cellHeight_eq {D : YoungDiagram} {γ : ℕ → ℕ} {es : List Exit}
    (h : Path (initialColumns D γ) es) (e : Exit) (he : e ∈ es) :
    pathHeight D (readStep e).cell = e.h := by
  obtain ⟨hv,hs⟩ := Trace.valid_profile h (initialColumns_profile D γ) e he
  rw [stepCell_eq hv]
  exact (Exit.cell_spec hv hs).2.1

theorem stepPower_eq {D : YoungDiagram} {γ : ℕ → ℕ} {es : List Exit}
    (h : Path (initialColumns D γ) es) (k : ℕ) (e : Exit) (he : e ∈ es) :
    stepPower D k (readStep e) = exitExponent k e := by
  rw [stepPower,beta_eq,epsilon_eq,cellHeight_eq h e he]
  rfl

/-- Rewrite a sum over successful records as the entire enumeration,
retaining multiplicities by proving the latter list has no duplicates. -/
theorem successful_sum {M : Type*} [AddCommMonoid M] (μ ν : Nat.Partition n)
    (f : Successful μ ν → M) (g : List ℕ × List Exit → M)
    (he : ∀ p : Recorded μ ν, f (pathEquiv μ ν p) = g p.val) :
    let D := YoungDiagram.ofPartition μ
    (∑ᶠ p : Successful μ ν, f p) =
      ((orbitPaths D wordRow (orbitWords (D.rowLen 0) ν)).map g).sum := by
  let _ : DecidableEq (List ℕ) := fun a b => Classical.propDecidable (a = b)
  let D := YoungDiagram.ofPartition μ
  let : Fintype (Successful μ ν) := Fintype.ofEquiv _ (pathEquiv μ ν)
  rw [finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv (pathEquiv μ ν) (fun p => g p.val) f
    (fun p => (he p).symm)).symm.trans ?_
  rw [Finset.sum_coe_sort,List.sum_toFinset g (orbitPaths_nodup D wordRow
    (orbitWords_nodup _ ν))]

theorem independentProduct_eq {D : YoungDiagram} {γ : ℕ → ℕ} {es : List Exit}
    (h : Path (initialColumns D γ) es) {K : Type*} [CommRing K] (x y : K) :
    independentProduct D x y (es.map readStep) = pathTerm x y D es := by
  rw [independentProduct,untouched_eq h,pathTerm,List.map_map]
  refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left ?_))
  intro e he
  rw [Function.comp_apply,beta_eq,epsilon_eq,cellHeight_eq h e he]
  rfl

theorem positiveProduct_eq {D : YoungDiagram} {γ : ℕ → ℕ} {es : List Exit}
    (h : Path (initialColumns D γ) es) (k : ℕ) {K : Type*} [CommSemiring K] (x : K) :
    positiveProduct D k x (es.map readStep) = positivePathTerm x k D es := by
  rw [positiveProduct,untouched_eq h,positivePathTerm,List.map_map]
  refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left ?_))
  intro e he
  exact congrArg (x ^ ·) (stepPower_eq h k e he)

theorem pathSumIndependent_eq (μ ν : Nat.Partition n) {K : Type*} [CommRing K] (x y : K) :
    let D := YoungDiagram.ofPartition μ
    pathSumIndependent μ ν x y = pathSum x y D wordRow (orbitWords (D.rowLen 0) ν) := by
  unfold pathSumIndependent pathSum
  apply successful_sum
  intro p
  exact independentProduct_eq (recorded_trace μ ν p) x y

theorem pathSumPositive_eq (μ ν : Nat.Partition n) (k : ℕ) {K : Type*} [CommSemiring K] (x : K) :
    let D := YoungDiagram.ofPartition μ
    pathSumPositive μ ν k x = positivePathSum x k D wordRow (orbitWords (D.rowLen 0) ν) := by
  unfold pathSumPositive positivePathSum
  apply successful_sum
  intro p
  exact positiveProduct_eq (recorded_trace μ ν p) k x

theorem pathSumJack_eq (μ ν : Nat.Partition n) {K : Type*} [CommRing K] (a : K) :
    let D := YoungDiagram.ofPartition μ
    pathSumJack μ ν a = jackPathSum a D wordRow (orbitWords (D.rowLen 0) ν) := by
  unfold pathSumJack jackPathSum
  apply successful_sum
  intro p
  let D := YoungDiagram.ofPartition μ
  change (-a)^(p.val.2.map readStep).length *
    (∏ u ∈ untouched D (p.val.2.map readStep),
      (a * (pathArm D u : K) + (pathHeight D u : K))) = jackPathTerm a D p.val.2
  rw [List.length_map,untouched_eq (recorded_trace μ ν p)]
  rfl

theorem pathSumSigned_eq (μ ν : Nat.Partition n) (k : ℕ) (K : Type*) [CommRing K] :
    let D := YoungDiagram.ofPartition μ
    pathSumSigned μ ν k K =
      ((orbitPaths D wordRow (orbitWords (D.rowLen 0) ν)).map fun p =>
        ∏ u ∈ unused D p.2, ((k : K) * cellHeight D u - (cellArm D u : K))).sum := by
  unfold pathSumSigned
  apply successful_sum
  intro p
  let D := YoungDiagram.ofPartition μ
  change (∏ u ∈ untouched D (p.val.2.map readStep),
    ((k : K) * pathHeight D u - (pathArm D u : K))) =
      ∏ u ∈ unused D p.val.2, ((k : K) * cellHeight D u - (cellArm D u : K))
  rw [untouched_eq (recorded_trace μ ν p)]
  rfl

/-- A change of cell set by equality retains the sum of all labels. -/
def relabel (D : YoungDiagram) (k : ℕ) {U V : Finset (ℕ × ℕ)} (h : U = V) :
    Labels D k U ≃ Labels D k V := by
  subst V
  exact Equiv.refl _

theorem relabel_sum (D : YoungDiagram) (k : ℕ) {U V : Finset (ℕ × ℕ)} (h : U = V)
    (c : Labels D k U) : (∑ u, (relabel D k h c).val u) = ∑ u, c.val u := by
  subst V
  rfl

noncomputable def markEquiv (μ ν : Nat.Partition n) (k : ℕ) (p : Recorded μ ν) :
    let D := YoungDiagram.ofPartition μ
    Marks D k p.val.2 ≃ Labels D k (untouched D (pathEquiv μ ν p).val.2) :=
  (marksEquiv (YoungDiagram.ofPartition μ) k p.val.2).trans
    (relabel _ _ (untouched_eq (recorded_trace μ ν p)).symm)

noncomputable def markedEquiv (μ ν : Nat.Partition n) (k : ℕ) :
    let D := YoungDiagram.ofPartition μ
    MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν) ≃ Marked μ ν k :=
  @Equiv.sigmaCongr (Recorded μ ν) (Successful μ ν)
    (fun p => Marks (YoungDiagram.ofPartition μ) k p.val.2)
    (fun p => Labels (YoungDiagram.ofPartition μ) k (untouched (YoungDiagram.ofPartition μ) p.val.2))
    (pathEquiv μ ν) (markEquiv μ ν k)

theorem marked_finite (μ ν : Nat.Partition n) (k : ℕ) : Finite (Marked μ ν k) :=
  (markedEquiv μ ν k).finite_iff.mp inferInstance

theorem markedWeight_eq (μ ν : Nat.Partition n) (k : ℕ)
    (p : Recorded μ ν) (c : Marks (YoungDiagram.ofPartition μ) k p.val.2) :
    markedWeight (markedEquiv μ ν k ⟨p,c⟩) = markWeight c := by
  let D := YoungDiagram.ofPartition μ
  change ((p.val.2.map readStep).map (stepPower D k)).sum +
    (∑ u, (markEquiv μ ν k p c).val u) = _
  rw [markWeight]
  congr 1
  · rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left
      (fun e he => stepPower_eq (recorded_trace μ ν p) k e he))
  · exact relabel_sum D k (untouched_eq (recorded_trace μ ν p)).symm
      (marksEquiv D k p.val.2 c)

theorem markedCount_eq (μ ν : Nat.Partition n) (k j : ℕ) :
    let D := YoungDiagram.ofPartition μ
    markedCount μ ν k j =
      Fintype.card {p : MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν) // markWeight p.2 = j} := by
  dsimp only
  rw [markedCount, ← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_congr
  refine (markedEquiv μ ν k).subtypeEquiv ?_
  rintro ⟨p,c⟩
  rw [markedWeight_eq]

theorem markedTotal_eq (μ ν : Nat.Partition n) (k : ℕ) :
    let D := YoungDiagram.ofPartition μ
    markedTotal μ ν k = Fintype.card (MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν)) := by
  dsimp only
  rw [markedTotal, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (markedEquiv μ ν k).symm

/-- The original pair of a top word and a list of letters suffices
to recover the path, including all displayed contexts. -/
theorem successful_ext {μ ν : Nat.Partition n} (p r : Successful μ ν)
    (hw : p.val.1 = r.val.1) (he : p.val.2.map Step.letter = r.val.2.map Step.letter) :
    p = r := by
  obtain ⟨a,rfl⟩ := (pathEquiv μ ν).surjective p
  obtain ⟨b,rfl⟩ := (pathEquiv μ ν).surjective r
  change a.val.1 = b.val.1 at hw
  change (a.val.2.map readStep).map Step.letter = (b.val.2.map readStep).map Step.letter at he
  simp only [List.map_map,Function.comp_def,letter_eq] at he
  have ha := recorded_trace μ ν a
  rw [hw] at ha
  have hs := Trace.eq_of_labels ha (recorded_trace μ ν b) he
  exact congrArg (pathEquiv μ ν) (Subtype.ext (Prod.ext hw hs))

theorem successful_cells {μ ν : Nat.Partition n} (p : Successful μ ν) :
    let D := YoungDiagram.ofPartition μ
    (p.val.2.map Step.cell).Nodup ∧ p.val.2.length ≤ n ∧
    ∀ e ∈ p.val.2, e.cell ∈ D ∧ pathHeight D e.cell = e.height ∧
      pathArm D e.cell = e.d ∧ e.beta ≤ e.d := by
  obtain ⟨a,rfl⟩ := (pathEquiv μ ν).surjective p
  let D := YoungDiagram.ofPartition μ
  have h := recorded_trace μ ν a
  have hs := initialColumns_profile D (wordRow a.val.1)
  change ((a.val.2.map readStep).map Step.cell).Nodup ∧ (a.val.2.map readStep).length ≤ n ∧
    ∀ e ∈ a.val.2.map readStep, _
  rw [usedCells_eq h,List.length_map]
  refine ⟨Trace.nodup h, ?_, ?_⟩
  · simpa only [D,YoungDiagram.card_ofPartition] using Trace.length_le h hs
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  obtain ⟨hv,hs'⟩ := Trace.valid_profile h hs f hf
  obtain ⟨hm,hl,hd⟩ := Exit.cell_spec hv hs'
  have hd' : (readStep f).d = f.arm := by rw [Step.d,start_eq,Exit.arm_count hv]; rfl
  rw [stepCell_eq hv,hd',beta_eq]
  exact ⟨hm,hl,hd,Exit.beta_le_arm hv⟩

/-- Even with no steps, the path type is inhabited for the conjugate
partition. This includes the empty diagram. -/
theorem successful_diagonal (μ : Nat.Partition n) :
    ∃ p : Successful μ μ.conjugate, p.val.2 = [] := by
  have h := (mem_pairPaths_nil (μ := μ) (ν := μ.conjugate)
    (w := partitionRows μ.conjugate)).mpr ⟨rfl,rfl⟩
  let _ : DecidableEq (List ℕ) := fun a b => Classical.propDecidable (a = b)
  let p : Recorded μ μ.conjugate :=
    ⟨(partitionRows μ.conjugate,[]), List.mem_toFinset.mpr h⟩
  exact ⟨pathEquiv μ μ.conjugate p,rfl⟩

/-- The coefficient test can be carried out entirely with the independent
path and mark types, before any sorting or specialization. -/
theorem markedCount_coefficient (μ ν : Nat.Partition n) (k j : ℕ) :
    (pathSumPositive μ ν k (Polynomial.X : Polynomial ℕ)).coeff j = markedCount μ ν k j := by
  rw [pathSumPositive_eq,markedCount_eq]
  exact marked_coeff _ _ _ (orbitWords_nodup _ _) _

theorem markedTotal_at_one (μ ν : Nat.Partition n) (k : ℕ) :
    pathSumPositive μ ν k (1 : ℕ) = markedTotal μ ν k := by
  rw [pathSumPositive_eq,markedTotal_eq]
  exact marked_total _ _ _ (orbitWords_nodup _ _)

end HKOY.Bridge
