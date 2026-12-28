module
public import SKUpper.Marked.NativeMoveSchedule
public import SKUpper.Marked.ScheduledRecords

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory FourPapersCommon
open scoped Classical

namespace SKUpper.Marked.NativeSchedule

open SKUpper.Route (AddressSlot MoveSlot ScheduledRowCell ScheduledMoveRows)

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

structure RowIndex {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) where
  left : MoveSlot F.ref.vertices k
  first : Patterns D F left
  right : MoveSlot (cellOf choices first).output.ref.vertices (cellOf choices first).template.arity
  second : Patterns D (cellOf choices first).output right

def RowIndex.equivSigma {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) : RowIndex choices F ≃
      (Σ l : MoveSlot F.ref.vertices k, Σ c : Patterns D F l,
        Σ r : MoveSlot (cellOf choices c).output.ref.vertices (cellOf choices c).template.arity,
          Patterns D (cellOf choices c).output r) where
  toFun J := ⟨J.left, J.first, J.right, J.second⟩
  invFun J := ⟨J.1, J.2.1, J.2.2.1, J.2.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) : Finite (RowIndex choices F) :=
  Finite.of_injective _ (RowIndex.equivSigma choices F).injective

theorem canonical_eq_usage {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) :
    s.canonical w = (if s.usage.1 then w.1 else 0, if s.usage.2 then w.2 else 0) := by
  cases s with
  | oldPair _ => rfl
  | oldFresh _ a | same a | branch a => cases a <;> rfl
  | separate a b => cases a <;> cases b <;> rfl

theorem measurable_canonical {v k : ℕ} (s : MoveSlot v k) : Measurable s.canonical := by
  have h : s.canonical = fun w =>
      (if s.usage.1 then w.1 else 0, if s.usage.2 then w.2 else 0) := funext (canonical_eq_usage s)
  rw [h]
  generalize s.usage = u
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    exact Measurable.prodMk (by first | exact measurable_fst | exact measurable_const)
      (by first | exact measurable_snd | exact measurable_const)

namespace RowIndex

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)

abbrev firstCell := cellOf choices J.first
abbrev secondCell := cellOf choices J.second
abbrev firstFiber := PatternFiber J.first
abbrev secondFiber := PatternFiber J.second

def coefficient (p : J.secondFiber) : ℝ :=
  (J.left.sample p.val.1.val.2).coefficient D (F.history p.val.1.val.1).skeleton *
    (J.right.sample p.val.2).coefficient D (J.firstCell.output.history p.val.1).skeleton

theorem measurable_coefficient : Measurable J.coefficient :=
  (J.left.measurable_coefficient D F
    measurable_subtype_coe.fst.subtype_coe.fst measurable_subtype_coe.fst.subtype_coe.snd).mul
    (J.right.measurable_coefficient D J.firstCell.output measurable_subtype_coe.fst measurable_subtype_coe.snd)

def support : Set J.secondFiber :=
  {p | J.left.canonical p.val.1.val.2 = p.val.1.val.2 ∧ J.right.canonical p.val.2 = p.val.2 ∧
    J.coefficient p ≠ 0}

theorem measurableSet_support : MeasurableSet J.support :=
  (measurableSet_eq_fun ((measurable_canonical J.left).comp measurable_subtype_coe.fst.subtype_coe.snd)
    measurable_subtype_coe.fst.subtype_coe.snd).inter
    ((measurableSet_eq_fun ((measurable_canonical J.right).comp measurable_subtype_coe.snd)
      measurable_subtype_coe.snd).inter (measurableSet_eq_fun J.measurable_coefficient measurable_const).compl)

def flatten (p : J.secondFiber) : (I × (ℝ × ℝ)) × (ℝ × ℝ) := (p.val.1.val, p.val.2)

theorem measurableEmbedding_flatten : MeasurableEmbedding J.flatten := by
  have h₁ : MeasurableSet {p | J.left.pattern D F p = J.first.val} :=
    measurableSet_eq_fun (J.left.measurable_pattern D F) measurable_const
  have h₂ : MeasurableSet {p | J.right.pattern D J.firstCell.output p = J.second.val} :=
    measurableSet_eq_fun (J.right.measurable_pattern D J.firstCell.output) measurable_const
  exact ((MeasurableEmbedding.subtype_coe h₁).prodMap MeasurableEmbedding.id).comp
    (MeasurableEmbedding.subtype_coe h₂)

def occupied : Set ((I × (ℝ × ℝ)) × (ℝ × ℝ)) := J.flatten '' J.support

theorem measurableSet_occupied : MeasurableSet J.occupied :=
  J.measurableEmbedding_flatten.measurableSet_image.mpr J.measurableSet_support

def lift (z : J.occupied) : J.secondFiber := z.property.choose

theorem flatten_lift (z : J.occupied) : J.flatten (J.lift z) = z.val := z.property.choose_spec.2

theorem lift_support (z : J.occupied) : J.lift z ∈ J.support := z.property.choose_spec.1

theorem measurable_lift : Measurable J.lift := by
  apply J.measurableEmbedding_flatten.measurable_comp_iff.mp
  rw [show J.flatten ∘ J.lift = Subtype.val from funext J.flatten_lift]
  exact measurable_subtype_coe

def defaultSlot {v k : ℕ} (u : Bool × Bool) : MoveSlot v k :=
  .separate (if u.1 then .free 0 else .structural 0) (if u.2 then .free 0 else .structural 0)

theorem defaultSlot_usage {v k : ℕ} (u : Bool × Bool) : (defaultSlot (v := v) (k := k) u).usage = u := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def transferSlot {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H} (e : A = B)
    (s : MoveSlot B.after.vertices B.arity) : MoveSlot A.after.vertices A.arity := e.symm ▸ s

theorem transferSlot_usage {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H} (e : A = B)
    (s : MoveSlot B.after.vertices B.arity) : (transferSlot e s).usage = s.usage := by
  cases e
  rfl

theorem transferSlot_coefficient {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H} (e : A = B)
    (D : Trial) (s : MoveSlot B.after.vertices B.arity) (v : ℝ × ℝ) :
    ((transferSlot e s).sample v).coefficient D A.after.skeleton = (s.sample v).coefficient D B.after.skeleton := by
  cases e
  rfl

abbrev firstAppend (g : AllGeometry choices) (x : I) (w : ℝ × ℝ) :=
  (J.left.sample w).apply (H := F.history x) ((pipeline choices g F).first x)

theorem firstAppend_eq (g : AllGeometry choices) (p : J.firstFiber)
    (h : J.left.canonical p.val.2 = p.val.2) :
    J.firstAppend g p.val.1 p.val.2 = J.firstCell.append p :=
  sourceAt_sample choices J.first p h

def firstGuard (p : I × (ℝ × ℝ)) : Prop :=
  J.left.pattern D F p = J.first.val ∧ J.left.canonical p.2 = p.2

def secondSlot (g : AllGeometry choices) (x : I) (w : ℝ × ℝ) :
    MoveSlot (J.firstAppend g x w).after.vertices (J.firstAppend g x w).arity :=
  if h : J.firstGuard (x,w) then
    transferSlot (J.firstAppend_eq g ⟨(x,w),h.1⟩ h.2) J.right
  else defaultSlot J.right.usage

theorem secondSlot_usage (g : AllGeometry choices) (x : I) (w : ℝ × ℝ) :
    (J.secondSlot g x w).usage = J.right.usage := by
  unfold secondSlot
  split
  · apply transferSlot_usage
  · apply defaultSlot_usage

def row (g : AllGeometry choices) : ScheduledRowCell (pipeline choices g F) where
  firstUsage := J.left.usage
  secondUsage := J.right.usage
  firstSlot _ := J.left
  firstUsage_eq _ := rfl
  secondSlot := J.secondSlot g
  secondUsage_eq := J.secondSlot_usage g
  occupied := J.occupied
  measurableSet_occupied := J.measurableSet_occupied

theorem row_coefficient_flatten (g : AllGeometry choices) (p : J.secondFiber)
    (h : J.left.canonical p.val.1.val.2 = p.val.1.val.2) :
    (J.row g).coefficient (J.flatten p) = J.coefficient p := by
  have h₁ : J.firstGuard p.val.1.val := ⟨p.val.1.property, h⟩
  unfold ScheduledRowCell.coefficient coefficient
  change _ * ((J.secondSlot g p.val.1.val.1 p.val.1.val.2).sample p.val.2).coefficient D
    (J.firstAppend g p.val.1.val.1 p.val.1.val.2).after.skeleton = _
  rw [secondSlot, dite_eq_left h₁]
  exact congrArg (_ * ·) (transferSlot_coefficient (J.firstAppend_eq g p.val.1 h) D J.right p.val.2)

theorem measurable_maskedCoefficient (g : AllGeometry choices) :
    Measurable ((J.row g).occupied.indicator (J.row g).coefficient) := by
  have he (z : J.occupied) : (J.row g).coefficient z.val = J.coefficient (J.lift z) := by
    exact (congrArg (J.row g).coefficient (J.flatten_lift z).symm).trans
      (J.row_coefficient_flatten g _ (J.lift_support z).1)
  have hm : Measurable (fun z : J.occupied => (J.row g).coefficient z.val) := by
    simp_rw [he]
    exact J.measurable_coefficient.comp J.measurable_lift
  have hh := hm.dite (measurable_const (a := (0 : ℝ))) J.measurableSet_occupied
  convert hh using 1
  funext z
  by_cases hz : z ∈ J.occupied <;> simp [row, hz]

end RowIndex

def scheduledRows {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (g : AllGeometry choices) (F : HistoryFamily I k) :
    ScheduledMoveRows D (pipeline choices g F) := by
  let _ := Fintype.ofFinite (RowIndex choices F)
  let e := Fintype.equivFin (RowIndex choices F)
  exact ⟨Fintype.card (RowIndex choices F), fun j => (e.symm j).row g,
    fun j => (e.symm j).measurable_maskedCoefficient g⟩

end SKUpper.Marked.NativeSchedule
