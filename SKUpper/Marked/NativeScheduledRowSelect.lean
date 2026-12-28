module
public import SKUpper.Marked.NativeScheduledRowKernels

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical

namespace SKUpper.Marked.NativeSchedule

open SKUpper.Route (MoveSlot)
open RowIndex (transferSlot)

set_option backward.isDefEq.respectTransparency false

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} (g : AllGeometry choices) (F : HistoryFamily I k)

abbrev sampledFirst (l : MoveSlot F.ref.vertices k) (x : I) (w : ℝ × ℝ) :=
  (l.sample w).apply (H := F.history x) ((pipeline choices g F).first x)

theorem transferSlot_cancel {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H} (e : A = B)
    (s : MoveSlot A.after.vertices A.arity) : transferSlot e (transferSlot e.symm s) = s := by
  cases e
  rfl

theorem transferSlot_canonical {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H}
    (e : A = B) (s : MoveSlot B.after.vertices B.arity) (w : ℝ × ℝ) :
    (transferSlot e s).canonical w = s.canonical w := by
  cases e
  rfl

theorem sampledFirst_eq (l : MoveSlot F.ref.vertices k) (x : I) (w : ℝ × ℝ)
    (canonical : l.canonical w = w) :
    sampledFirst g F l x w = (cellOf choices (pointPattern D F l (x,w))).append ⟨(x,w),rfl⟩ :=
  sourceAt_sample choices (pointPattern D F l (x,w)) ⟨(x,w),rfl⟩ canonical

def rowAt (l : MoveSlot F.ref.vertices k) (x : I) (w : ℝ × ℝ)
    (h₁ : l.canonical w = w)
    (s : MoveSlot (sampledFirst g F l x w).after.vertices (sampledFirst g F l x w).arity)
    (v : ℝ × ℝ) : RowIndex choices F :=
  let c := pointPattern D F l (x,w)
  let p : PatternFiber c := ⟨(x,w),rfl⟩
  let r := transferSlot (sampledFirst_eq g F l x w h₁).symm s
  ⟨l,c,r,pointPattern D (cellOf choices c).output r (p,v)⟩

theorem rowAt_secondSlot (l : MoveSlot F.ref.vertices k) (x : I) (w : ℝ × ℝ)
    (h₁ : l.canonical w = w)
    (s : MoveSlot (sampledFirst g F l x w).after.vertices (sampledFirst g F l x w).arity)
    (v : ℝ × ℝ) : (rowAt g F l x w h₁ s v).secondSlot g x w = s := by
  let J := rowAt g F l x w h₁ s v
  have h : J.firstGuard (x,w) := ⟨rfl,h₁⟩
  change J.secondSlot g x w = s
  rw [RowIndex.secondSlot, dite_eq_left h]
  exact transferSlot_cancel (sampledFirst_eq g F l x w h₁) s

theorem rowAt_occupied (l : MoveSlot F.ref.vertices k) (x : I) (w : ℝ × ℝ)
    (h₁ : l.canonical w = w)
    (s : MoveSlot (sampledFirst g F l x w).after.vertices (sampledFirst g F l x w).arity)
    (v : ℝ × ℝ) (h₂ : s.canonical v = v)
    (weight : ((l.sample w).coefficient D (F.history x).skeleton *
      (s.sample v).coefficient D (sampledFirst g F l x w).after.skeleton) ≠ 0) :
    ((x,w),v) ∈ (rowAt g F l x w h₁ s v).occupied := by
  let J := rowAt g F l x w h₁ s v
  let p : J.secondFiber := ⟨(⟨(x,w),rfl⟩,v),rfl⟩
  refine ⟨p, ⟨h₁, ?_, ?_⟩, rfl⟩
  · exact (transferSlot_canonical (sampledFirst_eq g F l x w h₁).symm s v).trans h₂
  · rw [← J.row_coefficient_flatten g p h₁]
    change (l.sample w).coefficient D (F.history x).skeleton *
      ((J.secondSlot g x w).sample v).coefficient D (sampledFirst g F l x w).after.skeleton ≠ 0
    rw [rowAt_secondSlot]
    exact weight

end SKUpper.Marked.NativeSchedule
