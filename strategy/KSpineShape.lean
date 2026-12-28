module
public import KChoiceFrameMeas

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X : Type}

inductive SpineShape (X : Type)
  | hole
  | fork (left : CompactForestShape X) (next : SpineShape X) (right : CompactForestShape X)

namespace SpineShape

@[reducible] def clocks : SpineShape X → Type
  | .hole => Unit
  | .fork L S R => ClockLevel × (forestClocks L × (clocks S × forestClocks R))

@[reducible] def clockMeasurable : (S : SpineShape X) → MeasurableSpace (clocks S)
  | .hole => inferInstanceAs (MeasurableSpace Unit)
  | .fork L S R =>
    let _ : MeasurableSpace (clocks S) := clockMeasurable S
    inferInstanceAs (MeasurableSpace (ClockLevel×(forestClocks L×(clocks S×forestClocks R))))

instance (S : SpineShape X) : MeasurableSpace (clocks S) := clockMeasurable S

@[reducible] def clockTopological : (S : SpineShape X) → TopologicalSpace (clocks S)
  | .hole => inferInstanceAs (TopologicalSpace Unit)
  | .fork L S R =>
    let _ : TopologicalSpace (clocks S) := clockTopological S
    inferInstanceAs (TopologicalSpace (ClockLevel×(forestClocks L×(clocks S×forestClocks R))))

instance (S : SpineShape X) : TopologicalSpace (clocks S) := clockTopological S

theorem clockBorel (S : SpineShape X) : BorelSpace (clocks S) := by
  induction S with
  | hole => exact inferInstanceAs (BorelSpace Unit)
  | fork L S R ih =>
    let _ : BorelSpace (forestClocks L) := forestClockBorel L
    let _ : BorelSpace (forestClocks R) := forestClockBorel R
    let _ : BorelSpace (clocks S) := ih
    let _ : SecondCountableTopology (forestClocks L) := forestClockSecondCountable L
    let _ : SecondCountableTopology (forestClocks R) := forestClockSecondCountable R
    have sc : ∀ T : SpineShape X,SecondCountableTopology (clocks T) := by
      intro T
      induction T with
      | hole => exact inferInstanceAs (SecondCountableTopology Unit)
      | fork A T B ih =>
        let _ : SecondCountableTopology (forestClocks A) := forestClockSecondCountable A
        let _ : SecondCountableTopology (forestClocks B) := forestClockSecondCountable B
        let _ : SecondCountableTopology (clocks T) := ih
        exact inferInstanceAs (SecondCountableTopology (ClockLevel×(forestClocks A×(clocks T×forestClocks B))))
    let _ : SecondCountableTopology (clocks S) := sc S
    exact inferInstanceAs (BorelSpace (ClockLevel×(forestClocks L×(clocks S×forestClocks R))))

def realize : (S : SpineShape X) → clocks S → Spine X
  | .hole, _ => .hole
  | .fork L S R, c => .fork c.1 (realizeForest L c.2.1) (realize S c.2.2.1) (realizeForest R c.2.2.2)

end SpineShape

def Spine.shapeOf : (S : Spine X) → (T : SpineShape X) ×' SpineShape.clocks T
  | .hole => ⟨.hole,()⟩
  | .fork p L S R =>
    let A := forestShapeOf L
    let B := shapeOf S
    let C := forestShapeOf R
    ⟨.fork A.1 B.1 C.1,(p,A.2,B.2,C.2)⟩

@[simp] theorem Spine.realize_shapeOf (S : Spine X) : (S.shapeOf.1).realize S.shapeOf.2=S := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    simp only [Spine.shapeOf,SpineShape.realize,realize_forestShapeOf,ih]

def SpineTestMeasurable {E : Type} [MeasurableSpace E] (F : E → Spine X → ℝ) : Prop :=
  ∀ S : SpineShape X,Measurable (fun p : E×SpineShape.clocks S => F p.1 (S.realize p.2))

theorem SpineTestMeasurable.eval {E : Type} [MeasurableSpace E] {F : E → Spine X → ℝ}
    (hF : SpineTestMeasurable F) (S : Spine X) :
    Measurable (fun q => F q S) := by
  simpa only [Function.comp_def,Spine.realize_shapeOf,id_eq] using
    (hF S.shapeOf.1).comp (measurable_id.prodMk (measurable_const (a := S.shapeOf.2)))

end
end SKSharp.Heat
