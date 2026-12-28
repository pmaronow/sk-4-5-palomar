module
public import KSpineShape
public import KCompactRunDerivative

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X E : Type} [MeasurableSpace E]

theorem SpineTestMeasurable.childFixed {F : E → Spine X → ℝ} (hF : SpineTestMeasurable F)
    (q : ClockLevel) (L R : CompactForest X) :
    SpineTestMeasurable (fun e S => F e (.fork q L S R)) := by
  intro S
  let P := SpineShape.fork (forestShapeOf L).1 S (forestShapeOf R).1
  let f (p : E×SpineShape.clocks S) : E×SpineShape.clocks P :=
    (p.1,(q,(forestShapeOf L).2,p.2,(forestShapeOf R).2))
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_const.prodMk (measurable_const.prodMk (measurable_snd.prodMk measurable_const)))
  simpa only [Function.comp_def,P,f,SpineShape.realize,realize_forestShapeOf] using (hF P).comp hf

theorem SpineTestMeasurable.leftFixed {F : E → Spine X → ℝ} (hF : SpineTestMeasurable F)
    (q : ClockLevel) (S : Spine X) (R : CompactForest X) :
    ForestTestMeasurable (fun e L => F e (.fork q L S R)) := by
  intro L
  let P := SpineShape.fork L S.shapeOf.1 (forestShapeOf R).1
  let f (p : E×forestClocks L) : E×SpineShape.clocks P :=
    (p.1,(q,p.2,S.shapeOf.2,(forestShapeOf R).2))
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_const.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const)))
  simpa only [Function.comp_def,P,f,SpineShape.realize,realize_forestShapeOf,Spine.realize_shapeOf]
    using (hF P).comp hf

theorem SpineTestMeasurable.rightFixed {F : E → Spine X → ℝ} (hF : SpineTestMeasurable F)
    (q : ClockLevel) (L : CompactForest X) (S : Spine X) :
    ForestTestMeasurable (fun e R => F e (.fork q L S R)) := by
  intro R
  let P := SpineShape.fork (forestShapeOf L).1 S.shapeOf.1 R
  let f (p : E×forestClocks R) : E×SpineShape.clocks P :=
    (p.1,(q,(forestShapeOf L).2,S.shapeOf.2,p.2))
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  simpa only [Function.comp_def,P,f,SpineShape.realize,realize_forestShapeOf,Spine.realize_shapeOf]
    using (hF P).comp hf

theorem SpineTestMeasurable.birthFixed {F : E → Spine X → ℝ} (hF : SpineTestMeasurable F)
    (x : X) (S : Spine X) :
    Measurable (fun p : E×ClockLevel => F p.1 (S.lb x p.2)) := by
  let P := SpineShape.fork .nil S.shapeOf.1 (.cons (.leaf (x ::ₘ 0)) .nil)
  let f (p : E×ClockLevel) : E×SpineShape.clocks P :=
    (p.1,(p.2,(),S.shapeOf.2,((),())))
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_snd.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const)))
  simpa only [Function.comp_def,P,f,SpineShape.realize,realizeForest,CompactShape.realize,Spine.realize_shapeOf,Spine.lb,CompactTree.twig]
    using (hF P).comp hf

set_option maxHeartbeats 1100000 in
theorem Spine.outside_hasDerivAt (w : CompactWeights) [IsFiniteMeasure w.free]
    (x : X) (a : ClockLevel) (S : Spine X) (F D : ℝ → Spine X → ℝ)
    (hF : SpineTestMeasurable F) (hD : SpineTestMeasurable D)
    {B C : ℝ} (hB : ∀ q P,‖F q P‖≤B) (hC : ∀ q P,‖D q P‖≤C)
    {U : Set ℝ} (hU : IsOpen U) {q : ℝ} (hq : q∈U)
    (hd : ∀ p∈U,∀ P,HasDerivAt (fun r => F r P) (D p P) p) :
    HasDerivAt (fun r => S.outside w x a (F r)) (S.outside w x a (D q)) q := by
  induction S generalizing a F D with
  | hole => exact hasDerivAt_const q 0
  | fork p L S R ih =>
    simp only [Spine.outside]
    have hS := ih p _ _ (hF.childFixed p L R) (hD.childFixed p L R)
      (fun s T => hB s _) (fun s T => hC s _) (fun s hs P => hd s hs _)
    have hLeft := CompactForest.choose_hasDerivAt w
      (fun s T => F s (.fork p T S R)) (fun s T => D s (.fork p T S R))
      (hF.leftFixed p S R) (hD.leftFixed p S R)
      (fun s T => hB s _) (fun s T => hC s _) hU hq (fun s hs P => hd s hs _) x p L
    have hRight := CompactForest.choose_hasDerivAt w
      (fun s T => F s (.fork p L S T)) (fun s T => D s (.fork p L S T))
      (hF.rightFixed p L S) (hD.rightFixed p L S)
      (fun s T => hB s _) (fun s T => hC s _) hU hq (fun s hs P => hd s hs _) x p R
    let T := Spine.fork p L S R
    let f (r : ℝ) (z : ClockLevel) := F r (T.lb x z)
    let d (r : ℝ) (z : ClockLevel) := D r (T.lb x z)
    let ν := w.free.restrict (Ioo a p)
    have hf (r : ℝ) : Measurable (f r) :=
      (hF.birthFixed x T).comp (measurable_const.prodMk measurable_id)
    have hm (r : ℝ) : Measurable (d r) :=
      (hD.birthFixed x T).comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (f q) ν :=
      (integrable_const B).mono' (hf q).aestronglyMeasurable (.of_forall fun z => hB q _)
    have he : HasDerivAt (fun r => ∫ z,f r z ∂ν) (∫ z,d q z ∂ν) q :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := f) (F' := d)
        (bound := fun _ => C) (hU.mem_nhds hq) (.of_forall fun r => (hf r).aestronglyMeasurable)
        hi (hm q).aestronglyMeasurable (.of_forall fun z r _ => hC r _) (integrable_const C)
        (.of_forall fun z r hr => hd r hr (T.lb x z))).2
    exact ((((hS.add hLeft).add hRight).add ((hd q hq (.fork p (.cons (.twig x) L) S R)).const_mul _)).sub he)

end
end SKSharp.Heat
