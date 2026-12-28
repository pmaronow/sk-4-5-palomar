module
public import KSpineShape
public import KScalarSpineFubini

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X E : Type} [MeasurableSpace E]

theorem SpineShape.plug_clockMeasurable (S : SpineShape X) (c : E → SpineShape.clocks S)
    (hc : Measurable c) {f : E → CompactTree X} (hf : CompactTree.ClockMeasurable f) :
    CompactTree.ClockMeasurable (fun e => (S.realize (c e)).plug (f e)) := by
  induction S with
  | hole => exact hf
  | fork L S R ih =>
    have hL : CompactForest.ClockMeasurable (fun e => realizeForest L (c e).2.1) :=
      ⟨L,fun e => (c e).2.1,hc.snd.fst,fun _ => rfl⟩
    have hR : CompactForest.ClockMeasurable (fun e => realizeForest R (c e).2.2.2) :=
      ⟨R,fun e => (c e).2.2.2,hc.snd.snd.snd,fun _ => rfl⟩
    exact CompactTree.ClockMeasurable.fork hc.fst
      (hL.append (CompactForest.ClockMeasurable.cons (ih (fun e => (c e).2.2.1) hc.snd.snd.fst) hR))

theorem SpineShape.cut_measurable (S : SpineShape X) (c : E → SpineShape.clocks S) (hc : Measurable c)
    {a : E → ClockLevel} (ha : Measurable a) :
    Measurable (fun e => (S.realize (c e)).cut (a e)) := by
  induction S generalizing a with
  | hole => exact ha
  | fork L S R ih => exact ih (fun e => (c e).2.2.1) hc.snd.snd.fst hc.fst

end
end SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat CompactShape

set_option backward.isDefEq.respectTransparency false

variable {X E : Type} [MeasurableSpace E]

theorem measurable_compactTransition_variable (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : E → ClockLevel) (ha : Measurable a) (hb : Measurable b)
    (x : E → ℝ) (hx : Measurable x) (F : E → ℝ → ℝ) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun e => compactTransition β μ (a e) (b e) (F e) (x e)) := by
  let D (p : E×C(Paper.Overlap,ℝ)) := ((a p.1,max (a p.1) (b p.1),x p.1),p.2)
  have hD : Measurable D :=
    (((ha.comp measurable_fst).prodMk (((ha.max hb).comp measurable_fst).prodMk
      (hx.comp measurable_fst)))).prodMk measurable_snd
  have hc : Continuous (fun p : (ClockLevel×ClockLevel×ℝ)×C(Paper.Overlap,ℝ) =>
      scalarFutureEndpointExtended β μ p.1.1 p.1.2.1 p.1.2.2 p.2) := by
    have h : Continuous (fun p : (ClockLevel×ClockLevel×ℝ)×C(Paper.Overlap,ℝ) =>
        ((μ,p.1),p.2) : _ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact (continuous_scalarFutureEndpointExtended β).comp h
  let Y (p : E×C(Paper.Overlap,ℝ)) :=
    scalarFutureEndpointExtended β μ (a p.1) (max (a p.1) (b p.1)) (x p.1) p.2
  have hY : Measurable Y := hc.measurable.comp hD
  have hG : Measurable (fun p => F p.1 (Y p)) := hF.comp (measurable_fst.prodMk hY)
  have he := (hG.stronglyMeasurable.integral_prod_right' (ν := canonicalWienerMeasure)).measurable
  have hEq (e : E) (W : C(Paper.Overlap,ℝ)) :
      Y (e,W)=FourPapersCommon.parisiPhysicalRestartEndpoint β μ (a e) (max (a e) (b e))
        (le_max_left (a e) (b e)) (x e,W) := scalarFutureEndpointExtended_eq β μ _ _ (le_max_left (a e) (b e)) (x e) W
  simpa only [compactTransition,scalarTransitionExpectation,hEq] using he

set_option maxHeartbeats 700000 in
theorem measurable_maskedScalarForest_variable (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (S : CompactForestShape X) (c : E → forestClocks S) (hc : Measurable c)
    (q : E → ClockLevel) (hq : Measurable q) (x : E → ℝ) (hx : Measurable x) :
    Measurable (fun e => maskedScalarForest β μ (q e) keep (realizeForest S (c e)) (x e)) := by
  let T := selectForestShapeMarks keep S
  let _ : BorelSpace (forestClocks S) := forestClockBorel S
  let _ : BorelSpace (forestClocks T) := forestClockBorel T
  let _ : SecondCountableTopology (forestClocks T) := forestClockSecondCountable T
  have ha : Measurable (fun e => ((q e,x e),selectForestClockMarks keep S (c e)) :
      E → (ClockLevel×ℝ)×forestClocks T) :=
    (hq.prodMk hx).prodMk ((continuous_selectForestClockMarks keep S).measurable.comp hc)
  have hb : Continuous (fun p : (ClockLevel×ℝ)×forestClocks T =>
      scalarForestValue β μ p.1.1 (realizeForest T p.2) p.1.2) := by
    have hc : Continuous (fun p : (ClockLevel×ℝ)×forestClocks T =>
        ((μ,p.1),p.2) : _ → ScalarTreeParameters×forestClocks T) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact (continuous_scalarForestValue_of_shape β T).comp hc
  simpa only [Function.comp_def,T,maskedScalarForest,realize_selectForestClockMarks] using hb.measurable.comp ha

set_option maxHeartbeats 950000 in
theorem measurable_scalarSpineLift_variable (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (S : SpineShape X) {E : Type} [MeasurableSpace E] (c : E → SpineShape.clocks S) (hc : Measurable c)
    (a : E → ClockLevel) (ha : Measurable a) (x : E → ℝ) (hx : Measurable x)
    (F : E → ℝ → ℝ) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun e => scalarSpineLift β μ keep (a e) (S.realize (c e)) (F e) (x e)) := by
  cases S with
  | hole => exact hF.comp (measurable_id.prodMk hx)
  | fork L S R =>
    let q (e : E) : ClockLevel := (c e).1
    let cL (e : E) : forestClocks L := (c e).2.1
    let cS (e : E) : SpineShape.clocks S := (c e).2.2.1
    let cR (e : E) : forestClocks R := (c e).2.2.2
    let G (e : E) (y : ℝ) :=
      maskedScalarForest β μ (q e) keep (realizeForest L (cL e)) y*
        scalarSpineLift β μ keep (q e) (S.realize (cS e)) (F e) y*
        maskedScalarForest β μ (q e) keep (realizeForest R (cR e)) y
    have hG : Measurable (Function.uncurry G) := by
      have hL := measurable_maskedScalarForest_variable β μ keep L (cL ∘ Prod.fst) (hc.snd.fst.comp measurable_fst)
        (q ∘ Prod.fst) (hc.fst.comp measurable_fst) (Prod.snd : E×ℝ → ℝ) measurable_snd
      have hR := measurable_maskedScalarForest_variable β μ keep R (cR ∘ Prod.fst) (hc.snd.snd.snd.comp measurable_fst)
        (q ∘ Prod.fst) (hc.fst.comp measurable_fst) (Prod.snd : E×ℝ → ℝ) measurable_snd
      have hS := measurable_scalarSpineLift_variable β μ keep S (cS ∘ Prod.fst) (hc.snd.snd.fst.comp measurable_fst)
        (q ∘ Prod.fst) (hc.fst.comp measurable_fst) (Prod.snd : E×ℝ → ℝ) measurable_snd
        (fun e => F e.1) (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact (hL.mul hS).mul hR
    exact measurable_compactTransition_variable β μ a q ha hc.fst x hx G hG
termination_by structural S

end
end SKSharp.Scalar
