module
public import KScalarExteriorSlope

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat

set_option backward.isDefEq.respectTransparency false

variable {X : Type}

private theorem measurable_uncurry_parameter {V : Type} [MeasurableSpace V]
    {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (fun e : ℝ×V => F e.1)) :=
  hF.comp (measurable_fst.fst.prodMk measurable_snd)

private theorem measurable_uncurry_const {E : Type} [MeasurableSpace E]
    {H : ℝ → ℝ} (hH : Measurable H) :
    Measurable (Function.uncurry (fun _ : E => H)) := hH.comp measurable_snd

private theorem measurable_spine_difference {E : Type} [MeasurableSpace E]
    {f g h : E → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun e => f e-g e*h e) := hf.sub (hg.mul hh)

private theorem continuous_rootSquareEndRate (β : ℝ) (μ : Paper.ParisiMeasure) :
    Continuous (fun q : ℝ => squareEndRate β μ 0 (kernelLevel q) 0) := by
  have h : Continuous (fun q : ℝ => ((0:ClockLevel),kernelLevel q,(0:ℝ))) :=
    continuous_const.prodMk ((show Continuous kernelLevel from continuous_projIcc).prodMk continuous_const)
  simpa only [Function.comp_def] using (continuous_squareEndRate β μ).comp h

set_option maxHeartbeats 850000 in
theorem anchoredExteriorCovariance_measurable (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (A B : X → Bool) (t : ClockLevel) (inside : Bool) :
    SpineTestMeasurable (fun q S => anchoredExteriorCovariance β μ A B t inside S q) := by
  intro S
  let F (e : ℝ × SpineShape.clocks S) := exteriorJointPayoff β μ t inside e.1
  let H (_ : ℝ × SpineShape.clocks S) := exteriorMassPayoff β μ t inside
  have hF : Measurable (Function.uncurry F) :=
    measurable_uncurry_parameter (V := SpineShape.clocks S) (F := exteriorJointPayoff β μ t inside)
      (continuous_exteriorJointPayoff β hβ μ t inside).measurable
  have hH : Measurable (Function.uncurry H) :=
    measurable_uncurry_const (E := ℝ × SpineShape.clocks S) (H := exteriorMassPayoff β μ t inside)
      (continuous_exteriorMassPayoff β μ t inside).measurable
  have hf := measurable_scalarSpineLift_variable β μ (fun z => A z || B z) S
    (Prod.snd : ℝ × SpineShape.clocks S → SpineShape.clocks S) measurable_snd (fun _ => 0) measurable_const
    (fun _ => 0) measurable_const F hF
  have hh := measurable_scalarSpineLift_variable β μ B S
    (Prod.snd : ℝ × SpineShape.clocks S → SpineShape.clocks S) measurable_snd (fun _ => 0) measurable_const
    (fun _ => 0) measurable_const H hH
  have hG : Continuous (fun q : ClockLevel => Gamma β μ q) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_Gamma β hβ μ)
  have hπ : Measurable (fun e : ℝ × SpineShape.clocks S => kernelLevel e.1) :=
    (show Measurable kernelLevel from continuous_projIcc.measurable).comp
      (show Measurable (Prod.fst : ℝ × SpineShape.clocks S → ℝ) from measurable_fst)
  have hΓ : Measurable (fun e : ℝ × SpineShape.clocks S => Gamma β μ (kernelLevel e.1)) := hG.measurable.comp hπ
  change Measurable (fun e : ℝ × SpineShape.clocks S => anchoredExteriorCovariance β μ A B t inside (S.realize e.2) e.1)
  simpa only [anchoredExteriorCovariance,F,H] using measurable_spine_difference hf hΓ hh

set_option maxHeartbeats 850000 in
theorem anchoredExteriorSlope_measurable (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (A B : X → Bool) (t : ClockLevel) (inside : Bool) :
    SpineTestMeasurable (fun q S => anchoredExteriorSlope β μ A B t inside S q) := by
  intro S
  let F (e : ℝ × SpineShape.clocks S) := exteriorJointRate β μ t inside e.1
  let H (_ : ℝ × SpineShape.clocks S) := exteriorMassPayoff β μ t inside
  have hF : Measurable (Function.uncurry F) :=
    measurable_uncurry_parameter (V := SpineShape.clocks S) (F := exteriorJointRate β μ t inside)
      (continuous_exteriorJointRate β hβ μ t inside).measurable
  have hH : Measurable (Function.uncurry H) :=
    measurable_uncurry_const (E := ℝ × SpineShape.clocks S) (H := exteriorMassPayoff β μ t inside)
      (continuous_exteriorMassPayoff β μ t inside).measurable
  have hf := measurable_scalarSpineLift_variable β μ (fun z => A z || B z) S
    (Prod.snd : ℝ × SpineShape.clocks S → SpineShape.clocks S) measurable_snd (fun _ => 0) measurable_const
    (fun _ => 0) measurable_const F hF
  have hh := measurable_scalarSpineLift_variable β μ B S
    (Prod.snd : ℝ × SpineShape.clocks S → SpineShape.clocks S) measurable_snd (fun _ => 0) measurable_const
    (fun _ => 0) measurable_const H hH
  have hΓ : Measurable (fun e : ℝ × SpineShape.clocks S => squareEndRate β μ 0 (kernelLevel e.1) 0) :=
    (continuous_rootSquareEndRate β μ).measurable.comp
      (show Measurable (Prod.fst : ℝ × SpineShape.clocks S → ℝ) from measurable_fst)
  change Measurable (fun e : ℝ × SpineShape.clocks S => anchoredExteriorSlope β μ A B t inside (S.realize e.2) e.1)
  simpa only [anchoredExteriorSlope,F,H] using measurable_spine_difference hf hΓ hh

end
end SKSharp.Scalar
