module
public import ShortThermalCoefficients
public import ShortThermalDiagonal

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup Paper
open FourPapersCommon (measurable_parisiPhysicalSplitState_past)

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 640000

variable (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)

include hβ

theorem scalarField_level_continuous (ω : BrownianSample) :
    Continuous (fun p : Level => scalarField β μ p ω) := by
  have he : (fun p : Level => scalarField β μ p ω) = fun p : Level => FRSB.optimalStateReal β μ ω p :=
    funext fun p => scalarField_eq_optimalStateReal β hβ μ p ω
  rw [he]
  exact (FRSB.continuous_optimalStateReal β μ ω).comp continuous_subtype_val

theorem scalarField_path_measurable (p : Level) : Measurable (scalarField β μ p) :=
  (measurable_parisiPhysicalSplitState_past β 0 hβ μ p).mono (canonicalBrownianFiltration.le _) le_rfl

theorem scalarField_joint_measurable :
    Measurable (fun z : Level × BrownianSample => scalarField β μ z.1 z.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := scalarField β μ)
    (scalarField_level_continuous β hβ μ) (scalarField_path_measurable β hβ μ)

theorem scalarMag_joint_measurable :
    Measurable (fun z : Level × BrownianSample => scalarPathMagnetization β μ z.1 z.2) :=
  (continuous_parisiGradient β μ).measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk (scalarField_joint_measurable β hβ μ))

theorem scalarHessian_joint_measurable :
    Measurable (fun z : Level × BrownianSample => parisiHessian β μ (z.1,scalarField β μ z.1 z.2)) :=
  (continuous_parisiHessian_all β μ).measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk (scalarField_joint_measurable β hβ μ))

theorem scalarFuture_joint_measurable :
    Measurable (fun z : (Level × Level) × BrownianSample =>
      scalarFutureVariance β μ z.1.1 z.1.2 (scalarField β μ z.1.1 z.2)) := by
  let G : Level × Level × ℝ → ℝ := fun z => scalarFutureVariance β μ z.1 z.2.1 z.2.2
  have hG : Continuous G := by
    unfold G scalarFutureVariance
    exact SKSharp.Scalar.continuous_conditionalMoment β μ (MvPolynomial.X 0^2)
  let F (q : Level × Level) (ω : BrownianSample) := G (q.1,q.2,scalarField β μ q.1 ω)
  have hCont (ω : BrownianSample) : Continuous (fun q => F q ω) :=
    hG.comp (continuous_fst.prodMk (continuous_snd.prodMk
      ((scalarField_level_continuous β hβ μ ω).comp continuous_fst)))
  have hMeas (q : Level × Level) : Measurable (F q) :=
    hG.measurable.comp (measurable_const.prodMk (measurable_const.prodMk (scalarField_path_measurable β hβ μ q.1)))
  exact measurable_uncurry_of_continuous_of_measurable hCont hMeas

omit hβ in
private theorem integralScalar_measurable {Y : Type*} [MeasurableSpace Y] (f : Y × BrownianSample → ℝ)
    (hf : Measurable f) : Measurable (fun z => ∫ ω, f (z,ω) ∂canonicalBrownianMeasure) :=
  hf.stronglyMeasurable.integral_prod_right'.measurable

theorem coefficientA_joint_measurable :
    Measurable (fun z : Level × Level => coefficientA β μ z.1 z.2) := by
  have hm (v : Level × Level → Level) (hv : Measurable v) :
      Measurable (fun z : (Level × Level) × BrownianSample => scalarPathMagnetization β μ (v z.1) z.2) :=
    (scalarMag_joint_measurable β hβ μ).comp ((hv.comp measurable_fst).prodMk measurable_snd)
  exact integralScalar_measurable _ (((hm _ measurable_fst).pow_const 2).mul
    (measurable_const.sub ((hm _ measurable_snd).pow_const 2)))

theorem coefficientB_joint_measurable :
    Measurable (fun z : Level × Level => coefficientB β μ z.1 z.2) := by
  let Y := (Level × Level) × BrownianSample
  have h := scalarMag_joint_measurable β hβ μ
  have h₁ : Measurable (fun z : Y => scalarPathMagnetization β μ z.1.1 z.2) :=
    h.comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun z : Y => scalarPathMagnetization β μ z.1.2 z.2) :=
    h.comp (measurable_fst.snd.prodMk measurable_snd)
  exact integralScalar_measurable _ ((h₁.mul (h₂.pow_const 3)).sub
    ((h₁.pow_const 2).mul (h₂.pow_const 2)))

theorem coefficientH_joint_measurable :
    Measurable (fun z : Level × Level => coefficientH β μ z.1 z.2) := by
  let Y := (Level × Level) × BrownianSample
  have h := scalarMag_joint_measurable β hβ μ
  have h₁ : Measurable (fun z : Y => scalarPathMagnetization β μ z.1.1 z.2) :=
    h.comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun z : Y => scalarPathMagnetization β μ z.1.2 z.2) :=
    h.comp (measurable_fst.snd.prodMk measurable_snd)
  have h₃ : Measurable (fun z : Y => parisiHessian β μ (z.1.2,scalarField β μ z.1.2 z.2)) :=
    (scalarHessian_joint_measurable β hβ μ).comp (measurable_fst.snd.prodMk measurable_snd)
  exact integralScalar_measurable _ ((h₁.mul h₂).mul h₃)

theorem coefficientC_joint_measurable :
    Measurable (fun z : Level × Level × Level => coefficientC β μ z.1 z.2.1 z.2.2) := by
  let Y := (Level × Level × Level) × BrownianSample
  have h₁ : Measurable (fun z : Y => scalarPathMagnetization β μ z.1.1 z.2) :=
    (scalarMag_joint_measurable β hβ μ).comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun z : Y => scalarPathMagnetization β μ z.1.2.1 z.2) :=
    (scalarMag_joint_measurable β hβ μ).comp (measurable_fst.snd.fst.prodMk measurable_snd)
  have hJ : Measurable (fun z : Y => (z.1.2,z.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  let G := fun z : (Level × Level) × BrownianSample =>
    scalarFutureVariance β μ z.1.1 z.1.2 (scalarField β μ z.1.1 z.2)
  have hG : Measurable G := scalarFuture_joint_measurable β hβ μ
  have h₃ : Measurable (fun z : Y => G (z.1.2,z.2)) := hG.comp hJ
  exact integralScalar_measurable _ (((h₁.mul h₂).mul h₃).sub
    ((h₁.pow_const 2).mul (h₂.pow_const 2)))

theorem coefficientE_joint_measurable :
    Measurable (fun z : Level × Level × Level => coefficientE β μ z.1 z.2.1 z.2.2) :=
  (coefficientC_joint_measurable β hβ μ).sub
    ((coefficientB_joint_measurable β hβ μ).comp (measurable_fst.prodMk measurable_snd.fst))

theorem coefficientD_joint_measurable :
    Measurable (fun z : Level × Level × Level => coefficientD β μ z.1 z.2.1 z.2.2) := by
  let Y := (Level × Level × Level) × BrownianSample
  have h (v : Y → Level) (hv : Measurable v) :
      Measurable (fun z : Y => scalarPathMagnetization β μ (v z) z.2) :=
    (scalarMag_joint_measurable β hβ μ).comp (hv.prodMk measurable_snd)
  have h₁ := h _ measurable_fst.fst
  have h₂ := h _ measurable_fst.snd.fst
  have h₃ := (h _ measurable_fst.snd.snd).pow_const 2
  exact integralScalar_measurable _ (((h₁.mul h₂).mul h₃).sub ((h₁.pow_const 2).mul h₃))

theorem coefficientSameFuture_joint_measurable :
    Measurable (fun z : Level × Level => coefficientSameFuture β μ z.1 z.2) := by
  let Y := (Level × Level) × BrownianSample
  have h₁ : Measurable (fun z : Y => parisiHessian β μ (z.1.1,scalarField β μ z.1.1 z.2)) :=
    (scalarHessian_joint_measurable β hβ μ).comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun z : Y => scalarPathMagnetization β μ z.1.1 z.2) :=
    (scalarMag_joint_measurable β hβ μ).comp (measurable_fst.fst.prodMk measurable_snd)
  exact integralScalar_measurable _ (h₁.mul ((scalarFuture_joint_measurable β hβ μ).sub
    ((h₂.pow_const 2).const_mul 2)))

end
end SKSharp.Thermal
