module
public import KScalarShapeControl
public import SKUpper.Assemblies.VI.StrictFutureScalarFlowV2
public import QuantitativeFollowup.ScalarMarkedSpin
public import QuantitativeFollowup.AnisotropicRecordedConditionalMean

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativeFollowup QuantitativePaper FourPapersCommon Paper SKUpper
open SKSharp.Heat
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def nativeScalarField (β : ℝ) (hβ : 0 < β) (z : AnisotropicObservationState 1) : ℝ :=
  anisotropicNoiseMap (scalarRestartSpinModel β hβ) z.2 0

theorem measurable_nativeScalarField (β : ℝ) (hβ : 0 < β) : Measurable (nativeScalarField β hβ) :=
  (PiLp.continuous_apply _ _ 0).measurable.comp
    ((anisotropicNoiseMap (scalarRestartSpinModel β hβ)).measurable.comp measurable_snd)

@[simp] theorem nativeScalarField_zero (β : ℝ) (hβ : 0 < β) (g : AnisotropicDisorder 1) :
    nativeScalarField β hβ (g,0) = 0 := by
  simp [nativeScalarField]

theorem nativeScalarTransition_expectation (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure)
    (q r : Paper.Overlap) (hqr : q ≤ r) (F : ℝ → ℝ) (hF : Measurable F)
    (z : AnisotropicObservationState 1) :
    (∫ y, F (nativeScalarField β hβ y) ∂anisotropicObservationTransition (scalarRestartSpinModel β hβ) μ q r z) =
      compactTransition β μ q r F (nativeScalarField β hβ z) := by
  let D := scalarRestartSpinModel β hβ
  let x := anisotropicNoiseMap D z.2
  let adv (W : VectorWienerPath 1) := anisotropicObservationNoiseAdvance D μ q r (z,W)
  let G (W : C(Paper.Overlap,ℝ)) := F (parisiPhysicalRestartEndpoint β μ q r hqr (x 0,W))
  have hAdv : Measurable adv := (measurable_anisotropicObservationNoiseAdvance D μ q r).comp
    (measurable_const.prodMk measurable_id)
  have hG : Measurable G := hF.comp ((measurable_parisiPhysicalRestartEndpoint β hβ.ne' μ q r hqr).comp
    (measurable_const.prodMk measurable_id))
  have hEval : HasLaw (fun W : VectorWienerPath 1 => W 0) canonicalWienerMeasure (vectorWienerMeasure 1) :=
    (measurePreserving_eval (fun _ : Fin 1 => canonicalWienerMeasure) 0).hasLaw
  have hZero : ∀ᵐ W ∂canonicalWienerMeasure, (W : C(Paper.Overlap,ℝ)) 0 = 0 := by
    unfold canonicalWienerMeasure
    rw [ae_map_iff measurable_canonicalBrownianPath.aemeasurable
      (measurableSet_eq_fun (continuous_eval_const (0:Paper.Overlap)).measurable measurable_const)]
    exact .of_forall canonicalBrownianPath_zero
  have hW : ∀ᵐ W ∂vectorWienerMeasure 1, W 0 0 = 0 := by
    have hm : ∀ᵐ W ∂(vectorWienerMeasure 1).map (fun V => V 0),
        (W : C(Paper.Overlap,ℝ)) 0 = 0 := by
      rwa [hEval.map_eq]
    exact ae_of_ae_map hEval.aemeasurable hm
  rw [compactTransition_of_le β μ hqr,anisotropicObservationTransition_apply]
  change (∫ y, F (nativeScalarField β hβ y) ∂(vectorWienerMeasure 1).map adv) =
    ∫ W, G W ∂canonicalWienerMeasure
  have hfield : Measurable (fun y => F (nativeScalarField β hβ y)) :=
    hF.comp (measurable_nativeScalarField β hβ)
  rw [integral_map hAdv.aemeasurable hfield.aestronglyMeasurable,
    ←hEval.map_eq,integral_map hEval.aemeasurable hG.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hW] with W hW
  have hInv : anisotropicInverseNoiseMap D x = z.2 := anisotropicInverseNoiseMap_noise D z.2
  change F (anisotropicNoiseMap D (anisotropicRestartNoiseStatePath D μ q (z,W)
    ((r:ℝ)-(q:ℝ))) 0) = G (W 0)
  unfold G
  rw [←scalarFutureEndpointExtended_eq β μ q r hqr]
  apply congrArg F
  have h := scalarRestart_endpoint β hβ μ q r hqr z.1 x W hW
  change anisotropicNoiseMap D (anisotropicRestartNoiseStatePath D μ q
    ((z.1,anisotropicInverseNoiseMap D x),W) ((r:ℝ)-(q:ℝ))) 0 = _ at h
  simpa only [hInv,Prod.eta] using h

theorem nativeScalar_energy (β : ℝ) (hβ : 0 < β) (g : AnisotropicDisorder 1) (x : Field 1)
    (σ : Configuration 1) :
    anisotropicEnergyMap (scalarRestartSpinModel β hβ) (anisotropicParameterPoint g x) σ =
      x 0*Paper.spinSign (σ 0) := by
  rw [anisotropicEnergyMap_apply,anisotropicTerminalLinear_apply]
  have hC (e : AnisotropicCouplingIndex 1) : (scalarRestartSpinModel β hβ).coupling e = 0 := by
    change (followupCavitySpinModel 0 β 1 hβ (by norm_num) 0 (by simp)).coupling e = 0
    have e₀ : e.val.1 = e.val.2 := Subsingleton.elim _ _
    simp [followupCavitySpinModel,e₀]
  simp [anisotropicHamiltonian,fieldDot,hC]

theorem nativeScalar_terminal_sign (β : ℝ) (hβ : 0 < β) (z : AnisotropicObservationState 1) :
    (∫ σ, Paper.spinSign (σ 0) ∂CompactShape.terminal (scalarRestartSpinModel β hβ) z) =
      Real.tanh (nativeScalarField β hβ z) := by
  let D := scalarRestartSpinModel β hβ
  let x := anisotropicNoiseMap D z.2
  let P := anisotropicParameterPoint z.1 x
  let E : Configuration 1 ≃ Bool :=
    ⟨fun σ => σ 0,fun b _ => b,fun σ => funext (fun i => congrArg σ (Fin.eq_zero i).symm),fun _ => rfl⟩
  have hP : anisotropicObservationParameter D z = P := by
    rw [anisotropicObservationParameter,anisotropicUnitInput,ContinuousLinearMap.comp_apply]
    exact (anisotropicParameterPoint_field z.1 x).symm
  change (∫ σ, Paper.spinSign (σ 0) ∂CompactShape.terminal D z) = _
  unfold CompactShape.terminal
  rw [Kernel.comap_apply,hP,anisotropicTerminalSpinKernel,Kernel.comap_apply]
  change (∫ σ, Paper.spinSign (σ 0) ∂finiteStateGibbsKernel (fun _ : Configuration 1 => 0) (anisotropicEnergyMap D P)) =
    Real.tanh (x 0)
  rw [integral_finiteStateGibbsKernel,←integral_scalarSpinLaw_sign,integral_scalarSpinLaw]
  unfold SpinGlass.AT.gtStateGibbs SpinGlass.AT.gtStatePartition
  simp only [add_zero]
  have hEnergy (σ : Configuration 1) : anisotropicEnergyMap D P σ = x 0*Paper.spinSign (σ 0) :=
    nativeScalar_energy β hβ z.1 x σ
  simp_rw [hEnergy]
  have hZ : (∑ σ : Configuration 1, Real.exp (x 0*Paper.spinSign (σ 0))) =
      2*Real.cosh (x 0) := by
    calc
      _ = ∑ b : Bool, Real.exp (x 0*Paper.spinSign b) := Fintype.sum_equiv E _ _ (fun _ => rfl)
      _ = _ := by rw [Real.cosh_eq]; simp [Paper.spinSign]; ring
  rw [hZ]
  apply Fintype.sum_equiv E
  intro σ
  simp only [scalarSpinWeight]
  rw [mul_comm (x 0)]
  rfl

theorem nativeScalar_terminalContinue_sign (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) (z : AnisotropicObservationState 1) :
    (∫ σ, Paper.spinSign (σ 0) ∂(CompactShape.terminal (scalarRestartSpinModel β hβ) ∘ₖ
        anisotropicObservationTransition (scalarRestartSpinModel β hβ) μ q 1) z) =
      scalarMagnetization β μ q (nativeScalarField β hβ z) := by
  let D := scalarRestartSpinModel β hβ
  let ν := (CompactShape.terminal D ∘ₖ anisotropicObservationTransition D μ q 1) z
  have hi : Integrable (fun σ : Configuration 1 => Paper.spinSign (σ 0)) ν :=
    (integrable_const (1:ℝ)).mono' (measurable_of_finite _).aestronglyMeasurable
      (.of_forall fun σ => by cases σ 0 <;> simp [Paper.spinSign])
  rw [Kernel.integral_comp hi]
  change (∫ y, (∫ σ, Paper.spinSign (σ 0) ∂CompactShape.terminal D y)
    ∂anisotropicObservationTransition D μ q 1 z) = _
  simp_rw [show ∀ y, (∫ σ, Paper.spinSign (σ 0) ∂CompactShape.terminal D y) =
    Real.tanh (nativeScalarField β hβ y) from nativeScalar_terminal_sign β hβ]
  have he : Real.tanh = scalarMagnetization β μ 1 :=
    (funext (parisiGradient_terminal β μ)).symm
  have hm : Measurable (scalarMagnetization β μ 1) :=
    ((continuous_scalarMagnetization β μ).comp (continuous_const.prodMk continuous_id)).measurable
  rw [he,nativeScalarTransition_expectation β hβ μ q 1 q.property.2 _ hm,
    compactTransition_magnetization β hβ.ne' μ q 1 q.property.2]

end
end SKSharp.Scalar
