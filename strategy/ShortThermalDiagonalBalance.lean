module
public import ShortThermalCoefficientRegularity
public import ShortThermalScalarGap
public import ShortThermalForkAlgebra

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup Paper FRSB

namespace SKSharp.Thermal
noncomputable section

def coefficientSameOld (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level) : ℝ :=
  ∫ ω, parisiHessian β μ (p,scalarField β μ p ω)*(1-2*(scalarPathMagnetization β μ p ω)^2)
    ∂canonicalBrownianMeasure

set_option maxHeartbeats 1850000 in
set_option backward.isDefEq.respectTransparency false in
theorem sameLevel_scalar_balance (D : Trial) (hφ : StrictMono (varianceMap D))
    (β : ℝ) (hβ : β ≠ 0) (p : Level) :
    coefficientSameOld β (imageProfile D) (varianceMap D p) -
      (∫ u in Ioi p, coefficientSameFuture β (imageProfile D) (varianceMap D p) (varianceMap D u)
        ∂freeMeasure D) =
      scalarDiagonalCoefficient β (imageProfile D) (varianceMap D p) (cdf D p) := by
  let μ := imageProfile D
  let q := varianceMap D p
  let ν := (freeMeasure D).restrict (Ioi p)
  let P := canonicalBrownianMeasure
  let x := scalarField β μ q
  let m := scalarPathMagnetization β μ q
  let h := fun ω => parisiHessian β μ (q,x ω)
  let V := fun u ω => scalarFutureVariance β μ q (varianceMap D u) (x ω)
  let f := fun ω => h ω*(1-2*(m ω)^2)
  let g := fun u ω => h ω*(V u ω-2*(m ω)^2)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hqM : Measurable (fun ω : Paper.BrownianSample => (q,ω)) :=
    measurable_const.prodMk measurable_id
  have hmM : Measurable m := (scalarMag_joint_measurable β hβ μ).comp hqM
  have hHM : Measurable h := (scalarHessian_joint_measurable β hβ μ).comp hqM
  have hV : Measurable (fun z : Level × Paper.BrownianSample => V z.1 z.2) := by
    have hl : Measurable (fun z : Level × Paper.BrownianSample => varianceMap D z.1) :=
      hφ.monotone.measurable.comp measurable_fst
    have hr : Measurable (fun z : Level × Paper.BrownianSample => x z.2) :=
      (scalarField_path_measurable β hβ μ q).comp measurable_snd
    let arg : Level × Paper.BrownianSample → Level × Level × ℝ := fun z => (q,varianceMap D z.1,x z.2)
    have ha : Measurable arg := measurable_const.prodMk (hl.prodMk hr)
    change Measurable ((fun w : Level × Level × ℝ =>
      SKSharp.Scalar.conditionalMoment β μ (MvPolynomial.X 0^2) w.1 w.2.1 w.2.2) ∘ arg)
    exact (SKSharp.Scalar.continuous_conditionalMoment β μ (MvPolynomial.X 0^2)).measurable.comp ha
  have hMb (ω : Paper.BrownianSample) : ‖m ω‖^2 ≤ 1 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_parisiGradient_le_one β μ _) 2).trans_eq (one_pow _)
  have hHb (ω : Paper.BrownianSample) : ‖h ω‖ ≤ 1 := norm_parisiHessian_le_one_all β μ _
  have gM : Measurable (fun z : Level × Paper.BrownianSample => g z.1 z.2) :=
    (hHM.comp measurable_snd).mul (hV.sub (((hmM.pow_const 2).const_mul 2).comp measurable_snd))
  have hf : Integrable f P := by
    apply Integrable.of_bound (hHM.mul (measurable_const.sub ((hmM.pow_const 2).const_mul 2))).aestronglyMeasurable 3
    filter_upwards with ω
    change ‖h ω*(1-2*(m ω)^2)‖ ≤ 3
    rw [norm_mul]
    have hb : ‖1-2*(m ω)^2‖ ≤ 3 := (norm_sub_le _ _).trans (by
      simp only [norm_one,norm_mul,norm_pow,Real.norm_ofNat]
      linarith only [hMb ω])
    exact (mul_le_mul (hHb ω) hb (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hvb (u : Level) (hu : u ∈ Ioi p) (ω : Paper.BrownianSample) : ‖V u ω‖ ≤ 1 := by
    have hb := scalarFutureVariance_between β μ (hφ.monotone hu.le) (x ω)
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  have hiG : Integrable (fun z : Level × Paper.BrownianSample => g z.1 z.2) (ν.prod P) := by
    apply Integrable.of_bound gM.aestronglyMeasurable 3
    refine (Measure.ae_prod_iff_ae_ae ?_).2 ?_
    · exact measurableSet_le gM.norm measurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    filter_upwards with ω
    change ‖h ω*(V u ω-2*(m ω)^2)‖ ≤ 3
    rw [norm_mul]
    have hb : ‖V u ω-2*(m ω)^2‖ ≤ 3 := (norm_sub_le _ _).trans (by
      simp only [norm_mul,norm_pow,Real.norm_ofNat]
      linarith only [hMb ω,hvb u hu ω])
    exact (mul_le_mul (hHb ω) hb (norm_nonneg _) zero_le_one).trans (by norm_num)
  have he (ω : Paper.BrownianSample) :
      f ω-(∫ u, g u ω ∂ν) = h ω*(h ω - cdf D p*(m ω)^2) := by
    have hVi : Integrable (fun u => V u ω) ν :=
      Integrable.of_bound (hV.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1 <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact hvb u hu ω
    have htail := scalar_hessian_physicalTail D hφ β hβ p (x ω)
    have mass : ν.real univ = 1 - cdf D p := by
      change ((freeMeasure D).restrict (Ioi p)).real univ = _
      rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,freeMeasure_tailMass]
    have hr := atSplit_signedArm ν (cdf D p) (m ω) (h ω) 1 (fun u => V u ω) (fun _ => 0)
      mass htail hVi (by simp only [mul_zero]; exact integrable_zero _ _ _)
    simpa only [sub_zero,mul_one,mul_zero,integral_zero,add_zero,f,g] using hr
  have hh : (∫ ω, f ω ∂P) - (∫ u, ∫ ω, g u ω ∂P ∂ν) =
      ∫ ω, h ω*(h ω-cdf D p*(m ω)^2) ∂P := by
    rw [integral_integral_swap hiG, ← integral_sub hf hiG.integral_prod_right]
    exact integral_congr_ae (.of_forall he)
  refine hh.trans ?_
  unfold scalarDiagonalCoefficient
  apply integral_congr_ae
  filter_upwards with ω
  unfold h x m scalarPathMagnetization
  rw [scalarField_eq_optimalStateReal β hβ μ q ω, C_eq_hessian]
  simp only [M,jetProcess,parisiSpatialJet_one]
  ring

end
end SKSharp.Thermal
