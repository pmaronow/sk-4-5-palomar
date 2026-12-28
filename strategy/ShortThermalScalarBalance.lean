module
public import ShortThermalStieltjes
public import ShortThermalSize
public import ShortThermalMatrix
public import ShortThermalBalanceAlgebra

@[expose] public section

open MeasureTheory Set Paper FRSB FourPapersCommon QuantitativeFollowup SKUpper
open scoped NNReal

namespace SKSharp.Thermal
noncomputable section

def asScalarTime (p : Paper.Overlap) : ScalarTime :=
  ⟨(p:ℝ).toNNReal, ⟨zero_le, by simpa using Real.toNNReal_mono p.property.2⟩⟩

theorem scalarPathMagnetization_eq_native (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (p : Paper.Overlap) :
    scalarPathMagnetization β μ p = scalarMagnetization β μ (asScalarTime p) := by
  funext ω
  simp only [scalarPathMagnetization, scalarMagnetization, M, jetProcess, parisiSpatialJet_one,
    asScalarTime, Real.coe_toNNReal _ p.property.1, scalarField_eq_optimalStateReal β hβ μ p]

set_option maxHeartbeats 600000 in
theorem scalarPathMagnetization_mixed (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) {p q : Paper.Overlap} (hpq : p ≤ q) :
    (∫ ω, scalarPathMagnetization β μ p ω * scalarPathMagnetization β μ q ω
      ∂canonicalBrownianMeasure) = ∫ ω, (scalarPathMagnetization β μ p ω)^2 ∂canonicalBrownianMeasure := by
  let P := canonicalBrownianMeasure
  let F := canonicalBrownianFiltration (p:ℝ).toNNReal
  let m := scalarPathMagnetization β μ
  have hM := martingale_M β hβ μ
  have hme : P[m q | F] =ᵐ[P] m p := by
    rw [show m q = scalarMagnetization β μ (asScalarTime q) from scalarPathMagnetization_eq_native β hβ μ q,
      show m p = scalarMagnetization β μ (asScalarTime p) from scalarPathMagnetization_eq_native β hβ μ p]
    exact hM.2 (asScalarTime p) (asScalarTime q)
      (show asScalarTime p ≤ asScalarTime q from Real.toNNReal_mono hpq)
  have hi : Integrable (m q) P := by
    rw [show m q = scalarMagnetization β μ (asScalarTime q) from scalarPathMagnetization_eq_native β hβ μ q]
    exact hM.integrable (asScalarTime q)
  have hp := (scalarPathMagnetization_adapted β hβ μ p).stronglyMeasurable
  have hF := canonicalBrownianFiltration.le ((p:ℝ).toNNReal)
  change (∫ ω, (m p*m q) ω ∂P) = ∫ ω, (m p ω)^2 ∂P
  rw [← integral_condExp hF (f := m p * m q)]
  apply integral_congr_ae
  filter_upwards [condExp_stronglyMeasurable_mul_of_bound hF hp hi 1
    (.of_forall fun ω => magField_bound β μ p _), hme] with ω hW hω
  rw [hW, Pi.mul_apply, hω, pow_two]

theorem imageCDF_eq_of_strict (D : Trial) (hφ : StrictMono (varianceMap D)) (p : Level) :
    Paper.parisiCDF (imageProfile D) (varianceMap D p) = cdf D p := by
  have hpre : varianceMap D ⁻¹' Iic (varianceMap D p) = Iic p := by
    ext u
    exact hφ.le_iff_le
  change ((D.profile.val : Measure Level).map (varianceMap D)).real (Iic (varianceMap D p)) =
    (D.profile.val : Measure Level).real (Iic p)
  rw [Measure.real, Measure.real, Measure.map_apply hφ.monotone.measurable measurableSet_Iic, hpre]

theorem scalar_hessian_physicalTail (D : Trial) (hφ : StrictMono (varianceMap D))
    (β : ℝ) (hβ : β ≠ 0) (q : Level) (x : ℝ) :
    Paper.parisiHessian β (imageProfile D) (varianceMap D q,x) =
      1-cdf D q*(Paper.parisiGradient β (imageProfile D) (varianceMap D q,x))^2 -
        ∫ u in Ioi q, scalarFutureVariance β (imageProfile D) (varianceMap D q)
          (varianceMap D u) x ∂freeMeasure D := by
  let a := varianceMap D q
  let V := fun u => scalarFutureVariance β (imageProfile D) a u x
  have hVm : Measurable V := by
    have hc := SKSharp.Scalar.continuous_conditionalMoment β (imageProfile D) (MvPolynomial.X 0^2)
    have harg : Continuous (fun u : Paper.Overlap => (a,u,x)) := by fun_prop
    exact (hc.comp harg).measurable
  have hφm := hφ.monotone.measurable
  have hpre : varianceMap D ⁻¹' Ioi a = Ioi q := by ext u; exact hφ.lt_iff_lt
  have hmap : ((freeMeasure D).restrict (Ioi q)).map (varianceMap D) =
      ((imageProfile D : Paper.ParisiMeasure) : Measure Level).restrict (Ioi a) := by
    rw [freeMeasure_restrict_above D q, ← hpre, ← Measure.restrict_map hφm measurableSet_Ioi]
    rfl
  have h := scalar_hessian_future_identity β hβ (imageProfile D) a x
  change Paper.parisiHessian β (imageProfile D) (a,x) =
    1-cdf D q*(Paper.parisiGradient β (imageProfile D) (a,x))^2 -
      ∫ u in Ioi q, V (varianceMap D u) ∂freeMeasure D
  rw [← integral_map hφm.aemeasurable hVm.aestronglyMeasurable, hmap]
  exact (congrArg (fun b => 1-b*(parisiGradient β (imageProfile D) (a,x))^2 -
    ∫ u in Ioi a, V u ∂(imageProfile D : Measure Level)) (imageCDF_eq_of_strict D hφ q)) ▸ h

theorem futureVariance_averaged (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {q u : Paper.Overlap} (hqu : q ≤ u) {Z : Paper.BrownianSample → ℝ}
    (hZa : Measurable[canonicalBrownianFiltration (q:ℝ).toNNReal] Z)
    {K : ℝ} (hZb : ∀ ω, ‖Z ω‖ ≤ K) :
    (∫ ω, Z ω * (scalarPathMagnetization β μ u ω)^2 ∂canonicalBrownianMeasure) =
      ∫ ω, Z ω * scalarFutureVariance β μ q u (scalarField β μ q ω) ∂canonicalBrownianMeasure := by
  let F := fun x => parisiGradient β μ (u,x)^2
  have hm : Measurable F := (lipschitzWith_parisiGradient_all β μ u).continuous.measurable.pow_const 2
  have hb (x : ℝ) : ‖F x‖ ≤ 1 := by
    unfold F
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_parisiGradient_le_one β μ _) 2).trans_eq (one_pow _)
  change (∫ ω, Z ω * F (parisiPhysicalSplitState β 0 μ u ω) ∂canonicalBrownianMeasure) = _
  rw [scalarTransition_weighted_expectation β 0 hβ μ q u hqu F hm 1 hb Z hZa K hZb]
  apply integral_congr_ae
  filter_upwards with ω
  rw [scalarFutureVariance_eq_transition β μ hqu]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in

theorem scalar_twoOrders_balance (D : Trial) (hφ : StrictMono (varianceMap D))
    (β : ℝ) (hβ : β ≠ 0) {p q : Level} (hpq : p ≤ q) :
    let μ := imageProfile D
    let m := fun z => scalarPathMagnetization β μ (varianceMap D z)
    let H := fun ω => parisiHessian β μ (varianceMap D q, scalarField β μ (varianceMap D q) ω)
    let V := fun u ω => scalarFutureVariance β μ (varianceMap D q) (varianceMap D u)
      (scalarField β μ (varianceMap D q) ω)
    let A₀ := ∫ ω, (m p ω)^2*(1-(m q ω)^2) ∂canonicalBrownianMeasure
    let B₀ := ∫ ω, m p ω*(m q ω)^3-(m p ω)^2*(m q ω)^2 ∂canonicalBrownianMeasure
    let C := fun u => ∫ ω, m p ω*m q ω*V u ω-(m p ω)^2*(m q ω)^2 ∂canonicalBrownianMeasure
    A₀ - cdf D q * B₀ - (∫ u in Ioi q, C u ∂freeMeasure D) =
      ∫ ω, m p ω*m q ω*H ω ∂canonicalBrownianMeasure := by
  intro μ m H V A₀ B₀ C
  let ν := (freeMeasure D).restrict (Ioi q)
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((freeMeasure D).restrict (Ioi q)))
  let P := canonicalBrownianMeasure
  let a := cdf D q
  let K := FRSB.uniformPolynomialMomentBound β (MvPolynomial.X 0^2)
  have hν : ν.real univ = 1-a := by
    simpa only [ν, measureReal_restrict_apply_univ] using freeMeasure_tailMass D q
  have hm (r : Level) : Measurable (m r) :=
    (scalarPathMagnetization_adapted β hβ μ (varianceMap D r)).mono
      (canonicalBrownianFiltration.le _) le_rfl
  have hb (r : Level) (ω : Paper.BrownianSample) : |m r ω| ≤ 1 :=
    magField_bound β μ (varianceMap D r) _
  have hVm : Measurable (fun z : Level × Paper.BrownianSample => V z.1 z.2) := by
    let a' := varianceMap D q
    let Xq := scalarField β μ a'
    have hstate : Measurable Xq :=
      (measurable_parisiPhysicalSplitState_past β 0 hβ μ a').mono
        (canonicalBrownianFiltration.le _) le_rfl
    have hmap : Measurable (varianceMap D) := hφ.monotone.measurable
    have hl : Measurable (fun z : Level × Paper.BrownianSample => varianceMap D z.1) :=
      hmap.comp measurable_fst
    have hr : Measurable (fun z : Level × Paper.BrownianSample => Xq z.2) :=
      hstate.comp measurable_snd
    let arg : Level × Paper.BrownianSample → Level × Level × ℝ := fun z => (a',varianceMap D z.1,Xq z.2)
    have ha : Measurable arg := measurable_const.prodMk (hl.prodMk hr)
    change Measurable ((fun w : Level × Level × ℝ =>
      SKSharp.Scalar.conditionalMoment β μ (MvPolynomial.X 0^2) w.1 w.2.1 w.2.2) ∘ arg)
    exact (SKSharp.Scalar.continuous_conditionalMoment β μ (MvPolynomial.X 0^2)).measurable.comp ha
  have hbV (u : Level) (ω : Paper.BrownianSample) : |V u ω| ≤ K :=
    SKSharp.Scalar.conditionalMoment_bound β μ (MvPolynomial.X 0^2) _ _ _
  have htail (ω : Paper.BrownianSample) : H ω = 1-a*(m q ω)^2-∫ u, V u ω ∂ν :=
    scalar_hessian_physicalTail D hφ β hβ q (scalarField β μ (varianceMap D q) ω)
  have hmix : (∫ ω, m p ω*m q ω ∂P) = ∫ ω, (m p ω)^2 ∂P :=
    scalarPathMagnetization_mixed β hβ μ (hφ.monotone hpq)
  exact twoOrders_balance_integral ν P hν (hm p) (hm q) (hb p) (hb q) hVm hbV htail hmix

end
end SKSharp.Thermal
