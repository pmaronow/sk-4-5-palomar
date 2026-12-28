module
public import ShortThermalReplicaBridge
public import ShortThermalArmRead
public import FourPapersCommon.ConditionalPullback

@[expose] public section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped NNReal ENNReal

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

def vectorTrialObservation (q : Level) (z : VectorDisorderBrownianSample D.N) : VectorState D.N :=
  (z.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal z)

theorem vectorTrialObservation_measurable (q : Level) : Measurable (vectorTrialObservation D q) :=
  measurable_vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal

abbrev vectorTrialTransition (q u : Level) : Kernel (VectorState D.N) (VectorState D.N) :=
  independentNoiseKernel (vectorWienerMeasure D.N)
    (vectorObserveAdvance D.profile.val D.β (oldTime D) (oldTimeBound D) q u)

set_option maxHeartbeats 1200000 in
theorem vectorTrialTransition_condExp_base {q u : Level} (hqu : q ≤ u)
    (f : VectorState D.N → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ z, ‖f z‖ ≤ C) :
    (vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s)[f ∘ vectorTrialObservation D u |
        vectorBrownianFiltration D.N (q:ℝ).toNNReal] =ᵐ[vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s]
      fun z => ∫ y, f y ∂vectorTrialTransition D q u (vectorTrialObservation D q z) := by
  let n := D.N
  let μ := D.profile.val
  let β := D.β
  let t := oldTime D
  let a := D.s
  let ν := vectorDisorderBrownianMeasure n
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  let w := fun z : VectorDisorderBrownianSample n => vectorMeasureOuterWeight μ β t a z.1
  let F := f ∘ vectorTrialObservation D u
  let Q := vectorBrownianFiltration n (q:ℝ).toNNReal
  let r := ((u:ℝ)-(q:ℝ)).toNNReal
  let _ : IsProbabilityMeasure P := vectorMeasureDisorderTilt_probability μ β t a (oldTimeBound D)
  let _ : IsFiniteMeasure (ν.withDensity (fun z => ENNReal.ofReal (w z))) :=
    inferInstanceAs (IsFiniteMeasure P)
  have hr : r ≤ vectorRestartHorizon q :=
    Real.toNNReal_mono (sub_le_sub_right u.property.2 _)
  have htime : (q:ℝ).toNNReal + r = (u:ℝ).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ q.property.1, Real.coe_toNNReal _ (sub_nonneg.mpr hqu),
      Real.coe_toNNReal _ u.property.1]
    ring
  have hbase := condExp_vectorAdditiveState_future (vectorMeasureDriftData μ β t (oldTimeBound D))
    (Real.sqrt ((1-t)*β^2)) 0 q r hr f hf C hb
  rw [htime] at hbase
  have hF : Measurable[Prod.instMeasurableSpace] F := hf.comp (vectorTrialObservation_measurable D u)
  have hi : Integrable F ν := Integrable.of_bound hF.aestronglyMeasurable C (.of_forall fun z => hb _)
  have hiP : Integrable F P := Integrable.of_bound hF.aestronglyMeasurable C (.of_forall fun z => hb _)
  have hw : StronglyMeasurable[Q] w :=
    (measurable_vectorMeasureOuterWeight μ β t a (oldTimeBound D)).stronglyMeasurable.comp_measurable
      (stronglyMeasurable_initialVectorDisorder n (q:ℝ).toNNReal).measurable
  have hwn (z) : 0 ≤ w z :=
    div_nonneg (Real.exp_pos _).le (vectorMeasureOuterPartition_pos μ β t a (oldTimeBound D)).le
  have hwm : Measurable[Prod.instMeasurableSpace] w := (hw.mono ((vectorBrownianFiltration n).le _)).measurable
  have htop : ∀ᵐ z ∂ν, ENNReal.ofReal (w z) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hwi : Integrable (w*F) ν := by
    have h := (integrable_withDensity_iff_integrable_smul' (μ := ν)
      hwm.ennreal_ofReal htop (g := F)).mp hiP
    refine h.congr (.of_forall fun z => ?_)
    change (ENNReal.ofReal (w z)).toReal • F z = w z*F z
    rw [ENNReal.toReal_ofReal (hwn z),smul_eq_mul]
  have hd := @condExp_withDensity_of_pastWeight (VectorDisorderBrownianSample n) Prod.instMeasurableSpace
    ν inferInstance Q ((vectorBrownianFiltration n).le _) w F hw hwn hi hwi inferInstance
  have hbaseP := (withDensity_absolutelyContinuous (μ := ν)
    (f := fun z => ENNReal.ofReal (w z))).ae_eq hbase
  refine hd.trans (hbaseP.trans ?_)
  filter_upwards with z
  have hm : Measurable (fun W => vectorObserveAdvance μ β t (oldTimeBound D) q u
      (vectorTrialObservation D q z,W)) :=
    (vectorObserveAdvance_measurable μ β t (oldTimeBound D) q u).comp
      (measurable_const.prodMk measurable_id)
  rw [independentNoiseKernel_apply _ _ (vectorObserveAdvance_measurable μ β t (oldTimeBound D) q u),
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with W
  change f (z.1,vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t (oldTimeBound D))
        (Real.sqrt ((1-t)*β^2)) q (vectorTrialObservation D q z,W) r) = _
  rw [show (r:ℝ) = (u:ℝ)-(q:ℝ) from Real.coe_toNNReal _ (sub_nonneg.mpr hqu)]
  rfl

set_option maxHeartbeats 650000 in
theorem vectorTrialTransition_condExp {q u : Level} (hqu : q ≤ u)
    (f : VectorState D.N → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ z, ‖f z‖ ≤ C) :
    (physicalLaw D)[fun z => f (vectorTrialObservation D u z.1) | brownianPast D q] =ᵐ[physicalLaw D]
      fun z => ∫ y, f y ∂vectorTrialTransition D q u (vectorTrialObservation D q z.1) := by
  let P := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
  let ν := physicalLaw D
  let _ : IsProbabilityMeasure P :=
    vectorMeasureDisorderTilt_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure ν :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let F := f ∘ vectorTrialObservation D u
  have hm := hf.comp (vectorTrialObservation_measurable D u)
  have hi : Integrable F P := Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun z => hb _)
  have hMP : MeasurePreserving Prod.fst ν P :=
    measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact (condExp_comp_of_measurePreserving ν P Prod.fst hMP
    (vectorBrownianFiltration D.N (q:ℝ).toNNReal) ((vectorBrownianFiltration D.N).le _) F hm hi).trans
    (hMP.quasiMeasurePreserving.ae (vectorTrialTransition_condExp_base D hqu f hf C hb))

theorem completedTransition_integral (ht : 0 < D.ρ) {q u : Level} (hqu : q ≤ u)
    (f : VectorState D.N → ℝ) (hf : Measurable f) (z : AnisotropicObservationState D.N) :
    (∫ y, f (completedState D.β (oldTime D) y) ∂anisotropicObservationTransition
      (trialCompleted D ht) D.profile.val q u z) =
      ∫ y, f y ∂vectorTrialTransition D q u (completedState D.β (oldTime D) z) := by
  rw [← integral_map (completedState_measurable D.β (oldTime D)).aemeasurable hf.aestronglyMeasurable,
    ← Kernel.map_apply _ (completedState_measurable D.β (oldTime D)),
    completed_transition_map D.profile.val D.β (oldTime D) D.positiveBeta.ne'
      (show oldTime D < 1 by unfold oldTime; linarith) q u hqu, Kernel.comap_apply]

end
end SKSharp.Thermal
