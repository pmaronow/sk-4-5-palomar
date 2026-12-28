module
public import ShortThermalRetainedArithmetic
public import ShortThermalMatrixReadout
public import ShortThermalTraceReadout

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped Classical NNReal

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem spinCovariance_entry_measurable (D : Trial) (p : Level) (i j : Fin D.N) :
    Measurable (fun z : Sample D => spinCovariance D p z.1 i j) := by
  let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) p
  have hs := (measurable_uncurry_vectorMeasureState (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D)).comp ((measurable_const (a := (p:ℝ).toNNReal)).prodMk
      (measurable_fst : Measurable (fun z : Sample D => z.1)))
  have hW (σ : Configuration D.N) : Measurable (fun z : Sample D => restartSpinWeight D p z.1 σ) :=
    ((K.measurable_coe (measurableSet_singleton σ)).comp
      ((measurable_fst.fst : Measurable (fun z : Sample D => z.1.1)).prodMk hs)).ennreal_toReal
  unfold spinCovariance
  exact (Finset.measurable_sum _ fun σ _ => (hW σ).const_mul (Paper.spinSign (σ i)*Paper.spinSign (σ j))).sub
    ((meanComponent_measurable D p i).mul (meanComponent_measurable D p j))

theorem expectedFutureCovariance_joint_measurable (D : Trial) (p : Level) (i j : Fin D.N) :
    Measurable (fun z : Level × Sample D => expectedFutureCovariance D p z.1 z.2 i j) := by
  have hf (w : Field D.N) : Measurable (fun z : Level × Sample D =>
      vectorMeasureExpectedFutureCovariance D.profile.val D.β (oldTime D) D.s p (oldTimeBound D) z.1 w z.2.1) := by
    unfold vectorMeasureExpectedFutureCovariance
    apply Measurable.sub
    · exact ((stronglyMeasurable_condExp.mono ((vectorBrownianFiltration D.N).le _)).measurable.comp
        (measurable_fst.comp measurable_snd))
    · have hm : Measurable (fun z : Level × VectorDisorderBrownianSample D.N =>
          vectorPastMeanSquareKernel D.profile.val D.β (oldTime D) D.s p (oldTimeBound D) z.1 w z.2) :=
        (measurable_uncurry_vectorPastMeanSquareKernel D.profile.val D.β (oldTime D) D.s p (oldTimeBound D) w).mono
          (sup_le_sup le_rfl (MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).le _))) le_rfl
      exact hm.comp (measurable_fst.prodMk measurable_snd.fst)
  unfold expectedFutureCovariance vectorMeasureExpectedFutureCovarianceMatrix
  exact ((hf _).sub (hf _)).sub (hf _) |>.div_const 2

theorem armCovariance_old_measurable (D : Trial) (p : Level) (i j : Fin D.N) :
    Measurable (fun z => armCovariance D p none z i j) := by
  simpa only [armCovariance,sub_zero] using spinCovariance_entry_measurable D p i j

theorem armCovariance_fresh_joint_measurable (D : Trial) (p : Level) (i j : Fin D.N) :
    Measurable (fun z : Level × Sample D => armCovariance D p (some z.1) z.2 i j) :=
  ((spinCovariance_entry_measurable D p i j).comp measurable_snd).sub
    (expectedFutureCovariance_joint_measurable D p i j)

theorem spinCovariance_entry_bound_ae (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) (i j : Fin D.N) :
    ∀ᵐ z ∂physicalLaw D, ‖spinCovariance D p z.1 i j‖ ≤ 2 := by
  have he := (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D)).quasiMeasurePreserving.ae
      (vectorMeasureSpinCovariance_entry_bound (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p)
  filter_upwards [he,covariance_ae_eq_native D hN ht p] with z hB hZ
  rw [Real.norm_eq_abs,hZ]
  exact hB i j

theorem armCovariance_bound_ae (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level)
    (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) (i j : Fin D.N) :
    ∀ᵐ z ∂physicalLaw D, ‖armCovariance D p U z i j‖ ≤ 4 := by
  have hP := spinCovariance_entry_bound_ae D hN ht p i j
  cases U with
  | none => exact hP.mono fun z hz => by simpa only [armCovariance,sub_zero] using hz.trans (by norm_num : (2:ℝ) ≤ 4)
  | some u =>
    let P := physicalLaw D
    let m := brownianPast D p
    let F (z : Sample D) := spinCovariance D u z.1 i j
    let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
    have hF := spinCovariance_entry_bound_ae D hN ht u i j
    have hFi : Integrable F P := Integrable.of_bound (spinCovariance_entry_measurable D u i j).aestronglyMeasurable _ hF
    have hu := condExp_mono hFi (integrable_const (2:ℝ)) (hF.mono fun z hz => (abs_le.mp hz).2) (m := m)
    have hl := condExp_mono (integrable_const (-2:ℝ)) hFi (hF.mono fun z hz => (abs_le.mp hz).1) (m := m)
    have hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
    rw [condExp_const hm] at hu hl
    have he := futureCovariance_condExp D hN ht (hU u rfl) i j
    filter_upwards [hP,hu,hl,he] with z hz zU zL hE
    change ‖spinCovariance D p z.1 i j-expectedFutureCovariance D p u z i j‖ ≤ 4
    have hb : ‖expectedFutureCovariance D p u z i j‖ ≤ 2 := by
      rw [← hE,Real.norm_eq_abs]
      exact abs_le.mpr ⟨zL,zU⟩
    exact (norm_sub_le _ _).trans (by linarith only [hz,hb])

def retainedClip (p : Level) (U : Option Level) : Option Level := U.map (max p)

theorem retainedClip_mem (p : Level) (U : Option Level) : ∀ u ∈ retainedClip p U, p ≤ u := by
  intro u hu
  obtain ⟨v,_,rfl⟩ := Option.mem_map.mp hu
  exact le_max_left _ _

theorem retainedClip_eq (p : Level) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) : retainedClip p U = U := by
  cases U with
  | none => rfl
  | some u => simp only [retainedClip,Option.map_some,max_eq_right (hU u rfl)]

def retainedLong (D : Trial) (p : Level) (H : Sample D → ℝ) (U : Option Level) : ℝ :=
  ∫ z, H z*armLongitudinalRead D p (retainedClip p U) z ∂physicalLaw D

def retainedTrace (D : Trial) (p : Level) (H : Sample D → ℝ) (U V : Option Level) : ℝ :=
  ∫ z, H z*armTraceRead D p (retainedClip p U) (retainedClip p V) z ∂physicalLaw D

theorem retainedArm_fresh_measurable (D : Trial) (p : Level) (i j : Fin D.N) :
    Measurable (fun z : Level × Sample D => armCovariance D p (retainedClip p (some z.1)) z.2 i j) :=
  (armCovariance_fresh_joint_measurable D p i j).comp
    ((measurable_const.max measurable_fst).prodMk measurable_snd)

theorem retainedArm_section_measurable (D : Trial) (p : Level) (U : Option Level) (i j : Fin D.N) :
    Measurable (fun z => armCovariance D p (retainedClip p U) z i j) := by
  cases U with
  | none => exact armCovariance_old_measurable D p i j
  | some u =>
    let m : Sample D → Level × Sample D := fun z => (u,z)
    change Measurable ((fun z : Level×Sample D => armCovariance D p (retainedClip p (some z.1)) z.2 i j) ∘ m)
    exact (retainedArm_fresh_measurable D p i j).comp (measurable_const.prodMk measurable_id : Measurable m)

theorem retainedArm_bound (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) (U : Option Level) :
    ∀ᵐ z ∂physicalLaw D, ∀ i j, ‖armCovariance D p (retainedClip p U) z i j‖ ≤ 4 := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  exact armCovariance_bound_ae D hN ht p _ (retainedClip_mem p U) i

end
end SKSharp.Thermal
