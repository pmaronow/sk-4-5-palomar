module
public import SKUpper.Marked.ComparisonJetMass
public import QuantitativeFollowup.ScalarResponseRegrouping

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SKUpper.Marked

theorem cdf_add_strictFuture_mass (D : Trial) (q : Level) :
    cdf D q + (freeMeasure D).real (Ioi q) = 1 := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have h := QuantitativeFollowup.parisiFreeMeasure_real_Ioi D.profile.val D.s hs D.profile.property q
  change (freeMeasure D).real (Ioi q) = 1 - cdf D q at h
  rw [h]
  ring

theorem addressRankMeasure_real_univ_eq {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (hk : 0 < k) : (addressRankMeasure D T).real univ = (k : ℝ)-D.s := by
  have h := (addressMass D v k T hk).2
  simp only [measureReal_def] at h ⊢
  rwa [← addressRankMeasure_map D T, Measure.map_apply
    (measurable_choiceAddress D T) MeasurableSet.univ, preimage_univ] at h

theorem strictFuture_attachment_total {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (hk : 0 < k) :
    let ω := addressRankMeasure D T
    let m := fun a => cdf D (choiceAddress D T a).2
    let tail := fun a => (freeMeasure D).real (Ioi (choiceAddress D T a).2)
    (∀ a, m a + tail a = 1) ∧ Integrable m ω ∧ Integrable tail ω ∧
      (∫ a, m a ∂ω) + (∫ a, tail a ∂ω) = (k : ℝ)-D.s := by
  intro ω m tail
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D T
  have hpair : ∀ a, m a + tail a = 1 := fun a =>
    cdf_add_strictFuture_mass D (choiceAddress D T a).2
  have htail : tail = (fun _ => 1) - m := by
    funext a
    change tail a = 1 - m a
    linarith [hpair a]
  have hm : Measurable m :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp
      (measurable_subtype_coe.comp (measurable_snd.comp (measurable_choiceAddress D T)))
  have hmi : Integrable m ω := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun a => by
      change ‖cdf D (choiceAddress D T a).2‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cdf D _ from Paper.parisiCDF_nonneg _ _)]
      exact Paper.parisiCDF_le_one _ _
  have hti : Integrable tail ω := htail ▸ (integrable_const (1:ℝ)).sub hmi
  refine ⟨hpair,hmi,hti,?_⟩
  rw [← integral_add hmi hti]
  simp_rw [hpair]
  rw [integral_const,smul_eq_mul,mul_one]
  exact addressRankMeasure_real_univ_eq D T hk

end SKUpper.Marked
