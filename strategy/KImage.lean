module
public import Prepared
public import FourPapersCommon.CouplingCDFL1
public import FourPapersCommon.CDFDistanceTriangle
public import FourPapersCommon.L2ObservableBound
public import QuantitativeFollowup.FreeMeasureContact

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper FourPapersCommon QuantitativeFollowup
open scoped ENNReal

namespace SKSharp
noncomputable section

open Scalar

theorem clock_sub_le (D : Trial) (hρ : 0 < D.ρ) (x : ℝ) :
    |clock D D.profile x - x| ≤ |realMean D D.profile x - x| := by
  have hb := blendRange D hρ
  unfold clock
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hb.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hb.2.le

private theorem trial_realMean_at (D : Trial) (z : Level) :
    realMean D D.profile z = expectedSelfOverlap D z := by
  unfold realMean
  rw [projIcc_of_mem _ z.property]
  rfl

theorem clock_square_le_localMoment (D : Trial) (hρ : 0 < D.ρ) (z : Level) :
    (clock D D.profile z - z)^2 ≤ localMoment D z := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (clock_sub_le D hρ z) 2
  rw [sq_abs,sq_abs,trial_realMean_at] at hs
  exact hs.trans (pointError D D.profile hρ z)

private theorem varianceMap_clock_ae (D : Trial) (hd : VarianceMapDomain D) :
    Measurable (varianceMap D) ∧
      ∀ᵐ z ∂(D.profile.val : Measure Level), (varianceMap D z : ℝ) = clock D D.profile z := by
  obtain ⟨hmean,hmap,hm⟩ := varianceMapBasic_of_deps
    W.K_S_VarianceMapBasic_extension_8302e257f5f6.main D hd
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,by linarith [D.floorRange.2]⟩
  refine ⟨hm, ?_⟩
  rw [← root_add_parisiFreeMeasure D.profile.val D.s hs D.profile.property,ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    apply (ae_dirac_iff (measurableSet_eq_fun (measurable_subtype_coe.comp hm)
      ((clockCont D D.profile).measurable.comp measurable_subtype_coe))).mpr
    change (varianceMap D 0 : ℝ) = clock D D.profile 0
    rw [clockZero,hmap]
    simp [extendedMean,clockAnchors,anchorMean]
  · have hf : ∀ᵐ z ∂freeMeasure D, z ∈ freeSupport D := Measure.support_mem_ae
    filter_upwards [hf] with z hz
    rw [hmap,hmean z hz,clock,trial_realMean_at,blend]
    have hN : (1:ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
    have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
    have ha : 0 ≤ incidentVariance D := by unfold incidentVariance; positivity
    have hc : 0 < fieldSpeed D.β D.ρ := by
      unfold fieldSpeed
      exact mul_pos (sq_pos_of_pos D.positiveBeta) hd.1
    have hv : 0 < scalarSpeed D := add_pos_of_pos_of_nonneg hc ha
    field_simp [hv.ne']
    unfold scalarSpeed
    ring

theorem imageCDFDistance_le_defect (D : Trial) (hd : VarianceMapDomain D) :
    Paper.parisiCDFDistance (imageProfile D) D.profile.val ≤ Real.sqrt (defect D) := by
  obtain ⟨hm,hae⟩ := varianceMap_clock_ae D hd
  let μ : Measure Level := D.profile.val
  let T : Level → Level × Level := fun z => (varianceMap D z,z)
  let P := μ.map T
  have hT : Measurable T := hm.prodMk measurable_id
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr
    (inferInstanceAs (IsProbabilityMeasure (D.profile.val : Measure Level)))
  have hfst : P.map Prod.fst = (imageProfile D : Measure Level) := by
    unfold P
    rw [Measure.map_map measurable_fst hT]
    rfl
  have hsnd : P.map Prod.snd = μ := by
    unfold P
    rw [Measure.map_map measurable_snd hT]
    exact Measure.map_id
  have hcouple := parisiCDFDistance_le_coupling (imageProfile D) D.profile.val P hfst hsnd
  have hdism : Measurable (fun z : Level × Level => |(z.1:ℝ)-(z.2:ℝ)|) :=
    ((measurable_subtype_coe.comp measurable_fst).sub
      (measurable_subtype_coe.comp measurable_snd)).abs
  rw [integral_map hT.aemeasurable hdism.aestronglyMeasurable] at hcouple
  let f (z : Level) := clock D D.profile z-z
  have hf : Continuous f :=
    ((clockCont D D.profile).comp continuous_subtype_val).sub continuous_subtype_val
  have hf2 : Continuous (fun z : Level => f z ^ 2) := hf.pow 2
  have : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hdiff : (∫ z, |((T z).1:ℝ)-((T z).2:ℝ)| ∂μ) = ∫ z, |f z| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    change |(varianceMap D z:ℝ)-z| = _
    rw [hz]
  have hi : Integrable (fun z => f z ^ 2) μ := by
    simpa only [IntegrableOn,Measure.restrict_univ] using
      hf2.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,by linarith [D.floorRange.2]⟩
  have h0 : f 0 = 0 := by simp [f,clockZero]
  have hsq : (∫ z, f z ^ 2 ∂μ) ≤ defect D := by
    change (∫ z, f z ^ 2 ∂(D.profile.val : Measure Level)) ≤ _
    have hsplit := integral_root_add_free D.profile.val D.s hs D.profile.property _ hf2
    rw [hsplit]
    change D.s*(f 0)^2 + (∫ z, f z^2 ∂freeMeasure D) ≤ defect D
    rw [h0,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    have hip : Integrable (fun z => f z ^ 2) (freeMeasure D) := by
      simpa only [IntegrableOn,Measure.restrict_univ] using
        hf2.continuousOn.integrableOn_compact (μ := freeMeasure D) isCompact_univ
    exact integral_mono hip (localMoment_integrable D hd.1 _) (clock_square_le_localMoment D hd.1)
  have hLp := (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr hi
  refine hcouple.trans ?_
  change (∫ z, |((T z).1:ℝ)-((T z).2:ℝ)| ∂μ) ≤ _
  rw [hdiff]
  exact (integral_abs_le_sqrt_square f hLp).trans (Real.sqrt_le_sqrt hsq)

theorem Tiling.taps_bound {β L δ M : ℝ} {J : Core β} {m : ℕ} {l : Fin m → ℝ}
    (d : Tiling J l L) (hm : ShapeBound M) (hδ : 0 ≤ δ) (v : Fin m → Bool) (z : ℝ) :
    |taps l L δ v z| ≤ M*δ*L := by
  by_cases h : ∃ i, z ∈ Ioo (l i) (l i+L)
  · obtain ⟨i,hi⟩ := h
    rw [d.one v i (bandSubset _ d.length (Ioo_subset_Icc_self hi)),pulse,
      abs_mul,abs_mul,abs_mul,absSign,one_mul,abs_of_nonneg hδ,abs_of_pos d.length]
    have hsize : |cutShape ((z-l i)/L)| ≤ M :=
      hm.size _ ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    calc
      _ ≤ δ*L*M := mul_le_mul_of_nonneg_left hsize (mul_nonneg hδ d.length.le)
      _ = _ := by ring
  · push Not at h
    rw [tapsZero d.length v h,abs_zero]
    exact mul_nonneg (mul_nonneg hm.pos.le hδ) d.length.le

theorem Design.cdf_core_bound {β B M L δ R : ℝ} {J : Core β} {m : ℕ} {l : Fin m → ℝ}
    {D : Trial} (d : Design D J l B M L δ R) (hδ : 0 ≤ δ) (v : Fin m → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) l L δ v) (z : ℝ) (hz : z ∈ Icc J.a J.c) :
    |Paper.parisiCDF D.profile.val z-equilibrium β z| ≤ M*δ*L := by
  rw [hf z (Ioo_subset_Icc_self (J.inside hz)),d.smoothEq z hz,add_sub_cancel_left]
  exact Tiling.taps_bound d.tiling d.shape hδ v z

theorem Design.cdf_top {β B M L δ R : ℝ} {J : Core β} {m : ℕ} {l : Fin m → ℝ}
    {D : Trial} (d : Design D J l B M L δ R) (v : Fin m → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) l L δ v) :
    Paper.parisiCDF D.profile.val J.q = 1 := by
  rw [hf _ (Ioo_subset_Icc_self J.top),J.spreadAt (floorBound D).2 d.spread le_rfl,
    d.tiling.off v (fun hz => J.interior.not_gt hz.2),add_zero]

theorem Design.profileCDFDistance {β B M L δ R : ℝ} {J : Core β} {m : ℕ} {l : Fin m → ℝ}
    {D : Trial} (d : Design D J l B M L δ R) (hδ : 0 ≤ δ) (v : Fin m → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) l L δ v) :
    Paper.parisiCDFDistance D.profile.val (FRSB.parisiMinimizer β 0) ≤ D.s + R + M*δ*L := by
  let S := Ioc (J.q-R) J.q
  let V := volume.restrict (Ioc (0 : ℝ) 1)
  have hs := (floorBound D).2
  have hmeas : MeasurableSet S := measurableSet_Ioc
  have hbound (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) :
      |J.spreadCDF D.s R z - equilibrium β z| ≤ D.s + S.indicator (fun _ => (1:ℝ)) z := by
    by_cases h : z ∈ S
    · rw [indicator_of_mem h]
      have hle := (J.spreadMono d.hot D.s d.spread hz.2).trans_eq
        (J.spreadAt hs d.spread J.top.2.le)
      have hge := (le_max_right D.s (equilibrium β z)).trans
        (J.spreadAbove d.hot hs d.spread hz.1.le)
      have he : 0 ≤ equilibrium β z := Paper.parisiCDF_nonneg _ _
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith only [hle,he,D.floorRange.1]
    · rw [indicator_of_notMem h,add_zero]
      by_cases hlow : z ≤ J.q-R
      · rw [J.spreadBefore d.hot D.s d.spread hz.1.le hlow]
        exact clip D.floorRange.1.le β z
      · have htop : J.q ≤ z := by
          have hn := fun hz' : z ≤ J.q => h ⟨lt_of_not_ge hlow,hz'⟩
          exact (lt_of_not_ge hn).le
        rw [J.spreadAt hs d.spread htop,J.tail htop,sub_self,abs_zero]
        exact D.floorRange.1.le
  have hconst : Integrable (fun _ : ℝ => D.s + M*δ*L) V := integrable_const _
  have hind : Integrable (S.indicator (fun _ => (1:ℝ))) V := (integrable_const _).indicator hmeas
  have hi : Integrable (fun z => |Paper.parisiCDF D.profile.val z-equilibrium β z|) V :=
    (Paper.parisiCDF_abs_diff_intervalIntegrable _ _ 0 1).1
  have hm : V.real univ = 1 := by
    unfold V
    rw [measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have hS : V.real S ≤ R := by
    unfold V
    rw [measureReal_restrict_apply hmeas]
    refine (measureReal_mono (inter_subset_left : S ∩ Ioc (0:ℝ) 1 ⊆ S)
      (show volume S ≠ ∞ from measure_Ioc_lt_top.ne)).trans_eq ?_
    unfold S
    rw [Real.volume_real_Ioc_of_le (sub_le_self _ d.spread.le)]
    ring
  unfold Paper.parisiCDFDistance
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ z, |Paper.parisiCDF D.profile.val z-equilibrium β z| ∂V) ≤ _
  have hh := integral_mono_ae hi (hconst.add hind) (ae_restrict_of_forall_mem measurableSet_Ioc
    (fun z hz => by
      have hp := Tiling.taps_bound d.tiling d.shape hδ v z
      have hb := hbound z hz
      change |Paper.parisiCDF D.profile.val z-equilibrium β z| ≤
        D.s + M*δ*L + S.indicator (fun _ => (1:ℝ)) z
      rw [hf z (Ioc_subset_Icc_self hz)]
      calc
        _ = |(J.spreadCDF D.s R z-equilibrium β z)+taps l L δ v z| := by congr 1; ring
        _ ≤ _ := ((abs_add_le _ _).trans (add_le_add hb hp)).trans_eq (by ring)))
  simp only [Pi.add_apply] at hh
  rw [integral_add hconst hind,integral_const,hm,one_smul,integral_indicator hmeas,
    setIntegral_const,smul_eq_mul,mul_one] at hh
  linarith only [hh,hS]

theorem Design.imageCDFDistance {β B M L δ R : ℝ} {J : Core β} {m : ℕ} {l : Fin m → ℝ}
    {D : Trial} (d : Design D J l B M L δ R) (hδ : 0 ≤ δ) (hρ : 0 < D.ρ) (v : Fin m → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) l L δ v) :
    Paper.parisiCDFDistance (imageProfile D) (FRSB.parisiMinimizer β 0) ≤
      Real.sqrt (defect D) + (D.s + R + M*δ*L) :=
  (parisiCDFDistance_triangle _ D.profile.val _).trans
    (add_le_add (imageCDFDistance_le_defect D ⟨hρ,(d.law v hf).1⟩) (d.profileCDFDistance hδ v hf))

theorem Design.imageCDF_core_bound {β B M L δ R : ℝ} {J : Core β} {m : ℕ} {l : Fin m → ℝ}
    {D : Trial} (d : Design D J l B M L δ R) (hδ : 0 ≤ δ) (hρ : 0 < D.ρ) (v : Fin m → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) l L δ v)
    {z : ℝ} (hz : z ∈ Icc J.a J.c) (hclock : clock D D.profile z ∈ Icc J.a J.c) :
    |Paper.parisiCDF (imageProfile D) (clock D D.profile z) - equilibrium β (clock D D.profile z)| ≤
      M*δ*L + J.H*|realMean D D.profile z-z| := by
  have h := clockCDF D D.profile ⟨hρ,(d.law v hf).1⟩ z
  change Paper.parisiCDF (imageProfile D) (clock D D.profile z) = Paper.parisiCDF D.profile.val z at h
  rw [h]
  refine (abs_sub_le (Paper.parisiCDF D.profile.val z) (equilibrium β z) _).trans ?_
  have hl := J.lip _ hclock _ hz
  rw [abs_sub_comm z (clock D D.profile z)] at hl
  exact add_le_add (d.cdf_core_bound hδ v hf z hz)
    (hl.trans (mul_le_mul_of_nonneg_left (clock_sub_le D hρ z) J.bound.le))

end
end SKSharp
