module
public import SKUpper.Statements.I.ProfileContinuity
public import SKUpper.Statements.I.QuantileTangentParts

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SKUpper

def qClamp (θ : ℝ) : ℝ := max 0 (min 1 θ)

theorem qClamp_mem (θ : ℝ) : qClamp θ ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem qClamp_of_mem {θ : ℝ} (h : θ ∈ Icc (0:ℝ) 1) : qClamp θ = θ := by
  unfold qClamp
  rw [min_eq_right h.2, max_eq_right h.1]

theorem qClamp_zero : qClamp 0 = 0 := qClamp_of_mem ⟨le_rfl, zero_le_one⟩

theorem qClamp_one : qClamp 1 = 1 := qClamp_of_mem ⟨zero_le_one, le_rfl⟩

def mixR (μ₀ μ₁ : Paper.ParisiMeasure) (θ u : ℝ) : ℝ :=
  (1 - qClamp θ) * QuantitativeFollowup.parisiQuantile μ₀ u +
    qClamp θ * QuantitativeFollowup.parisiQuantile μ₁ u

theorem mixR_mem (μ₀ μ₁ : Paper.ParisiMeasure) (θ u : ℝ) : mixR μ₀ μ₁ θ u ∈ Icc (0:ℝ) 1 := by
  have h0 := QuantitativeFollowup.parisiQuantile_mem μ₀ u
  have h1 := QuantitativeFollowup.parisiQuantile_mem μ₁ u
  have hc := qClamp_mem θ
  unfold mixR
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hc.2) h0.1, mul_nonneg hc.1 h1.1]
  · nlinarith [mul_le_mul_of_nonneg_left h0.2 (sub_nonneg.2 hc.2),
      mul_le_mul_of_nonneg_left h1.2 hc.1]

def mixOv (μ₀ μ₁ : Paper.ParisiMeasure) (θ u : ℝ) : Paper.Overlap :=
  ⟨mixR μ₀ μ₁ θ u, mixR_mem μ₀ μ₁ θ u⟩

theorem mixR_monotoneOn (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) :
    MonotoneOn (fun u => mixR μ₀ μ₁ θ u) (Ioc (0:ℝ) 1) := by
  intro u _ v _ huv
  have hc := qClamp_mem θ
  have h0 := QuantitativeFollowup.parisiQuantile_monotone μ₀ huv
  have h1 := QuantitativeFollowup.parisiQuantile_monotone μ₁ huv
  unfold mixR
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hc.2),
    mul_le_mul_of_nonneg_left h1 hc.1]

theorem measurable_mixR (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) : Measurable (mixR μ₀ μ₁ θ) := by
  unfold mixR
  exact (measurable_const.mul (QuantitativeFollowup.parisiQuantile_measurable μ₀)).add
    (measurable_const.mul (QuantitativeFollowup.parisiQuantile_measurable μ₁))

theorem measurable_mixOv (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) :
    Measurable (mixOv μ₀ μ₁ θ) :=
  (measurable_mixR μ₀ μ₁ θ).subtype_mk

theorem mixOv_val (μ₀ μ₁ : Paper.ParisiMeasure) (θ u : ℝ) :
    ((mixOv μ₀ μ₁ θ u : Paper.Overlap) : ℝ) = mixR μ₀ μ₁ θ u := rfl

theorem poq_val (μ : Paper.ParisiMeasure) (u : ℝ) :
    ((QuantitativeFollowup.parisiOverlapQuantile μ u : Paper.Overlap) : ℝ) =
      QuantitativeFollowup.parisiQuantile μ u := rfl

theorem cdf_eq_unit (g : ℝ → Paper.Overlap) (hg : Measurable g) (P : Paper.ParisiMeasure)
    (hP : (P : Measure Paper.Overlap) = QuantitativeFollowup.unitQuantileLaw.map g) (x : ℝ) :
    Paper.parisiCDF P x = (QuantitativeFollowup.unitQuantileLaw {u | (g u : ℝ) ≤ x}).toReal := by
  have hm : MeasurableSet {t : Paper.Overlap | (t : ℝ) ≤ x} :=
    measurable_subtype_coe measurableSet_Iic
  unfold Paper.parisiCDF
  rw [hP, Measure.map_apply hg hm]
  rfl

theorem quantile_of_map (g : ℝ → Paper.Overlap) (hg : Measurable g)
    (hmono : MonotoneOn (fun u => (g u : ℝ)) (Ioc (0:ℝ) 1))
    (P : Paper.ParisiMeasure)
    (hP : (P : Measure Paper.Overlap) = QuantitativeFollowup.unitQuantileLaw.map g) :
    ∀ᵐ u ∂QuantitativeFollowup.unitQuantileLaw,
      QuantitativeFollowup.parisiQuantile P u = (g u : ℝ) := by

  have hA : ∀ u ∈ Ioc (0:ℝ) 1, QuantitativeFollowup.parisiQuantile P u ≤ (g u : ℝ) := by
    intro u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩
    rw [QuantitativeFollowup.parisiQuantile_le_iff P u (g u : ℝ) (g u).2,
      QuantitativeFollowup.quantileLevel_eq hu', cdf_eq_unit g hg P hP]
    have hsub : Ioc (0:ℝ) u ⊆ {v : ℝ | (g v : ℝ) ≤ (g u : ℝ)} := by
      intro v hv
      exact hmono ⟨hv.1, hv.2.trans hu.2⟩ hu hv.2
    have hmeasure : ENNReal.ofReal u ≤
        QuantitativeFollowup.unitQuantileLaw {v : ℝ | (g v : ℝ) ≤ (g u : ℝ)} := by
      calc ENNReal.ofReal u = QuantitativeFollowup.unitQuantileLaw (Ioc 0 u) := by
            rw [QuantitativeFollowup.unitQuantileLaw, Measure.restrict_apply measurableSet_Ioc,
              inter_eq_left.mpr (Ioc_subset_Ioc_right hu.2), Real.volume_Ioc, sub_zero]
        _ ≤ _ := measure_mono hsub
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hmeasure

  have hC : ∀ u ∈ Ioc (0:ℝ) 1, ∀ x : ℝ, (g u : ℝ) > x → Paper.parisiCDF P x ≤ u := by
    intro u hu x hx
    rw [cdf_eq_unit g hg P hP x]
    have hsub : {v : ℝ | (g v : ℝ) ≤ x} ∩ Ioc (0:ℝ) 1 ⊆ Ioo 0 u := by
      rintro v ⟨hv, hv1, hv2⟩
      refine ⟨hv1, ?_⟩
      by_contra hcon
      push_neg at hcon
      have := hmono hu ⟨hv1, hv2⟩ hcon
      have hv' : (g v : ℝ) ≤ x := hv
      linarith
    have hmeas : QuantitativeFollowup.unitQuantileLaw {v : ℝ | (g v : ℝ) ≤ x} ≤
        ENNReal.ofReal u := by
      rw [QuantitativeFollowup.unitQuantileLaw, Measure.restrict_apply' measurableSet_Ioc]
      calc volume ({v : ℝ | (g v : ℝ) ≤ x} ∩ Ioc (0:ℝ) 1) ≤ volume (Ioo 0 u) :=
            measure_mono hsub
        _ = ENNReal.ofReal u := by rw [Real.volume_Ioo, sub_zero]
    exact ENNReal.toReal_le_of_le_ofReal hu.1.le hmeas

  let C : Set ℝ := Set.range (fun q : ℚ => Paper.parisiCDF P (q : ℝ))
  have hCc : C.Countable := Set.countable_range _
  have hC0 : QuantitativeFollowup.unitQuantileLaw C = 0 := by
    rw [QuantitativeFollowup.unitQuantileLaw, Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono_null Set.inter_subset_left (hCc.measure_zero volume)
  have hnot : ∀ᵐ u ∂QuantitativeFollowup.unitQuantileLaw, u ∉ C := by
    rw [ae_iff]
    simpa using hC0

  have hB : ∀ u ∈ Ioc (0:ℝ) 1, u ∉ C → (g u : ℝ) ≤ QuantitativeFollowup.parisiQuantile P u := by
    intro u hu huC
    by_contra hlt
    push_neg at hlt
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩
    obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn hlt
    have hxI : (x : ℝ) ∈ Icc (0:ℝ) 1 :=
      ⟨le_trans (QuantitativeFollowup.parisiQuantile_mem P u).1 hx1.le,
        hx2.le.trans (g u).2.2⟩
    have h1 : u ≤ Paper.parisiCDF P (x : ℝ) := by
      have := (QuantitativeFollowup.parisiQuantile_le_iff P u (x : ℝ) hxI).mp hx1.le
      rwa [QuantitativeFollowup.quantileLevel_eq hu'] at this
    have h2 : Paper.parisiCDF P (x : ℝ) ≤ u := hC u hu (x : ℝ) hx2
    exact huC ⟨x, le_antisymm h2 h1⟩
  filter_upwards [hnot, ae_restrict_mem measurableSet_Ioc] with u huC hu
  exact le_antisymm (hA u hu) (hB u hu huC)

def pathMeas (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) : Paper.ParisiMeasure :=
  ⟨QuantitativeFollowup.unitQuantileLaw.map (mixOv μ₀ μ₁ θ), inferInstance⟩

theorem pathMeas_coe (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) :
    (pathMeas μ₀ μ₁ θ : Measure Paper.Overlap) =
      QuantitativeFollowup.unitQuantileLaw.map (mixOv μ₀ μ₁ θ) := rfl

theorem pathMeas_quantile_ae (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) :
    ∀ᵐ u ∂QuantitativeFollowup.unitQuantileLaw,
      QuantitativeFollowup.parisiQuantile (pathMeas μ₀ μ₁ θ) u = mixR μ₀ μ₁ θ u :=
  quantile_of_map (mixOv μ₀ μ₁ θ) (measurable_mixOv μ₀ μ₁ θ) (mixR_monotoneOn μ₀ μ₁ θ) _ rfl

theorem mixOv_zero (μ₀ μ₁ : Paper.ParisiMeasure) :
    mixOv μ₀ μ₁ 0 = QuantitativeFollowup.parisiOverlapQuantile μ₀ := by
  funext u
  apply Subtype.ext
  simp [mixOv, mixR, qClamp_zero, poq_val]

theorem mixOv_one (μ₀ μ₁ : Paper.ParisiMeasure) :
    mixOv μ₀ μ₁ 1 = QuantitativeFollowup.parisiOverlapQuantile μ₁ := by
  funext u
  apply Subtype.ext
  simp [mixOv, mixR, qClamp_one, poq_val]

theorem pathMeas_zero (μ₀ μ₁ : Paper.ParisiMeasure) : pathMeas μ₀ μ₁ 0 = μ₀ := by
  apply Subtype.ext
  show QuantitativeFollowup.unitQuantileLaw.map (mixOv μ₀ μ₁ 0) = (μ₀ : Measure Paper.Overlap)
  rw [mixOv_zero]
  exact QuantitativeFollowup.parisiOverlapQuantile_map_unitLaw μ₀

theorem pathMeas_one (μ₀ μ₁ : Paper.ParisiMeasure) : pathMeas μ₀ μ₁ 1 = μ₁ := by
  apply Subtype.ext
  show QuantitativeFollowup.unitQuantileLaw.map (mixOv μ₀ μ₁ 1) = (μ₁ : Measure Paper.Overlap)
  rw [mixOv_one]
  exact QuantitativeFollowup.parisiOverlapQuantile_map_unitLaw μ₁

theorem unit_Ioc_eq (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    QuantitativeFollowup.unitQuantileLaw (Ioc (0:ℝ) s) = ENNReal.ofReal s := by
  rw [QuantitativeFollowup.unitQuantileLaw, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right hs.2), Real.volume_Ioc, sub_zero]

theorem pathMeas_mem_floor {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (μ₀ μ₁ : Paper.ParisiMeasure)
    (h₀ : μ₀ ∈ QuantitativePaper.scalarFloor s) (h₁ : μ₁ ∈ QuantitativePaper.scalarFloor s)
    (θ : ℝ) : pathMeas μ₀ μ₁ θ ∈ QuantitativePaper.scalarFloor s := by
  show ENNReal.ofReal s ≤ (pathMeas μ₀ μ₁ θ : Measure Paper.Overlap) {QuantitativePaper.zeroOverlap}
  rw [pathMeas_coe, Measure.map_apply (measurable_mixOv μ₀ μ₁ θ) (measurableSet_singleton _)]
  have hsub : Ioc (0:ℝ) s ⊆ mixOv μ₀ μ₁ θ ⁻¹' {QuantitativePaper.zeroOverlap} := by
    intro u hu
    have h0 : QuantitativeFollowup.parisiOverlapQuantile μ₀ u = QuantitativePaper.zeroOverlap :=
      QuantitativeFollowup.parisiOverlapQuantile_root μ₀ s h₀ hu
    have h1 : QuantitativeFollowup.parisiOverlapQuantile μ₁ u = QuantitativePaper.zeroOverlap :=
      QuantitativeFollowup.parisiOverlapQuantile_root μ₁ s h₁ hu
    have e0 : QuantitativeFollowup.parisiQuantile μ₀ u = 0 := congrArg Subtype.val h0
    have e1 : QuantitativeFollowup.parisiQuantile μ₁ u = 0 := congrArg Subtype.val h1
    show mixOv μ₀ μ₁ θ u = QuantitativePaper.zeroOverlap
    apply Subtype.ext
    simp [mixOv, mixR, e0, e1, QuantitativePaper.zeroOverlap]
  calc ENNReal.ofReal s = QuantitativeFollowup.unitQuantileLaw (Ioc 0 s) :=
        (unit_Ioc_eq s hs).symm
    _ ≤ _ := measure_mono hsub

def pathProf (D : Trial) (μ : Profile D.s) (θ : ℝ) : Profile D.s :=
  ⟨pathMeas D.profile.val μ.val θ,
    pathMeas_mem_floor (⟨D.floorRange.1, by linarith [D.floorRange.2]⟩ : D.s ∈ Ioc (0:ℝ) 1)
      D.profile.val μ.val D.profile.property μ.property θ⟩

theorem pathProf_zero (D : Trial) (μ : Profile D.s) : pathProf D μ 0 = D.profile :=
  Subtype.ext (pathMeas_zero _ _)

theorem pathProf_one (D : Trial) (μ : Profile D.s) : pathProf D μ 1 = μ :=
  Subtype.ext (pathMeas_one _ _)

theorem ae_shift_Ioc (s : ℝ) (P : ℝ → Prop) (hP : MeasurableSet {u | P u})
    (h : ∀ᵐ w ∂(volume.restrict (Ioo 0 (1 - s))), P (s + w)) :
    ∀ᵐ u ∂(volume.restrict (Ioc s 1)), P u := by
  have hmap : (volume.restrict (Ioo 0 (1 - s))).map (fun w => s + w) =
      volume.restrict (Ioc s 1) := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
    exact QuantitativeFollowup.volume_restrict_shift_Ioc s
  rw [← hmap]
  exact (ae_map_iff (measurable_const.add measurable_id).aemeasurable hP).mpr h

theorem rank_ae_quantile (D : Trial) (μ X : Profile D.s) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1)
    (h : ∀ᵐ w ∂freeRanks D.s,
      canonicalFreeRank (atProfile D X) w =
        canonicalFreeRank D w + θ * freeRankVelocity D μ w) :
    ∀ᵐ u ∂QuantitativeFollowup.unitQuantileLaw,
      QuantitativeFollowup.parisiQuantile X.val u = mixR D.profile.val μ.val θ u := by
  have hθc : qClamp θ = θ := qClamp_of_mem hθ
  have hw : ∀ᵐ w ∂(volume.restrict (Ioo 0 (1 - D.s))),
      QuantitativeFollowup.parisiQuantile X.val (D.s + w) =
        mixR D.profile.val μ.val θ (D.s + w) := by
    have h' : ∀ᵐ w ∂(volume.restrict (Ioo 0 (1 - D.s))),
        canonicalFreeRank (atProfile D X) w =
          canonicalFreeRank D w + θ * freeRankVelocity D μ w := h
    filter_upwards [h'] with w hw
    simp only [canonicalFreeRank, freeQuantile, freeRankVelocity, atProfile,
      QuantitativeFollowup.parisiFreeQuantile, poq_val] at hw
    unfold mixR
    rw [hθc]
    linarith
  have hmeasP : MeasurableSet {u : ℝ | QuantitativeFollowup.parisiQuantile X.val u =
      mixR D.profile.val μ.val θ u} :=
    measurableSet_eq_fun (QuantitativeFollowup.parisiQuantile_measurable X.val)
      (measurable_mixR _ _ _)
  have h2 := ae_shift_Ioc D.s _ hmeasP hw
  have h3 : ∀ᵐ u ∂(volume : Measure ℝ),
      u ∈ Ioc D.s 1 → QuantitativeFollowup.parisiQuantile X.val u =
        mixR D.profile.val μ.val θ u :=
    (ae_restrict_iff' measurableSet_Ioc).mp h2
  rw [QuantitativeFollowup.unitQuantileLaw]
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [h3] with u hu hu01
  rcases le_or_gt u D.s with hle | hgt
  · have hr0 : QuantitativeFollowup.parisiOverlapQuantile X.val u =
        QuantitativePaper.zeroOverlap :=
      QuantitativeFollowup.parisiOverlapQuantile_root X.val D.s X.property ⟨hu01.1, hle⟩
    have hr1 : QuantitativeFollowup.parisiOverlapQuantile D.profile.val u =
        QuantitativePaper.zeroOverlap :=
      QuantitativeFollowup.parisiOverlapQuantile_root D.profile.val D.s D.profile.property
        ⟨hu01.1, hle⟩
    have hr2 : QuantitativeFollowup.parisiOverlapQuantile μ.val u =
        QuantitativePaper.zeroOverlap :=
      QuantitativeFollowup.parisiOverlapQuantile_root μ.val D.s μ.property ⟨hu01.1, hle⟩
    have e0 : QuantitativeFollowup.parisiQuantile X.val u = 0 := congrArg Subtype.val hr0
    have e1 : QuantitativeFollowup.parisiQuantile D.profile.val u = 0 := congrArg Subtype.val hr1
    have e2 : QuantitativeFollowup.parisiQuantile μ.val u = 0 := congrArg Subtype.val hr2
    rw [e0]
    unfold mixR
    rw [e1, e2]
    ring
  · exact hu ⟨hgt, hu01.2⟩

theorem profile_eq_pathProf (D : Trial) (μ X : Profile D.s) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1)
    (h : ∀ᵐ w ∂freeRanks D.s,
      canonicalFreeRank (atProfile D X) w =
        canonicalFreeRank D w + θ * freeRankVelocity D μ w) :
    X = pathProf D μ θ := by
  have hae : QuantitativeFollowup.parisiOverlapQuantile X.val =ᵐ[QuantitativeFollowup.unitQuantileLaw]
      mixOv D.profile.val μ.val θ := by
    filter_upwards [rank_ae_quantile D μ X θ hθ h] with u hu
    apply Subtype.ext
    rw [poq_val, mixOv_val, hu]
  have hmeas : (X.val : Measure Paper.Overlap) =
      (pathMeas D.profile.val μ.val θ : Measure Paper.Overlap) := by
    rw [pathMeas_coe, ← QuantitativeFollowup.parisiOverlapQuantile_map_unitLaw X.val]
    exact Measure.map_congr hae
  exact Subtype.ext (Subtype.ext hmeas)

theorem integrable_unit_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ u, |f u| ≤ C) : Integrable f QuantitativeFollowup.unitQuantileLaw :=
  (integrable_const (μ := QuantitativeFollowup.unitQuantileLaw) C).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun u => by simpa [Real.norm_eq_abs] using hC u))

theorem integral_pathMeas (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) (φ : Paper.Overlap → ℝ)
    (hφ : Continuous φ) :
    ∫ q, φ q ∂(pathMeas μ₀ μ₁ θ : Measure Paper.Overlap) =
      ∫ u, φ (mixOv μ₀ μ₁ θ u) ∂QuantitativeFollowup.unitQuantileLaw := by
  rw [pathMeas_coe]
  exact integral_map (measurable_mixOv μ₀ μ₁ θ).aemeasurable hφ.aestronglyMeasurable

theorem transport_diff_bound (g : ℝ → ℝ) (hg : Continuous g) (C : ℝ)
    (hC : ∀ p ∈ Icc (0:ℝ) 1, |g p| ≤ C) (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    |(∫ p in x..1, g p) - (∫ p in y..1, g p)| ≤ C * |x - y| := by
  have hsplit : (∫ p in x..y, g p) + (∫ p in y..1, g p) = ∫ p in x..1, g p :=
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
  have heq : (∫ p in x..1, g p) - (∫ p in y..1, g p) = ∫ p in x..y, g p := by linarith
  rw [heq, abs_sub_comm x y]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (f := g) (C := C)
    (fun p hp => by
      rw [Real.norm_eq_abs]
      exact hC p (uIcc_subset_Icc hx hy (uIoc_subset_uIcc hp)))
  simpa [Real.norm_eq_abs] using hb

theorem hasDerivAt_transportDeficit (S : ℝ → ℝ) (hS : Continuous S) (q : ℝ) :
    HasDerivAt (QuantitativeFollowup.transportDeficit S) (q - S q) q := by
  have hf : Continuous (fun p => S p - p) := hS.sub continuous_id
  have h := intervalIntegral.integral_hasDerivAt_left
    (f := fun p => S p - p) (a := q) (b := 1)
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hfun : QuantitativeFollowup.transportDeficit S = fun u => ∫ x in u..1, (S x - x) := rfl
  rw [hfun]
  convert h using 1
  ring

theorem transportDeficit_sub_bound (S T : ℝ → ℝ) (hS : Continuous S) (hT : Continuous T)
    (ε : ℝ) (hST : ∀ p ∈ Icc (0:ℝ) 1, |S p - T p| ≤ ε) (x y : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |(QuantitativeFollowup.transportDeficit S x - QuantitativeFollowup.transportDeficit T x) -
        (QuantitativeFollowup.transportDeficit S y - QuantitativeFollowup.transportDeficit T y)|
      ≤ ε * |x - y| := by
  have hg : Continuous (fun p => S p - T p) := hS.sub hT
  have key : ∀ z : ℝ, QuantitativeFollowup.transportDeficit S z -
      QuantitativeFollowup.transportDeficit T z = ∫ p in z..1, (S p - T p) := by
    intro z
    have h1 : IntervalIntegrable (fun p => S p - p) volume z 1 :=
      (hS.sub continuous_id).intervalIntegrable z 1
    have h2 : IntervalIntegrable (fun p => T p - p) volume z 1 :=
      (hT.sub continuous_id).intervalIntegrable z 1
    unfold QuantitativeFollowup.transportDeficit
    rw [← intervalIntegral.integral_sub h1 h2]
    congr 1
    funext p
    ring
  rw [key x, key y]
  exact transport_diff_bound (fun p => S p - T p) hg ε hST x y hx hy

theorem transportDeficit_diff_one (S : ℝ → ℝ) (hS : Continuous S)
    (hS1 : ∀ p ∈ Icc (0:ℝ) 1, |S p - p| ≤ 1) (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    |QuantitativeFollowup.transportDeficit S x - QuantitativeFollowup.transportDeficit S y|
      ≤ |x - y| := by
  have h := transport_diff_bound (fun p => S p - p) (hS.sub continuous_id) 1 hS1 x y hx hy
  unfold QuantitativeFollowup.transportDeficit
  simpa only [one_mul] using h

theorem transportDeficit_one' (S : ℝ → ℝ) :
    QuantitativeFollowup.transportDeficit S 1 = 0 := by
  unfold QuantitativeFollowup.transportDeficit
  simp

theorem abs_sub_id_le_one (S : ℝ → ℝ) (hS : ∀ p, 0 ≤ S p ∧ S p ≤ 1) (p : ℝ)
    (hp : p ∈ Icc (0:ℝ) 1) : |S p - p| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [(hS p).1, (hS p).2, hp.1, hp.2]

theorem vDef_abs_le_one (n : ℕ) (φ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    |QuantitativeFollowup.vectorOverlapDeficit (n := n) φ β t a ht q| ≤ 1 := by
  have hS := QuantitativeFollowup.vectorMeanOverlapReal_nonneg_le_one (n := n) φ β t a ht
  have h := transportDeficit_diff_one
    (QuantitativeFollowup.vectorMeanOverlapReal (n := n) φ β t a ht)
    (QuantitativeFollowup.continuous_vectorMeanOverlapReal (n := n) φ β t a ht)
    (fun p hp => abs_sub_id_le_one _ hS p hp) q 1 hq ⟨zero_le_one, le_rfl⟩
  rw [transportDeficit_one', sub_zero] at h
  have h2 : |q - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1, hq.2], by linarith [hq.1, hq.2]⟩
  exact h.trans h2

theorem measurable_vDef (n : ℕ) (φ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1) :
    Measurable (QuantitativeFollowup.vectorOverlapDeficit (n := n) φ β t a ht) :=
  (QuantitativeFollowup.continuous_vectorOverlapDeficit (n := n) φ β t a ht).measurable

theorem integrable_vDef_mix (n : ℕ) (φ μ₀ μ₁ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (θ : ℝ) :
    Integrable (fun u => QuantitativeFollowup.vectorOverlapDeficit (n := n) φ β t a ht
      (mixR μ₀ μ₁ θ u)) QuantitativeFollowup.unitQuantileLaw :=
  integrable_unit_of_bdd ((measurable_vDef n φ β t a ht).comp (measurable_mixR μ₀ μ₁ θ)) 1
    (fun u => vDef_abs_le_one n φ β t a ht _ (mixR_mem μ₀ μ₁ θ u))

theorem abs_mixR_sub_le (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) (u : ℝ) :
    |mixR μ₀ μ₁ θ u - QuantitativeFollowup.parisiQuantile μ₀ u| ≤ θ := by
  have hd : mixR μ₀ μ₁ θ u - QuantitativeFollowup.parisiQuantile μ₀ u =
      θ * (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u) := by
    unfold mixR
    rw [qClamp_of_mem hθ]
    ring
  have h1 := QuantitativeFollowup.parisiQuantile_mem μ₁ u
  have h0 := QuantitativeFollowup.parisiQuantile_mem μ₀ u
  have hv : |QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u|
      ≤ 1 :=
    abs_le.mpr ⟨by linarith [h0.1, h0.2, h1.1, h1.2], by linarith [h0.1, h0.2, h1.1, h1.2]⟩
  rw [hd, abs_mul, abs_of_nonneg hθ.1]
  exact mul_le_of_le_one_right hθ.1 hv

theorem mixR_eq (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) (u : ℝ) :
    mixR μ₀ μ₁ θ u = QuantitativeFollowup.parisiQuantile μ₀ u +
      θ * (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u) := by
  unfold mixR
  rw [qClamp_of_mem hθ]
  ring

theorem mixR_zero_apply (μ₀ μ₁ : Paper.ParisiMeasure) (u : ℝ) :
    mixR μ₀ μ₁ 0 u = QuantitativeFollowup.parisiQuantile μ₀ u := by
  unfold mixR
  rw [qClamp_zero]
  ring

theorem lower_pt (n : ℕ) (μ₀ μ₁ : Paper.ParisiMeasure) (β t s : ℝ) (ht : t ≤ 1) (u : ℝ) :
    Tendsto (fun θ : ℝ => (QuantitativeFollowup.vectorOverlapDeficit (n := n) μ₀ β t s ht
        (mixR μ₀ μ₁ θ u) - QuantitativeFollowup.vectorOverlapDeficit (n := n) μ₀ β t s ht
        (QuantitativeFollowup.parisiQuantile μ₀ u)) / θ)
      (𝓝[Icc (0:ℝ) 1 \ {0}] 0)
      (𝓝 ((QuantitativeFollowup.parisiQuantile μ₀ u -
        QuantitativeFollowup.vectorMeanOverlapReal (n := n) μ₀ β t s ht
          (QuantitativeFollowup.parisiQuantile μ₀ u)) *
        (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u))) := by
  have hd : HasDerivAt (QuantitativeFollowup.vectorOverlapDeficit (n := n) μ₀ β t s ht)
      (QuantitativeFollowup.parisiQuantile μ₀ u -
        QuantitativeFollowup.vectorMeanOverlapReal (n := n) μ₀ β t s ht
          (QuantitativeFollowup.parisiQuantile μ₀ u))
      (QuantitativeFollowup.parisiQuantile μ₀ u) :=
    hasDerivAt_transportDeficit _
      (QuantitativeFollowup.continuous_vectorMeanOverlapReal (n := n) μ₀ β t s ht) _
  have hlin : HasDerivAt (fun θ : ℝ => QuantitativeFollowup.parisiQuantile μ₀ u +
      θ * (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u))
      (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const
      (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u)).const_add
        (QuantitativeFollowup.parisiQuantile μ₀ u)
  have hd0 : HasDerivAt (QuantitativeFollowup.vectorOverlapDeficit (n := n) μ₀ β t s ht)
      (QuantitativeFollowup.parisiQuantile μ₀ u -
        QuantitativeFollowup.vectorMeanOverlapReal (n := n) μ₀ β t s ht
          (QuantitativeFollowup.parisiQuantile μ₀ u))
      (QuantitativeFollowup.parisiQuantile μ₀ u + 0 *
        (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u)) := by
    rw [zero_mul, add_zero]
    exact hd
  have hcomp := hd0.comp (0:ℝ) hlin
  have hsub : Icc (0:ℝ) 1 \ {0} ⊆ ({(0:ℝ)} : Set ℝ)ᶜ := fun x hx => hx.2
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
    (nhdsWithin_mono (0:ℝ) hsub)
  refine Tendsto.congr' ?_ hsl
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  rw [slope_def_field, mixR_eq μ₀ μ₁ θ hθ.1 u]
  simp

theorem integrable_vDef_quant (n : ℕ) (φ μ₀ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1) :
    Integrable (fun u => QuantitativeFollowup.vectorOverlapDeficit (n := n) φ β t a ht
      ((QuantitativeFollowup.parisiOverlapQuantile μ₀ u : Paper.Overlap) : ℝ))
      QuantitativeFollowup.unitQuantileLaw :=
  integrable_unit_of_bdd ((measurable_vDef n φ β t a ht).comp
      (measurable_subtype_coe.comp (QuantitativeFollowup.parisiOverlapQuantile_measurable μ₀))) 1
    (fun u => vDef_abs_le_one n φ β t a ht _ (QuantitativeFollowup.parisiOverlapQuantile μ₀ u).2)

theorem abs_quant_diff_le (μ₀ μ₁ : Paper.ParisiMeasure) (u : ℝ) :
    |QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u| ≤ 1 := by
  have h1 := QuantitativeFollowup.parisiQuantile_mem μ₁ u
  have h0 := QuantitativeFollowup.parisiQuantile_mem μ₀ u
  exact abs_le.mpr ⟨by linarith [h0.1, h0.2, h1.1, h1.2], by linarith [h0.1, h0.2, h1.1, h1.2]⟩

theorem integral_quantile (μ : Paper.ParisiMeasure) (φ : Paper.Overlap → ℝ) (hφ : Continuous φ) :
    ∫ q, φ q ∂(μ : Measure Paper.Overlap) =
      ∫ u, φ (QuantitativeFollowup.parisiOverlapQuantile μ u)
        ∂QuantitativeFollowup.unitQuantileLaw := by
  conv_lhs => rw [← QuantitativeFollowup.parisiOverlapQuantile_map_unitLaw μ]
  exact integral_map (QuantitativeFollowup.parisiOverlapQuantile_measurable μ).aemeasurable
    hφ.aestronglyMeasurable

theorem K_eq_quadratic (ν : Paper.ParisiMeasure) :
    ∫ s in (0:ℝ)..1, s * Paper.parisiCDF ν s =
      ∫ q : Paper.Overlap, (1 - (q:ℝ)^2)/2 ∂(ν : Measure Paper.Overlap) := by
  have hint : IntegrableOn (fun s : ℝ => s) (Ioc (0:ℝ) 1) volume :=
    (continuous_id.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h : ∫ q : Paper.Overlap, (∫ s in (q:ℝ)..1, s) ∂(ν : Measure Paper.Overlap) =
      ∫ s in (0:ℝ)..1, s * Paper.parisiCDF ν s :=
    Paper.parisiCDF_tail_pairing ν (fun s => s) hint
  rw [← h]
  congr 1
  funext q
  rw [integral_id]
  ring

theorem K_pathMeas_eq (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) :
    ∫ s in (0:ℝ)..1, s * Paper.parisiCDF (pathMeas μ₀ μ₁ θ) s =
      ∫ u, (1 - (mixR μ₀ μ₁ θ u)^2)/2 ∂QuantitativeFollowup.unitQuantileLaw := by
  rw [K_eq_quadratic, integral_pathMeas μ₀ μ₁ θ (fun q => (1 - (q:ℝ)^2)/2) (by fun_prop)]
  rfl

theorem K_quantile_eq (μ₀ : Paper.ParisiMeasure) :
    ∫ s in (0:ℝ)..1, s * Paper.parisiCDF μ₀ s =
      ∫ u, (1 - (QuantitativeFollowup.parisiQuantile μ₀ u)^2)/2
        ∂QuantitativeFollowup.unitQuantileLaw := by
  rw [K_eq_quadratic, integral_quantile μ₀ (fun q => (1 - (q:ℝ)^2)/2) (by fun_prop)]
  simp only [poq_val]

theorem K_diff_eq (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    (∫ s in (0:ℝ)..1, s * Paper.parisiCDF (pathMeas μ₀ μ₁ θ) s) -
        (∫ s in (0:ℝ)..1, s * Paper.parisiCDF μ₀ s) =
      (-θ) * (∫ u, QuantitativeFollowup.parisiQuantile μ₀ u *
          (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u)
          ∂QuantitativeFollowup.unitQuantileLaw) -
        (θ^2/2) * ∫ u, (QuantitativeFollowup.parisiQuantile μ₁ u -
          QuantitativeFollowup.parisiQuantile μ₀ u)^2 ∂QuantitativeFollowup.unitQuantileLaw := by
  rw [K_pathMeas_eq, K_quantile_eq]
  have hA : Integrable (fun u => (1 - (mixR μ₀ μ₁ θ u)^2)/2)
      QuantitativeFollowup.unitQuantileLaw := by
    refine integrable_unit_of_bdd (((measurable_const.sub
      ((measurable_mixR μ₀ μ₁ θ).pow_const 2)).div_const 2)) 1 (fun u => ?_)
    have h := mixR_mem μ₀ μ₁ θ u
    exact abs_le.mpr ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩
  have hB : Integrable (fun u => (1 - (QuantitativeFollowup.parisiQuantile μ₀ u)^2)/2)
      QuantitativeFollowup.unitQuantileLaw := by
    refine integrable_unit_of_bdd (((measurable_const.sub
      ((QuantitativeFollowup.parisiQuantile_measurable μ₀).pow_const 2)).div_const 2)) 1
      (fun u => ?_)
    have h := QuantitativeFollowup.parisiQuantile_mem μ₀ u
    exact abs_le.mpr ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩
  have hX : Integrable (fun u => QuantitativeFollowup.parisiQuantile μ₀ u *
      (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u))
      QuantitativeFollowup.unitQuantileLaw := by
    refine integrable_unit_of_bdd ((QuantitativeFollowup.parisiQuantile_measurable μ₀).mul
      ((QuantitativeFollowup.parisiQuantile_measurable μ₁).sub
        (QuantitativeFollowup.parisiQuantile_measurable μ₀))) 1 (fun u => ?_)
    have h := QuantitativeFollowup.parisiQuantile_mem μ₀ u
    have hv := abs_quant_diff_le μ₀ μ₁ u
    rw [abs_mul, abs_of_nonneg h.1]
    nlinarith [abs_nonneg (QuantitativeFollowup.parisiQuantile μ₁ u -
      QuantitativeFollowup.parisiQuantile μ₀ u), h.2]
  have hY : Integrable (fun u => (QuantitativeFollowup.parisiQuantile μ₁ u -
      QuantitativeFollowup.parisiQuantile μ₀ u)^2) QuantitativeFollowup.unitQuantileLaw := by
    refine integrable_unit_of_bdd (((QuantitativeFollowup.parisiQuantile_measurable μ₁).sub
      (QuantitativeFollowup.parisiQuantile_measurable μ₀)).pow_const 2) 1 (fun u => ?_)
    have hv := abs_quant_diff_le μ₀ μ₁ u
    have hsq : (QuantitativeFollowup.parisiQuantile μ₁ u -
        QuantitativeFollowup.parisiQuantile μ₀ u)^2 ≤ 1 := by
      nlinarith [abs_nonneg (QuantitativeFollowup.parisiQuantile μ₁ u -
        QuantitativeFollowup.parisiQuantile μ₀ u), sq_abs (QuantitativeFollowup.parisiQuantile μ₁ u -
        QuantitativeFollowup.parisiQuantile μ₀ u)]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq
  calc (∫ u, (1 - (mixR μ₀ μ₁ θ u)^2)/2 ∂QuantitativeFollowup.unitQuantileLaw) -
        ∫ u, (1 - (QuantitativeFollowup.parisiQuantile μ₀ u)^2)/2
          ∂QuantitativeFollowup.unitQuantileLaw
      = ∫ u, ((1 - (mixR μ₀ μ₁ θ u)^2)/2 - (1 - (QuantitativeFollowup.parisiQuantile μ₀ u)^2)/2)
          ∂QuantitativeFollowup.unitQuantileLaw := (integral_sub hA hB).symm
    _ = ∫ u, ((-θ) * (QuantitativeFollowup.parisiQuantile μ₀ u *
          (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u)) -
          (θ^2/2) * (QuantitativeFollowup.parisiQuantile μ₁ u -
            QuantitativeFollowup.parisiQuantile μ₀ u)^2) ∂QuantitativeFollowup.unitQuantileLaw := by
        refine integral_congr_ae (ae_of_all _ (fun u => ?_))
        simp only
        rw [mixR_eq μ₀ μ₁ θ hθ u]
        ring
    _ = (-θ) * (∫ u, QuantitativeFollowup.parisiQuantile μ₀ u *
          (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u)
          ∂QuantitativeFollowup.unitQuantileLaw) -
        (θ^2/2) * ∫ u, (QuantitativeFollowup.parisiQuantile μ₁ u -
          QuantitativeFollowup.parisiQuantile μ₀ u)^2 ∂QuantitativeFollowup.unitQuantileLaw := by
        rw [integral_sub (hX.const_mul _) (hY.const_mul _), integral_const_mul, integral_const_mul]

theorem lower_limit (n : ℕ) (μ₀ μ₁ : Paper.ParisiMeasure) (β t s : ℝ) (ht : t ≤ 1) :
    Tendsto (fun θ : ℝ => (∫ u, (QuantitativeFollowup.vectorOverlapDeficit (n := n) μ₀ β t s ht
        (mixR μ₀ μ₁ θ u) - QuantitativeFollowup.vectorOverlapDeficit (n := n) μ₀ β t s ht
        (QuantitativeFollowup.parisiQuantile μ₀ u)) ∂QuantitativeFollowup.unitQuantileLaw) / θ)
      (𝓝[Icc (0:ℝ) 1 \ {0}] 0)
      (𝓝 (∫ u, (QuantitativeFollowup.parisiQuantile μ₀ u -
        QuantitativeFollowup.vectorMeanOverlapReal (n := n) μ₀ β t s ht
          (QuantitativeFollowup.parisiQuantile μ₀ u)) *
        (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u)
        ∂QuantitativeFollowup.unitQuantileLaw)) := by
  have hfun : (fun θ : ℝ => (∫ u, (QuantitativeFollowup.vectorOverlapDeficit (n := n) μ₀ β t s ht
        (mixR μ₀ μ₁ θ u) - QuantitativeFollowup.vectorOverlapDeficit (n := n) μ₀ β t s ht
        (QuantitativeFollowup.parisiQuantile μ₀ u)) ∂QuantitativeFollowup.unitQuantileLaw) / θ) =
      fun θ : ℝ => ∫ u, (QuantitativeFollowup.vectorOverlapDeficit (n := n) μ₀ β t s ht
        (mixR μ₀ μ₁ θ u) - QuantitativeFollowup.vectorOverlapDeficit (n := n) μ₀ β t s ht
        (QuantitativeFollowup.parisiQuantile μ₀ u)) / θ ∂QuantitativeFollowup.unitQuantileLaw := by
    funext θ
    rw [integral_div]
  rw [hfun]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
    (integrable_const (μ := QuantitativeFollowup.unitQuantileLaw) (1:ℝ)) ?_
  · refine Filter.Eventually.of_forall (fun θ => ?_)
    exact ((((measurable_vDef n μ₀ β t s ht).comp (measurable_mixR μ₀ μ₁ θ)).sub
      ((measurable_vDef n μ₀ β t s ht).comp
        (QuantitativeFollowup.parisiQuantile_measurable μ₀))).div_const θ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    refine ae_of_all _ (fun u => ?_)
    have hθpos : 0 < θ := lt_of_le_of_ne hθ.1.1 (fun h => hθ.2 h.symm)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hθpos, div_le_one hθpos]
    have hS := QuantitativeFollowup.vectorMeanOverlapReal_nonneg_le_one (n := n) μ₀ β t s ht
    have h := transportDeficit_diff_one
      (QuantitativeFollowup.vectorMeanOverlapReal (n := n) μ₀ β t s ht)
      (QuantitativeFollowup.continuous_vectorMeanOverlapReal (n := n) μ₀ β t s ht)
      (fun p hp => abs_sub_id_le_one _ hS p hp) (mixR μ₀ μ₁ θ u)
      (QuantitativeFollowup.parisiQuantile μ₀ u) (mixR_mem μ₀ μ₁ θ u)
      (QuantitativeFollowup.parisiQuantile_mem μ₀ u)
    exact h.trans (abs_mixR_sub_le μ₀ μ₁ θ hθ.1 u)
  · exact ae_of_all _ (fun u => lower_pt n μ₀ μ₁ β t s ht u)

theorem cdf_sandwich (μ₀ μ₁ : Paper.ParisiMeasure) (θ x : ℝ) :
    Paper.parisiCDF μ₀ (x - qClamp θ) ≤ Paper.parisiCDF (pathMeas μ₀ μ₁ θ) x ∧
      Paper.parisiCDF (pathMeas μ₀ μ₁ θ) x ≤ Paper.parisiCDF μ₀ (x + qClamp θ) := by
  have hc := qClamp_mem θ
  have h0 := cdf_eq_unit (QuantitativeFollowup.parisiOverlapQuantile μ₀)
    (QuantitativeFollowup.parisiOverlapQuantile_measurable μ₀) μ₀
    (QuantitativeFollowup.parisiOverlapQuantile_map_unitLaw μ₀).symm
  have hP := cdf_eq_unit (mixOv μ₀ μ₁ θ) (measurable_mixOv μ₀ μ₁ θ) (pathMeas μ₀ μ₁ θ)
    (pathMeas_coe μ₀ μ₁ θ)
  rw [h0 (x - qClamp θ), h0 (x + qClamp θ), hP x]
  constructor
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro u hu
    simp only [Set.mem_setOf_eq, poq_val] at hu
    simp only [Set.mem_setOf_eq, mixOv_val]
    unfold mixR
    have h0' := QuantitativeFollowup.parisiQuantile_mem μ₀ u
    have h1' := QuantitativeFollowup.parisiQuantile_mem μ₁ u
    nlinarith [mul_nonneg hc.1 (sub_nonneg.2 h1'.2), mul_nonneg hc.1 h0'.1]
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro u hu
    simp only [Set.mem_setOf_eq, mixOv_val] at hu
    simp only [Set.mem_setOf_eq, poq_val]
    unfold mixR at hu
    have h0' := QuantitativeFollowup.parisiQuantile_mem μ₀ u
    have h1' := QuantitativeFollowup.parisiQuantile_mem μ₁ u
    nlinarith [mul_nonneg hc.1 (show (0:ℝ) ≤ 1 - (QuantitativeFollowup.parisiQuantile μ₀ u -
      QuantitativeFollowup.parisiQuantile μ₁ u) by linarith [h0'.2, h1'.1])]

theorem cdf_dist_le (μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) :
    Paper.parisiCDFDistance (pathMeas μ₀ μ₁ θ) μ₀ ≤ 2 * qClamp θ := by
  have hσ := qClamp_mem θ
  have hpt : ∀ t : ℝ, |Paper.parisiCDF (pathMeas μ₀ μ₁ θ) t - Paper.parisiCDF μ₀ t| ≤
      Paper.parisiCDF μ₀ (t + qClamp θ) - Paper.parisiCDF μ₀ (t - qClamp θ) := by
    intro t
    obtain ⟨a1, a2⟩ := cdf_sandwich μ₀ μ₁ θ t
    have m1 := Paper.parisiCDF_monotone μ₀ (show t - qClamp θ ≤ t by linarith [hσ.1])
    have m2 := Paper.parisiCDF_monotone μ₀ (show t ≤ t + qClamp θ by linarith [hσ.1])
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hm1 : Monotone (fun t : ℝ => Paper.parisiCDF μ₀ (t + qClamp θ)) :=
    (Paper.parisiCDF_monotone μ₀).comp (fun a b h => by
      show a + qClamp θ ≤ b + qClamp θ
      linarith)
  have hm2 : Monotone (fun t : ℝ => Paper.parisiCDF μ₀ (t - qClamp θ)) :=
    (Paper.parisiCDF_monotone μ₀).comp (fun a b h => by
      show a - qClamp θ ≤ b - qClamp θ
      linarith)
  have hint1 : IntervalIntegrable (fun t : ℝ =>
      |Paper.parisiCDF (pathMeas μ₀ μ₁ θ) t - Paper.parisiCDF μ₀ t|) volume 0 1 :=
    ((Paper.parisiCDF_intervalIntegrable (pathMeas μ₀ μ₁ θ) 0 1).sub
      (Paper.parisiCDF_intervalIntegrable μ₀ 0 1)).abs
  have hint2 : IntervalIntegrable (fun t : ℝ =>
      Paper.parisiCDF μ₀ (t + qClamp θ) - Paper.parisiCDF μ₀ (t - qClamp θ)) volume 0 1 :=
    (hm1.intervalIntegrable).sub (hm2.intervalIntegrable)
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hint1 hint2
    (fun t _ => hpt t)
  have hbound : ∫ t in (0:ℝ)..1, (Paper.parisiCDF μ₀ (t + qClamp θ) -
      Paper.parisiCDF μ₀ (t - qClamp θ)) ≤ 2 * qClamp θ := by
    by_cases hs : qClamp θ ≤ 1/2
    · have hF := Paper.parisiCDF_intervalIntegrable μ₀
      have e1 : ∫ t in (0:ℝ)..1, Paper.parisiCDF μ₀ (t + qClamp θ) =
          ∫ t in qClamp θ..(1 + qClamp θ), Paper.parisiCDF μ₀ t := by
        have := intervalIntegral.integral_comp_add_right (fun t => Paper.parisiCDF μ₀ t)
          (qClamp θ) (a := 0) (b := 1)
        simpa using this
      have e2 : ∫ t in (0:ℝ)..1, Paper.parisiCDF μ₀ (t - qClamp θ) =
          ∫ t in (-qClamp θ)..(1 - qClamp θ), Paper.parisiCDF μ₀ t := by
        have := intervalIntegral.integral_comp_sub_right (fun t => Paper.parisiCDF μ₀ t)
          (qClamp θ) (a := 0) (b := 1)
        simpa using this
      rw [intervalIntegral.integral_sub (hm1.intervalIntegrable) (hm2.intervalIntegrable), e1, e2]
      have s1 := intervalIntegral.integral_add_adjacent_intervals
        (hF (qClamp θ) (1 - qClamp θ) ) (hF (1 - qClamp θ) (1 + qClamp θ))
      have s2 := intervalIntegral.integral_add_adjacent_intervals
        (hF (-qClamp θ) (qClamp θ)) (hF (qClamp θ) (1 - qClamp θ))
      have hnn : 0 ≤ ∫ t in (-qClamp θ)..(qClamp θ), Paper.parisiCDF μ₀ t :=
        intervalIntegral.integral_nonneg (by linarith [hσ.1]) (fun t _ => Paper.parisiCDF_nonneg μ₀ t)
      have hup : ∫ t in (1 - qClamp θ)..(1 + qClamp θ), Paper.parisiCDF μ₀ t ≤
          ∫ t in (1 - qClamp θ)..(1 + qClamp θ), (1:ℝ) :=
        intervalIntegral.integral_mono_on (by linarith [hσ.1]) (hF _ _)
          intervalIntegrable_const (fun t _ => Paper.parisiCDF_le_one μ₀ t)
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hup
      linarith
    · have hle : ∫ t in (0:ℝ)..1, (Paper.parisiCDF μ₀ (t + qClamp θ) -
          Paper.parisiCDF μ₀ (t - qClamp θ)) ≤ ∫ t in (0:ℝ)..1, (1:ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) hint2 intervalIntegrable_const
          (fun t _ => by
            linarith [Paper.parisiCDF_le_one μ₀ (t + qClamp θ),
              Paper.parisiCDF_nonneg μ₀ (t - qClamp θ)])
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
      linarith [not_le.mp hs]
  exact hmono.trans hbound

theorem F_lower (n : ℕ) (hn : 0 < n) (μ ν : Paper.ParisiMeasure) (β ρ s : ℝ) (hβ : β ≠ 0)
    (hρ : 0 < ρ) (hs : 0 ≤ s) :
    (β ^ 2 * ρ / 2) * ((∫ q, QuantitativeFollowup.vectorOverlapDeficit (n := n) μ β (1 - ρ) s
        (by linarith : 1 - ρ ≤ 1) (q : ℝ) ∂(ν : Measure Paper.Overlap)) -
      ∫ q, QuantitativeFollowup.vectorOverlapDeficit (n := n) μ β (1 - ρ) s
        (by linarith : 1 - ρ ≤ 1) (q : ℝ) ∂(μ : Measure Paper.Overlap)) ≤
    QuantitativePaper.vectorMeasureFunctional n ν β (1 - ρ) s -
      QuantitativePaper.vectorMeasureFunctional n μ β (1 - ρ) s := by
  have h := QuantitativeFollowup.vectorMeasureFunctional_convex_deficit_bound (n := n) hn μ ν β
    (1 - ρ) s hβ (by linarith : 1 - ρ < 1) hs
  have e : (1 - (1 - ρ)) * β ^ 2 / 2 = β ^ 2 * ρ / 2 := by ring
  rw [e] at h
  exact h

theorem F_upper (n : ℕ) (hn : 0 < n) (μ ν : Paper.ParisiMeasure) (β ρ s : ℝ) (hβ : β ≠ 0)
    (hρ : 0 < ρ) (hs : 0 ≤ s) :
    QuantitativePaper.vectorMeasureFunctional n ν β (1 - ρ) s -
        QuantitativePaper.vectorMeasureFunctional n μ β (1 - ρ) s ≤
      (β ^ 2 * ρ / 2) * ((∫ q, QuantitativeFollowup.vectorOverlapDeficit (n := n) ν β (1 - ρ) s
        (by linarith : 1 - ρ ≤ 1) (q : ℝ) ∂(ν : Measure Paper.Overlap)) -
      ∫ q, QuantitativeFollowup.vectorOverlapDeficit (n := n) ν β (1 - ρ) s
        (by linarith : 1 - ρ ≤ 1) (q : ℝ) ∂(μ : Measure Paper.Overlap)) := by
  have h := F_lower n hn ν μ β ρ s hβ hρ hs
  have e : (β ^ 2 * ρ / 2) * ((∫ q, QuantitativeFollowup.vectorOverlapDeficit (n := n) ν β (1 - ρ) s
        (by linarith : 1 - ρ ≤ 1) (q : ℝ) ∂(ν : Measure Paper.Overlap)) -
      ∫ q, QuantitativeFollowup.vectorOverlapDeficit (n := n) ν β (1 - ρ) s
        (by linarith : 1 - ρ ≤ 1) (q : ℝ) ∂(μ : Measure Paper.Overlap)) =
      -((β ^ 2 * ρ / 2) * ((∫ q, QuantitativeFollowup.vectorOverlapDeficit (n := n) ν β (1 - ρ) s
        (by linarith : 1 - ρ ≤ 1) (q : ℝ) ∂(μ : Measure Paper.Overlap)) -
      ∫ q, QuantitativeFollowup.vectorOverlapDeficit (n := n) ν β (1 - ρ) s
        (by linarith : 1 - ρ ≤ 1) (q : ℝ) ∂(ν : Measure Paper.Overlap))) := by
    ring
  linarith

def vd (D : Trial) (φ : Paper.ParisiMeasure) (x : ℝ) : ℝ :=
  QuantitativeFollowup.vectorOverlapDeficit (n := D.N) φ D.β (1 - D.ρ) D.s (oldTimeBound D) x

theorem vd_cont' (D : Trial) (φ : Paper.ParisiMeasure) :
    Continuous (fun q : Paper.Overlap => vd D φ (q : ℝ)) :=
  (QuantitativeFollowup.continuous_vectorOverlapDeficit (n := D.N) φ D.β (1 - D.ρ) D.s
    (oldTimeBound D)).comp continuous_subtype_val

theorem vMOR_eq_esoq (D : Trial) (X : Profile D.s) (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    QuantitativeFollowup.vectorMeanOverlapReal (n := D.N) X.val D.β (1 - D.ρ) D.s
      (oldTimeBound D) p = expectedSelfOverlap (atProfile D X) ⟨p, hp⟩ := by
  unfold QuantitativeFollowup.vectorMeanOverlapReal expectedSelfOverlap
  rw [Set.projIcc_of_mem zero_le_one hp]
  rfl

theorem esoq_self (D : Trial) : atProfile D D.profile = D := by
  cases D
  rfl

theorem deficit_path_diff (D : Trial) (φ μ₀ μ₁ : Paper.ParisiMeasure) (θ : ℝ) :
    (∫ q, vd D φ (q : ℝ) ∂(pathMeas μ₀ μ₁ θ : Measure Paper.Overlap)) -
      (∫ q, vd D φ (q : ℝ) ∂(μ₀ : Measure Paper.Overlap)) =
    ∫ u, (vd D φ (mixR μ₀ μ₁ θ u) - vd D φ (QuantitativeFollowup.parisiQuantile μ₀ u))
      ∂QuantitativeFollowup.unitQuantileLaw := by
  have e1 := integral_pathMeas μ₀ μ₁ θ (fun q => vd D φ (q : ℝ)) (vd_cont' D φ)
  have e2 := integral_quantile μ₀ (fun q => vd D φ (q : ℝ)) (vd_cont' D φ)
  beta_reduce at e1 e2
  rw [e1, e2]
  have h1 : Integrable (fun u => vd D φ ((mixOv μ₀ μ₁ θ u : Paper.Overlap) : ℝ))
      QuantitativeFollowup.unitQuantileLaw :=
    integrable_vDef_mix D.N φ μ₀ μ₁ D.β (1 - D.ρ) D.s (oldTimeBound D) θ
  have h2 : Integrable (fun u => vd D φ ((QuantitativeFollowup.parisiOverlapQuantile μ₀ u :
      Paper.Overlap) : ℝ)) QuantitativeFollowup.unitQuantileLaw :=
    integrable_vDef_quant D.N φ μ₀ D.β (1 - D.ρ) D.s (oldTimeBound D)
  rw [← integral_sub h1 h2]
  rfl

def Ed (D : Trial) (μ : Profile D.s) (θ : ℝ) : ℝ :=
  ∫ u, ((vd D (pathMeas D.profile.val μ.val θ) (mixR D.profile.val μ.val θ u) -
      vd D (pathMeas D.profile.val μ.val θ) (QuantitativeFollowup.parisiQuantile D.profile.val u)) -
    (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
      vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u)))
    ∂QuantitativeFollowup.unitQuantileLaw

theorem abs_integral_unit_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ u, |f u| ≤ C) :
    |∫ u, f u ∂QuantitativeFollowup.unitQuantileLaw| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := QuantitativeFollowup.unitQuantileLaw)
    (C := C) (ae_of_all _ (fun u => by rw [Real.norm_eq_abs]; exact h u))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  exact h1

theorem vd_sub_bound (D : Trial) (φ : Paper.ParisiMeasure) (δ : ℝ)
    (hδ : ∀ p ∈ Icc (0:ℝ) 1,
      |QuantitativeFollowup.vectorMeanOverlapReal (n := D.N) φ D.β (1 - D.ρ) D.s
          (oldTimeBound D) p -
        QuantitativeFollowup.vectorMeanOverlapReal (n := D.N) D.profile.val D.β (1 - D.ρ) D.s
          (oldTimeBound D) p| ≤ δ)
    (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |(vd D φ x - vd D D.profile.val x) - (vd D φ y - vd D D.profile.val y)| ≤ δ * |x - y| := by
  unfold vd
  exact transportDeficit_sub_bound _ _
    (QuantitativeFollowup.continuous_vectorMeanOverlapReal (n := D.N) φ D.β (1 - D.ρ) D.s
      (oldTimeBound D))
    (QuantitativeFollowup.continuous_vectorMeanOverlapReal (n := D.N) D.profile.val D.β (1 - D.ρ)
      D.s (oldTimeBound D))
    δ hδ x y hx hy

theorem Ed_bound (D : Trial) (μ : Profile D.s) (θ δ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hδ : ∀ p ∈ Icc (0:ℝ) 1,
      |QuantitativeFollowup.vectorMeanOverlapReal (n := D.N)
          (pathMeas D.profile.val μ.val θ) D.β (1 - D.ρ) D.s (oldTimeBound D) p -
        QuantitativeFollowup.vectorMeanOverlapReal (n := D.N) D.profile.val D.β (1 - D.ρ) D.s
          (oldTimeBound D) p| ≤ δ) :
    |Ed D μ θ| ≤ δ * θ := by
  have hδ0 : 0 ≤ δ := by
    have h0 := hδ 0 (left_mem_Icc.mpr zero_le_one)
    exact le_trans (abs_nonneg _) h0
  have hpt : ∀ u : ℝ, |(vd D (pathMeas D.profile.val μ.val θ) (mixR D.profile.val μ.val θ u) -
      vd D (pathMeas D.profile.val μ.val θ) (QuantitativeFollowup.parisiQuantile D.profile.val u)) -
    (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
      vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))| ≤ δ * θ := by
    intro u
    have h := vd_sub_bound D (pathMeas D.profile.val μ.val θ) δ hδ
      (mixR D.profile.val μ.val θ u) (QuantitativeFollowup.parisiQuantile D.profile.val u)
      (mixR_mem D.profile.val μ.val θ u) (QuantitativeFollowup.parisiQuantile_mem D.profile.val u)
    have h2 := mul_le_mul_of_nonneg_left (abs_mixR_sub_le D.profile.val μ.val θ hθ u) hδ0
    have e : ∀ a b c d : ℝ, |(a - b) - (c - d)| = |(a - c) - (b - d)| := by
      intro a b c d
      congr 1
      ring
    rw [e]
    exact h.trans h2
  exact abs_integral_unit_le hpt

theorem Ed_limit (D : Trial) (μ : Profile D.s) (hprof : ProfileContinuityStatement)
    (hD : 0 < D.ρ) :
    Tendsto (fun θ => Ed D μ θ / θ) (𝓝[Icc (0:ℝ) 1 \ {0}] 0) (𝓝 0) := by
  unfold ProfileContinuityStatement at hprof
  have hmean := hprof.2.1
  have hqc : Continuous qClamp :=
    continuous_const.max (continuous_const.min continuous_id)
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro x hx
  have hx0 : Tendsto x atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp hx).1
  have hxS : ∀ᶠ j in atTop, x j ∈ Icc (0:ℝ) 1 \ {0} := hx.eventually self_mem_nhdsWithin
  have hq : Tendsto (fun j => 2 * qClamp (x j)) atTop (𝓝 0) := by
    have h := ((hqc.tendsto 0).comp hx0).const_mul 2
    simpa [qClamp_zero] using h
  have hdist : Tendsto (fun j => Paper.parisiCDFDistance (pathProf D μ (x j)).val D.profile.val)
      atTop (𝓝 0) :=
    squeeze_zero (fun j => Paper.parisiCDFDistance_nonneg _ _)
      (fun j => cdf_dist_le D.profile.val μ.val (x j)) hq
  have hu := hmean D (fun j => pathProf D μ (x j)) hD hdist
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hunif := Metric.tendstoUniformly_iff.mp hu (ε / 2) (by linarith)
  filter_upwards [hunif, hxS] with j hj hxj
  have hpos : 0 < x j := lt_of_le_of_ne hxj.1.1 (fun h => hxj.2 h.symm)
  have hδ : ∀ p ∈ Icc (0:ℝ) 1,
      |QuantitativeFollowup.vectorMeanOverlapReal (n := D.N) (pathProf D μ (x j)).val D.β
          (1 - D.ρ) D.s (oldTimeBound D) p -
        QuantitativeFollowup.vectorMeanOverlapReal (n := D.N) D.profile.val D.β (1 - D.ρ) D.s
          (oldTimeBound D) p| ≤ ε / 2 := by
    intro p hp
    have h := hj ⟨p, hp⟩
    rw [Real.dist_eq, abs_sub_comm] at h
    rw [vMOR_eq_esoq D (pathProf D μ (x j)) p hp, vMOR_eq_esoq D D.profile p hp, esoq_self]
    exact h.le
  have hE := Ed_bound D μ (x j) (ε / 2) hxj.1 hδ
  simp only [Function.comp_apply, Real.dist_eq, sub_zero]
  rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  nlinarith [mul_pos hε hpos]

theorem map_shift_Ioo (s : ℝ) :
    (volume.restrict (Ioo 0 (1 - s))).map (fun w => s + w) = volume.restrict (Ioc s 1) := by
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  exact QuantitativeFollowup.volume_restrict_shift_Ioc s

def Mv (D : Trial) (φ : Paper.ParisiMeasure) (x : ℝ) : ℝ :=
  QuantitativeFollowup.vectorMeanOverlapReal (n := D.N) φ D.β (1 - D.ρ) D.s (oldTimeBound D) x

theorem target_eq (D : Trial) (μ : Profile D.s) :
    ∫ w, expectedSelfOverlap D (freeQuantile D w) * freeRankVelocity D μ w ∂freeRanks D.s =
      ∫ u, Mv D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u) *
        (QuantitativeFollowup.parisiQuantile μ.val u -
          QuantitativeFollowup.parisiQuantile D.profile.val u) ∂QuantitativeFollowup.unitQuantileLaw := by
  have hs0 : 0 ≤ D.s := D.floorRange.1.le
  have hs1 : D.s ∈ Ioc (0:ℝ) 1 := ⟨D.floorRange.1, by linarith [D.floorRange.2]⟩
  have hL : ∀ w : ℝ, expectedSelfOverlap D (freeQuantile D w) * freeRankVelocity D μ w =
      Mv D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val (D.s + w)) *
        (QuantitativeFollowup.parisiQuantile μ.val (D.s + w) -
          QuantitativeFollowup.parisiQuantile D.profile.val (D.s + w)) := by
    intro w
    have h1 := vMOR_eq_esoq D D.profile ((freeQuantile D w : Paper.Overlap) : ℝ)
      (freeQuantile D w).2
    rw [esoq_self] at h1
    have h2 : Mv D D.profile.val ((freeQuantile D w : Paper.Overlap) : ℝ) =
        expectedSelfOverlap D (freeQuantile D w) := h1
    have h3 : ((freeQuantile D w : Paper.Overlap) : ℝ) =
        QuantitativeFollowup.parisiQuantile D.profile.val (D.s + w) := rfl
    rw [h3] at h2
    have hv : freeRankVelocity D μ w =
        QuantitativeFollowup.parisiQuantile μ.val (D.s + w) -
          QuantitativeFollowup.parisiQuantile D.profile.val (D.s + w) := rfl
    rw [hv, ← h2]
  have hGm : Measurable (fun u => Mv D D.profile.val (QuantitativeFollowup.parisiQuantile
      D.profile.val u) * (QuantitativeFollowup.parisiQuantile μ.val u -
        QuantitativeFollowup.parisiQuantile D.profile.val u)) := by
    refine Measurable.mul ?_ ?_
    · exact (QuantitativeFollowup.continuous_vectorMeanOverlapReal (n := D.N) D.profile.val D.β
        (1 - D.ρ) D.s (oldTimeBound D)).measurable.comp
          (QuantitativeFollowup.parisiQuantile_measurable _)
    · exact (QuantitativeFollowup.parisiQuantile_measurable _).sub
        (QuantitativeFollowup.parisiQuantile_measurable _)
  simp only [hL]
  unfold freeRanks
  calc ∫ w, Mv D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val (D.s + w)) *
        (QuantitativeFollowup.parisiQuantile μ.val (D.s + w) -
          QuantitativeFollowup.parisiQuantile D.profile.val (D.s + w))
          ∂(volume.restrict (Ioo 0 (1 - D.s)))
      = ∫ u, Mv D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u) *
        (QuantitativeFollowup.parisiQuantile μ.val u -
          QuantitativeFollowup.parisiQuantile D.profile.val u)
          ∂((volume.restrict (Ioo 0 (1 - D.s))).map (fun w => D.s + w)) :=
        (integral_map (measurable_const.add measurable_id).aemeasurable
          hGm.aestronglyMeasurable).symm
    _ = ∫ u, Mv D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u) *
        (QuantitativeFollowup.parisiQuantile μ.val u -
          QuantitativeFollowup.parisiQuantile D.profile.val u)
          ∂(volume.restrict (Ioc D.s 1)) := by rw [map_shift_Ioo]
    _ = ∫ u, Mv D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u) *
        (QuantitativeFollowup.parisiQuantile μ.val u -
          QuantitativeFollowup.parisiQuantile D.profile.val u)
          ∂(volume.restrict (Ioc 0 1)) := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Ioc_subset_Ioc_left hs0) ?_).symm
        intro x hx
        have hxs : x ≤ D.s := by
          by_contra h
          push_neg at h
          exact hx.2 ⟨h, hx.1.2⟩
        have e0 : QuantitativeFollowup.parisiQuantile D.profile.val x = 0 :=
          congrArg Subtype.val (QuantitativeFollowup.parisiOverlapQuantile_root D.profile.val D.s
            D.profile.property ⟨hx.1.1, hxs⟩)
        have e1 : QuantitativeFollowup.parisiQuantile μ.val x = 0 :=
          congrArg Subtype.val (QuantitativeFollowup.parisiOverlapQuantile_root μ.val D.s
            μ.property ⟨hx.1.1, hxs⟩)
        simp only [e0, e1, sub_zero, mul_zero]

theorem F_lower_vd (D : Trial) (μ ν : Paper.ParisiMeasure) (hD : 0 < D.ρ) :
    fieldSpeed D.β D.ρ / 2 * ((∫ q, vd D μ (q : ℝ) ∂(ν : Measure Paper.Overlap)) -
        ∫ q, vd D μ (q : ℝ) ∂(μ : Measure Paper.Overlap)) ≤
      QuantitativePaper.vectorMeasureFunctional D.N ν D.β (1 - D.ρ) D.s -
        QuantitativePaper.vectorMeasureFunctional D.N μ D.β (1 - D.ρ) D.s := by
  have e : fieldSpeed D.β D.ρ / 2 = D.β ^ 2 * D.ρ / 2 := by
    unfold fieldSpeed
    ring
  rw [e]
  exact F_lower D.N D.positiveSize μ ν D.β D.ρ D.s D.positiveBeta.ne' hD
    (le_of_lt D.floorRange.1)

theorem F_upper_vd (D : Trial) (μ ν : Paper.ParisiMeasure) (hD : 0 < D.ρ) :
    QuantitativePaper.vectorMeasureFunctional D.N ν D.β (1 - D.ρ) D.s -
        QuantitativePaper.vectorMeasureFunctional D.N μ D.β (1 - D.ρ) D.s ≤
      fieldSpeed D.β D.ρ / 2 * ((∫ q, vd D ν (q : ℝ) ∂(ν : Measure Paper.Overlap)) -
        ∫ q, vd D ν (q : ℝ) ∂(μ : Measure Paper.Overlap)) := by
  have e : fieldSpeed D.β D.ρ / 2 = D.β ^ 2 * D.ρ / 2 := by
    unfold fieldSpeed
    ring
  rw [e]
  exact F_upper D.N D.positiveSize μ ν D.β D.ρ D.s D.positiveBeta.ne' hD
    (le_of_lt D.floorRange.1)

theorem sandwich_pair (D : Trial) (μ : Profile D.s) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hD : 0 < D.ρ) :
    fieldSpeed D.β D.ρ / 2 * (∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
        vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) ≤
      QuantitativePaper.vectorMeasureFunctional D.N (pathMeas D.profile.val μ.val θ) D.β
          (1 - D.ρ) D.s -
        QuantitativePaper.vectorMeasureFunctional D.N D.profile.val D.β (1 - D.ρ) D.s := by
  have h := F_lower_vd D D.profile.val (pathMeas D.profile.val μ.val θ) hD
  rw [deficit_path_diff D D.profile.val D.profile.val μ.val θ] at h
  exact h

theorem sandwich_pair_up (D : Trial) (μ : Profile D.s) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hD : 0 < D.ρ) :
    QuantitativePaper.vectorMeasureFunctional D.N (pathMeas D.profile.val μ.val θ) D.β
          (1 - D.ρ) D.s -
        QuantitativePaper.vectorMeasureFunctional D.N D.profile.val D.β (1 - D.ρ) D.s ≤
      fieldSpeed D.β D.ρ / 2 * (Ed D μ θ + ∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
        vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) := by
  have h := F_upper_vd D D.profile.val (pathMeas D.profile.val μ.val θ) hD
  rw [deficit_path_diff D (pathMeas D.profile.val μ.val θ) D.profile.val μ.val θ] at h
  have hsplit : (∫ u, (vd D (pathMeas D.profile.val μ.val θ) (mixR D.profile.val μ.val θ u) -
      vd D (pathMeas D.profile.val μ.val θ) (QuantitativeFollowup.parisiQuantile D.profile.val u))
        ∂QuantitativeFollowup.unitQuantileLaw) =
      Ed D μ θ + ∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
        vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw := by
    unfold Ed
    have hA1 : Integrable (fun u => vd D (pathMeas D.profile.val μ.val θ)
        (mixR D.profile.val μ.val θ u)) QuantitativeFollowup.unitQuantileLaw :=
      integrable_vDef_mix D.N _ D.profile.val μ.val D.β (1 - D.ρ) D.s (oldTimeBound D) θ
    have hA2 : Integrable (fun u => vd D (pathMeas D.profile.val μ.val θ)
        (QuantitativeFollowup.parisiQuantile D.profile.val u))
          QuantitativeFollowup.unitQuantileLaw :=
      integrable_vDef_quant D.N _ D.profile.val D.β (1 - D.ρ) D.s (oldTimeBound D)
    have hB1 : Integrable (fun u => vd D D.profile.val (mixR D.profile.val μ.val θ u))
        QuantitativeFollowup.unitQuantileLaw :=
      integrable_vDef_mix D.N _ D.profile.val μ.val D.β (1 - D.ρ) D.s (oldTimeBound D) θ
    have hB2 : Integrable (fun u => vd D D.profile.val (QuantitativeFollowup.parisiQuantile
        D.profile.val u)) QuantitativeFollowup.unitQuantileLaw :=
      integrable_vDef_quant D.N _ D.profile.val D.β (1 - D.ρ) D.s (oldTimeBound D)
    have hf : Integrable (fun u => (vd D (pathMeas D.profile.val μ.val θ)
        (mixR D.profile.val μ.val θ u) - vd D (pathMeas D.profile.val μ.val θ)
          (QuantitativeFollowup.parisiQuantile D.profile.val u)) -
        (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
          vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u)))
        QuantitativeFollowup.unitQuantileLaw :=
      (hA1.sub hA2).sub (hB1.sub hB2)
    have hg : Integrable (fun u => vd D D.profile.val (mixR D.profile.val μ.val θ u) -
        vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
        QuantitativeFollowup.unitQuantileLaw :=
      hB1.sub hB2
    rw [← integral_add hf hg]
    exact integral_congr_ae (ae_of_all _ (fun u => by ring))
  rw [hsplit] at h
  have e : fieldSpeed D.β D.ρ / 2 * (Ed D μ θ + ∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
        vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) = fieldSpeed D.β D.ρ / 2 * (Ed D μ θ + ∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
        vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) := rfl
  exact h

theorem integrable_QV (μ₀ μ₁ : Paper.ParisiMeasure) :
    Integrable (fun u => QuantitativeFollowup.parisiQuantile μ₀ u *
      (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u))
      QuantitativeFollowup.unitQuantileLaw := by
  refine integrable_unit_of_bdd ((QuantitativeFollowup.parisiQuantile_measurable μ₀).mul
    ((QuantitativeFollowup.parisiQuantile_measurable μ₁).sub
      (QuantitativeFollowup.parisiQuantile_measurable μ₀))) 1 (fun u => ?_)
  have h := QuantitativeFollowup.parisiQuantile_mem μ₀ u
  have hv := abs_quant_diff_le μ₀ μ₁ u
  rw [abs_mul, abs_of_nonneg h.1]
  nlinarith [abs_nonneg (QuantitativeFollowup.parisiQuantile μ₁ u -
    QuantitativeFollowup.parisiQuantile μ₀ u), h.2]

theorem integrable_MV (D : Trial) (μ₀ μ₁ : Paper.ParisiMeasure) :
    Integrable (fun u => Mv D μ₀ (QuantitativeFollowup.parisiQuantile μ₀ u) *
      (QuantitativeFollowup.parisiQuantile μ₁ u - QuantitativeFollowup.parisiQuantile μ₀ u))
      QuantitativeFollowup.unitQuantileLaw := by
  refine integrable_unit_of_bdd ((((QuantitativeFollowup.continuous_vectorMeanOverlapReal
    (n := D.N) μ₀ D.β (1 - D.ρ) D.s (oldTimeBound D)).measurable.comp
      (QuantitativeFollowup.parisiQuantile_measurable μ₀)).mul
    ((QuantitativeFollowup.parisiQuantile_measurable μ₁).sub
      (QuantitativeFollowup.parisiQuantile_measurable μ₀)))) 1 (fun u => ?_)
  have h : 0 ≤ Mv D μ₀ (QuantitativeFollowup.parisiQuantile μ₀ u) ∧
      Mv D μ₀ (QuantitativeFollowup.parisiQuantile μ₀ u) ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlapReal_nonneg_le_one (n := D.N) μ₀ D.β (1 - D.ρ)
      D.s (oldTimeBound D) (QuantitativeFollowup.parisiQuantile μ₀ u)
  have hv := abs_quant_diff_le μ₀ μ₁ u
  have hm : |Mv D μ₀ (QuantitativeFollowup.parisiQuantile μ₀ u)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [abs_mul]
  exact mul_le_one₀ hm (abs_nonneg _) hv

theorem rank_identity (D : Trial) (μ : Profile D.s) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    ∀ᵐ w ∂freeRanks D.s,
      canonicalFreeRank (atProfile D (pathProf D μ θ)) w =
        canonicalFreeRank D w + θ * freeRankVelocity D μ w := by
  have hs0 : 0 ≤ D.s := D.floorRange.1.le
  have hq := pathMeas_quantile_ae D.profile.val μ.val θ
  have hq' : ∀ᵐ u ∂(volume.restrict (Ioc D.s 1)),
      QuantitativeFollowup.parisiQuantile (pathMeas D.profile.val μ.val θ) u =
        mixR D.profile.val μ.val θ u :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hs0) hq
  have hPset : MeasurableSet {u : ℝ | QuantitativeFollowup.parisiQuantile
      (pathMeas D.profile.val μ.val θ) u = mixR D.profile.val μ.val θ u} :=
    measurableSet_eq_fun (QuantitativeFollowup.parisiQuantile_measurable _)
      (measurable_mixR _ _ _)
  rw [← map_shift_Ioo D.s] at hq'
  have hw : ∀ᵐ w ∂(volume.restrict (Ioo 0 (1 - D.s))),
      QuantitativeFollowup.parisiQuantile (pathMeas D.profile.val μ.val θ) (D.s + w) =
        mixR D.profile.val μ.val θ (D.s + w) :=
    (ae_map_iff (measurable_const.add measurable_id).aemeasurable hPset).mp hq'
  unfold freeRanks
  filter_upwards [hw] with w hw'
  show QuantitativeFollowup.parisiQuantile (pathMeas D.profile.val μ.val θ) (D.s + w) =
    QuantitativeFollowup.parisiQuantile D.profile.val (D.s + w) +
      θ * (QuantitativeFollowup.parisiQuantile μ.val (D.s + w) -
        QuantitativeFollowup.parisiQuantile D.profile.val (D.s + w))
  rw [hw', mixR_eq D.profile.val μ.val θ hθ]

theorem core_deriv (D : Trial) (μ : Profile D.s) (hprof : ProfileContinuityStatement)
    (hD : 0 < D.ρ) :
    HasDerivWithinAt (fun θ => freeRankEntropy (atProfile D (pathProf D μ θ)))
      (-(fieldSpeed D.β D.ρ / 2) * ∫ w, expectedSelfOverlap D (freeQuantile D w) *
        freeRankVelocity D μ w ∂freeRanks D.s) (Icc (0:ℝ) 1) 0 := by
  rw [target_eq D μ, hasDerivWithinAt_iff_tendsto_slope]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = fieldSpeed D.β D.ρ / 2 := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨I1, hI1⟩ : ∃ x : ℝ, x = ∫ u, QuantitativeFollowup.parisiQuantile D.profile.val u *
      (QuantitativeFollowup.parisiQuantile μ.val u -
        QuantitativeFollowup.parisiQuantile D.profile.val u) ∂QuantitativeFollowup.unitQuantileLaw :=
    ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ x : ℝ, x = ∫ u, (QuantitativeFollowup.parisiQuantile μ.val u -
      QuantitativeFollowup.parisiQuantile D.profile.val u) ^ 2
        ∂QuantitativeFollowup.unitQuantileLaw := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ x : ℝ, x = ∫ u, (QuantitativeFollowup.parisiQuantile D.profile.val u -
      Mv D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u)) *
        (QuantitativeFollowup.parisiQuantile μ.val u -
          QuantitativeFollowup.parisiQuantile D.profile.val u)
        ∂QuantitativeFollowup.unitQuantileLaw := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ x : ℝ, x = ∫ u, Mv D D.profile.val
      (QuantitativeFollowup.parisiQuantile D.profile.val u) *
        (QuantitativeFollowup.parisiQuantile μ.val u -
          QuantitativeFollowup.parisiQuantile D.profile.val u)
        ∂QuantitativeFollowup.unitQuantileLaw := ⟨_, rfl⟩
  rw [← hG]
  have hAG : A = I1 - G := by
    rw [hA, hI1, hG, ← integral_sub (integrable_QV D.profile.val μ.val)
      (integrable_MV D D.profile.val μ.val)]
    congr 1
    funext u
    ring
  have hKd : ∀ θ ∈ Icc (0:ℝ) 1,
      (∫ s in (0:ℝ)..1, s * Paper.parisiCDF (pathMeas D.profile.val μ.val θ) s) -
        (∫ s in (0:ℝ)..1, s * Paper.parisiCDF D.profile.val s) =
      (-θ) * I1 - (θ ^ 2 / 2) * I2 := by
    intro θ hθ
    rw [hI1, hI2]
    exact K_diff_eq D.profile.val μ.val θ hθ
  have hH : ∀ θ, freeRankEntropy (atProfile D (pathProf D μ θ)) =
      QuantitativePaper.vectorMeasureFunctional D.N (pathMeas D.profile.val μ.val θ) D.β
          (1 - D.ρ) D.s +
        c * ∫ x in (0:ℝ)..1, x * Paper.parisiCDF (pathMeas D.profile.val μ.val θ) x := by
    intro θ
    rw [hc]
    rfl
  have hH0 : freeRankEntropy (atProfile D (pathProf D μ 0)) =
      QuantitativePaper.vectorMeasureFunctional D.N D.profile.val D.β (1 - D.ρ) D.s +
        c * ∫ x in (0:ℝ)..1, x * Paper.parisiCDF D.profile.val x := by
    rw [hH 0, pathMeas_zero]
  have hlow1 : Tendsto (fun θ : ℝ => c * ((∫ u, (vd D D.profile.val
        (mixR D.profile.val μ.val θ u) - vd D D.profile.val
          (QuantitativeFollowup.parisiQuantile D.profile.val u))
        ∂QuantitativeFollowup.unitQuantileLaw) / θ))
      (𝓝[Icc (0:ℝ) 1 \ {0}] 0) (𝓝 (c * A)) := by
    rw [hA]
    exact (lower_limit D.N D.profile.val μ.val D.β (1 - D.ρ) D.s (oldTimeBound D)).const_mul c
  have hKlim : Tendsto (fun θ : ℝ => c * (-I1 - θ / 2 * I2)) (𝓝[Icc (0:ℝ) 1 \ {0}] 0)
      (𝓝 (c * (-I1 - 0 / 2 * I2))) :=
    ((continuous_const.mul (continuous_const.sub
      ((continuous_id.div_const 2).mul continuous_const))).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have hL := hlow1.add hKlim
  have hLv : c * A + c * (-I1 - 0 / 2 * I2) = -c * G := by
    rw [hAG]
    ring
  rw [hLv] at hL
  have hEl := (Ed_limit D μ hprof hD).const_mul c
  have hU := hL.add hEl
  rw [mul_zero, add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθpos : 0 < θ := lt_of_le_of_ne hθ.1.1 (fun h => hθ.2 h.symm)
    have hθne : θ ≠ 0 := hθpos.ne'
    have hS := sandwich_pair D μ θ hθ.1 hD
    rw [← hc] at hS
    have hLθ : (c * ((∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
        vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
        ∂QuantitativeFollowup.unitQuantileLaw) / θ) + c * (-I1 - θ / 2 * I2)) * θ =
        c * (∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
          vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) + c * ((-θ) * I1 - (θ ^ 2 / 2) * I2) := by
      have e1 : c * ((∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
          vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) / θ) * θ =
          c * (∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
          vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) := by
        rw [mul_assoc, div_mul_cancel₀ _ hθne]
      rw [add_mul, e1]
      congr 1
      ring
    have hc1 : c * (∫ s in (0:ℝ)..1, s * Paper.parisiCDF (pathMeas D.profile.val μ.val θ) s) -
        c * (∫ s in (0:ℝ)..1, s * Paper.parisiCDF D.profile.val s) =
        c * ((-θ) * I1 - (θ ^ 2 / 2) * I2) := by
      rw [← hKd θ hθ.1]
      ring
    simp only [slope_def_field, sub_zero]
    rw [hH θ, hH0, le_div_iff₀ hθpos, hLθ]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθpos : 0 < θ := lt_of_le_of_ne hθ.1.1 (fun h => hθ.2 h.symm)
    have hθne : θ ≠ 0 := hθpos.ne'
    have hS2 := sandwich_pair_up D μ θ hθ.1 hD
    rw [← hc] at hS2
    have hLθ : (c * ((∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
        vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
        ∂QuantitativeFollowup.unitQuantileLaw) / θ) + c * (-I1 - θ / 2 * I2)) * θ =
        c * (∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
          vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) + c * ((-θ) * I1 - (θ ^ 2 / 2) * I2) := by
      have e1 : c * ((∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
          vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) / θ) * θ =
          c * (∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
          vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) := by
        rw [mul_assoc, div_mul_cancel₀ _ hθne]
      rw [add_mul, e1]
      congr 1
      ring
    have hEd : c * (Ed D μ θ / θ) * θ = c * Ed D μ θ := by
      rw [mul_assoc, div_mul_cancel₀ _ hθne]
    have hc1 : c * (∫ s in (0:ℝ)..1, s * Paper.parisiCDF (pathMeas D.profile.val μ.val θ) s) -
        c * (∫ s in (0:ℝ)..1, s * Paper.parisiCDF D.profile.val s) =
        c * ((-θ) * I1 - (θ ^ 2 / 2) * I2) := by
      rw [← hKd θ hθ.1]
      ring
    have hdist : c * (Ed D μ θ + ∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
        vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) =
        c * Ed D μ θ + c * (∫ u, (vd D D.profile.val (mixR D.profile.val μ.val θ u) -
          vd D D.profile.val (QuantitativeFollowup.parisiQuantile D.profile.val u))
          ∂QuantitativeFollowup.unitQuantileLaw) := by ring
    simp only [slope_def_field, sub_zero]
    rw [hH θ, hH0, div_le_iff₀ hθpos, add_mul, hLθ, hEd]
    linarith

theorem quantileTangentFreePositionVelocity_of_deps :
    ProfileContinuityStatement → QuantileTangentFreePositionVelocityStatement := by
  intro hprof
  unfold QuantileTangentFreePositionVelocityStatement
  intro D μ hD
  refine ⟨pathProf D μ, ?_, ?_⟩
  · unfold RankPositionPath
    exact ⟨pathProf_zero D μ, pathProf_one D μ, fun θ hθ => rank_identity D μ θ hθ⟩
  · intro path' hpath'
    unfold RankPositionPath at hpath'
    have heq : ∀ θ ∈ Icc (0:ℝ) 1, path' θ = pathProf D μ θ := fun θ hθ =>
      profile_eq_pathProf D μ (path' θ) θ hθ (hpath'.2.2 θ hθ)
    exact (core_deriv D μ hprof hD).congr
      (fun θ hθ => congrArg (fun X => freeRankEntropy (atProfile D X)) (heq θ hθ))
      (congrArg (fun X => freeRankEntropy (atProfile D X)) (heq 0 ⟨le_rfl, zero_le_one⟩))

end SKUpper
