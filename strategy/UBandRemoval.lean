module
public import UPhysicalTrimPrice
public import URankRetained
public import UTrimScale
public import UCoarseScale

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1600000 in
theorem band_removal_price (O D : Trial) (hMoment : MomentTrial D) (hClock : VarianceClockGeometry D)
    (i : ℕ) {top C Δ : ℝ} (F : CDFControls D top C Δ)
    (hCDF : Continuous (fun q : Level => cdf D q))
    (hβ : 1 ≤ D.β)
    (hA : 1 ≤ D.ρ/hardStart D.N)
    (hEarly : D.ρ/hardStart D.N ≤ (radius D.N)^(-(7/20:ℝ)))
    (hRank : (D.ρ/hardStart D.N)^(-(501/500:ℝ)) ≤ bandValue D.s i)
    (hV : bandValue D.s i ≤ 1) (hΔ : Δ ≤ bandValue D.s i)
    (hFine : fineMeasure O D (bandValue D.s i) ≤
      ENNReal.ofReal (fineDensity (D.ρ/hardStart D.N) (bandValue D.s i)) • levelLength) :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let v := bandValue D.s i
    let H := rankWidth r A
    let W := width r A
    let K := upperSlope A v
    let θ := BandIntervalAxis.coordinate D .scalar
    let ν := baseBand O D top A i
    ∃ S : Finset (ℝ×ℝ),
      (∀ p ∈ S, H ≤ 2*p.2) ∧ (S.card:ℝ)*(K*H) ≤ 2*v ∧
      (∑ p ∈ S, 10*p.2) ≤ 10*v/K ∧
      (∀ x ∉ coarseDiscard S, ∀ a b : ℝ, x ∈ Icc a b →
        (((freeMeasure D).restrict (cdfBand D i)).map θ).real (Icc a b) ≤ K*(b-a+H)) ∧
      (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂ν) ≤
        (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂coarseRetainedBand O D top A W i S) +
          (trimPriceConstant D.β (3*C)+coarsePriceConstant D.β)*r^2*A^(-(1001/1000:ℝ)) := by
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  let v := bandValue D.s i
  let H := rankWidth r A
  let W := width r A
  let K := upperSlope A v
  let θ := BandIntervalAxis.coordinate D .scalar
  let ν := baseBand O D top A i
  let m := W/flankFactor A v
  let νt := trimmedMeasure ν W m
  let R := 3*C*v
  let f := clippedPhysicalVarianceAt D (H^2)
  have hr : 0 < r := radius_pos D.positiveSize
  have hr₁ : r ≤ 1 := by
    unfold r radius
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast D.positiveSize) (by norm_num)
  have hA₀ := zero_lt_one.trans_le hA
  have hv := (Real.rpow_pos_of_pos hA₀ _).trans_le hRank
  have hC := zero_le_one.trans F.constant
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hW : 0 < W := by unfold W width; positivity
  have hK : 0 < K := by unfold K; rw [upperSlope_eq hA₀]; positivity
  have hFine₀ : 0 ≤ fineDensity A v := by unfold fineDensity; positivity
  have hm : 0 ≤ m := by unfold m flankFactor; positivity
  have hSide := discard_side_condition hr hr₁ hA hEarly
  have hM : clockMass D.N D.β D.ρ * v = D.β^2*A*v/r^3 := by
    rw [physical_clockMass D.positiveSize rfl]
    change D.β^2*A/r^3*v = _
    ring
  obtain ⟨S,hRad,hCount,hLen,hCoarse⟩ := coarse_band_cover D hClock i hK hH
  refine ⟨S,hRad,hCount,hLen,hCoarse,?_⟩
  have hFreeFin : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hνFin : IsFiniteMeasure ν := isFiniteMeasure_of_le (freeMeasure D)
    ((baseBand_le O D top A i).2.trans Measure.restrict_le_self)
  have hνt : νt ≤ ν := Measure.restrict_le_self
  have hνtFin : IsFiniteMeasure νt := isFiniteMeasure_of_le ν hνt
  obtain ⟨b,hb,hνR⟩ := closedBand_upper F hv hΔ (baseBand_ae O D top A i hCDF)
  have hR : ∀ᵐ q : Level ∂ν, (q:ℝ) ≤ R := hνR.mono fun q hq =>
    (show (q:ℝ) ≤ b from hq).trans hb
  have ht₀ := physical_trim_clipped_price D hMoment hClock i ν (baseBand_le O D top A i).2
    hW hm (show 0 ≤ R by unfold R; positivity) hFine₀ (sq_nonneg H)
    ((baseBand_le O D top A i).1.trans hFine) hR
  dsimp only at ht₀
  rw [show bandValue D.s i = v from rfl,hM] at ht₀
  have ht := ht₀.trans (trim_price_scale hβ hr hA hRank (show 0 ≤ 3*C by positivity)
    (show 0 ≤ R by unfold R; positivity) (show R ≤ (3*C)*v from le_rfl) hSide)
  obtain ⟨hn₁,hprice⟩ := coarse_price_scale hβ hr hA hRank hV hSide
  have hS₀ (p : ℝ×ℝ) (hp : p ∈ S) : 0 ≤ p.2 := by linarith only [hH,hRad p hp]
  have hCount' : (S.card:ℝ) ≤ 2*v/(K*H) := (le_div_iff₀ (mul_pos hK hH)).mpr hCount
  have hc₀ := coarse_clipped_price D hMoment hClock i S hS₀
    (hνt.trans (baseBand_le O D top A i).2) (sq_nonneg H) (zero_lt_one.trans_le hn₁) hCount' hLen
  dsimp only at hc₀
  rw [show bandValue D.s i = v from rfl,hM] at hc₀
  have hc := hc₀.trans hprice
  have hI : Integrable f ν := by
    apply Integrable.of_bound (clippedPhysicalVariance_measurable D _).aestronglyMeasurable (H^2)
    exact .of_forall fun q => by simpa only [Real.norm_eq_abs] using clipped_nonneg_bound D (sq_nonneg H) q
  have hKmeas : Measurable (BandIntervalAxis.coordinate D .scalar) :=
    (continuous_subtype_val.comp (varianceMap_continuous hClock)).measurable
  have hSplit := integral_add_compl (trimmedCarrier_measurable ν W m) hI
  have hSplit' := integral_add_compl (hKmeas (coarseDiscard_closed S).measurableSet).compl
    (hI.mono_measure hνt)
  rw [compl_compl] at hSplit'
  change (∫ q, f q ∂νt) + (∫ q in (trimmedCarrier ν W m)ᶜ, f q ∂ν) = ∫ q, f q ∂ν at hSplit
  change (∫ q, f q ∂coarseRetainedBand O D top A W i S) +
    (∫ q in θ ⁻¹' coarseDiscard S, f q ∂νt) = ∫ q, f q ∂νt at hSplit'
  change (∫ q, f q ∂ν) ≤ (∫ q, f q ∂coarseRetainedBand O D top A W i S) + _
  rw [← hSplit,← hSplit']
  exact (add_le_add (add_le_add_right hc (∫ q, f q ∂coarseRetainedBand O D top A W i S)) ht).trans_eq
    (by ring)

end
end SKSharp.UpperFlank
