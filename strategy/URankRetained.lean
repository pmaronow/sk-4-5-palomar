module
public import URankTwoBands
public import URankScheduledGeometry

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def baseBand (O D : Trial) (top A : ℝ) (i : ℕ) : Measure Level :=
  let v := bandValue D.s i
  (fineMeasure O D v).restrict (cdfBand D i ∩ closedBand D top A v)

def coarseRetainedBand (O D : Trial) (top A W : ℝ) (i : ℕ) (s : Finset (ℝ×ℝ)) :
    Measure Level :=
  (trimmedMeasure (baseBand O D top A i) W (W/flankFactor A (bandValue D.s i))).restrict
    ((BandIntervalAxis.coordinate D .scalar) ⁻¹' (coarseDiscard s)ᶜ)

theorem baseBand_le (O D : Trial) (top A : ℝ) (i : ℕ) :
    baseBand O D top A i ≤ fineMeasure O D (bandValue D.s i) ∧
    baseBand O D top A i ≤ (freeMeasure D).restrict (cdfBand D i) := by
  exact ⟨Measure.restrict_le_self,
    Measure.restrict_mono inter_subset_left (fineMeasure_free _ _ _)⟩

theorem baseBand_ae (O D : Trial) (top A : ℝ) (i : ℕ)
    (hCDF : Continuous (fun q : Level => cdf D q)) :
    ∀ᵐ z ∂baseBand O D top A i, z ∈ closedBand D top A (bandValue D.s i) :=
  (ae_restrict_mem (closedBand_closed hCDF).measurableSet).filter_mono
    (ae_mono (Measure.restrict_mono_set _ inter_subset_right))

theorem coarseRetainedBand_ae {O D : Trial} {top A W : ℝ} {i : ℕ} {s : Finset (ℝ×ℝ)}
    (hClock : VarianceClockGeometry D) :
    ∀ᵐ z ∂coarseRetainedBand O D top A W i s,
      BandIntervalAxis.coordinate D .scalar z ∉ coarseDiscard s := by
  have hm : Measurable (BandIntervalAxis.coordinate D .scalar) :=
    (continuous_subtype_val.comp (varianceMap_continuous hClock)).measurable
  exact ae_restrict_mem (hm (coarseDiscard_closed s).measurableSet.compl)

theorem coarseRetainedBand_le {O D : Trial} {top A W : ℝ} {i : ℕ} {s : Finset (ℝ×ℝ)} :
    let v := bandValue D.s i
    coarseRetainedBand O D top A W i s ≤
      trimmedMeasure (baseBand O D top A i) W (W/flankFactor A v) := Measure.restrict_le_self

theorem closedBand_upper {D : Trial} {top C A v Δ : ℝ} (F : CDFControls D top C Δ)
    (hv : 0 < v) (hΔ : Δ ≤ v) {ζ : Measure Level}
    (hζ : ∀ᵐ q ∂ζ, q ∈ closedBand D top A v) :
    ∃ b : Level, (b:ℝ) ≤ 3*C*v ∧ ∀ᵐ q ∂ζ, q ≤ b := by
  let b := SKSharp.Path.level (min 1 (3*C*v))
  have h : min 1 (3*C*v) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (by positivity [F.constant]),min_le_left _ _⟩
  have hb : (b:ℝ) = min 1 (3*C*v) :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one h)
  refine ⟨b,hb ▸ min_le_right _ _,?_⟩
  filter_upwards [hζ] with q hq
  have hv' : cdf D q+Δ ≤ 3*v := by linarith only [hq.1.2,hΔ]
  have hq' : (q:ℝ) ≤ 3*C*v := (F.growth q q.prop).trans
    ((mul_le_mul_of_nonneg_left hv' (zero_le_one.trans F.constant)).trans_eq (by ring))
  change (q:ℝ) ≤ b
  rw [hb]
  exact le_min q.prop.2 hq'

end
end SKSharp.UpperFlank
