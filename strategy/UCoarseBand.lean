module
public import UCoarseVitali
public import UClippedFamily
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Metric SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open private bandMass from LowBands

theorem varianceMap_continuous {D : Trial} (hClock : VarianceClockGeometry D) :
    Continuous (varianceMap D) := by
  obtain ⟨e,he⟩ := hClock.2.2.2.1
  rw [← funext he]
  exact e.continuous

theorem coarse_band_cover (D : Trial) (hClock : VarianceClockGeometry D) (i : ℕ)
    {K H : ℝ} (hK : 0 < K) (hH : 0 < H) :
    let v := bandValue D.s i
    let θ := BandIntervalAxis.coordinate D .scalar
    let ν := (freeMeasure D).restrict (cdfBand D i)
    ∃ s : Finset (ℝ×ℝ), (∀ p ∈ s, H ≤ 2*p.2) ∧
      (s.card:ℝ)*(K*H) ≤ 2*v ∧ (∑ p ∈ s, 10*p.2) ≤ 10*v/K ∧
      ∀ x ∉ coarseDiscard s, ∀ a b : ℝ, x ∈ Icc a b →
        (ν.map θ).real (Icc a b) ≤ K*(b-a+H) := by
  let θ := BandIntervalAxis.coordinate D .scalar
  let ν := (freeMeasure D).restrict (cdfBand D i)
  let ζ := ν.map θ
  have hfin : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hC : Continuous θ := continuous_subtype_val.comp (varianceMap_continuous hClock)
  have hζ : IsFiniteMeasure ζ := Measure.isFiniteMeasure_map ν _
  obtain ⟨s,hR,hCard,hSum,hGood⟩ := coarse_discard ζ hK hH
  have hMass : ζ.real univ ≤ 2*bandValue D.s i := by
    change (ν.map θ).real univ ≤ _
    rw [measureReal_def,Measure.map_apply hC.measurable MeasurableSet.univ,preimage_univ]
    exact bandMass D i
  exact ⟨s,hR,hCard.trans hMass,hSum.trans
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMass hK.le) (by norm_num)).trans_eq (by ring)),
    hGood⟩

end
end SKSharp.UpperFlank
