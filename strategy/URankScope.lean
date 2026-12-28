module
public import URankRetained
public import UStripCoverage

@[expose] public section

open MeasureTheory Set SKUpper Filter

namespace SKSharp.UpperFlank
noncomputable section

def scheduledRanks (ζ : Measure Level) (r A : ℝ) (d j : ℕ) : Set ℝ :=
  goodRanks ζ (d+1) (fun i => 2*upperRankShift r A i)
    (upperGrowth A j) (2*upperRankShift r A d)

def scheduledRankLaw (ζ : Measure Level) (r A : ℝ) (d j : ℕ) : Measure ℝ :=
  volume.restrict (scheduledRanks ζ r A d j)

theorem scheduledRanks_measurable {ζ : Measure Level} [IsFiniteMeasure ζ]
    (r A : ℝ) (d j : ℕ) : MeasurableSet (scheduledRanks ζ r A d j) :=
  goodRanks_measurable _ _ _ _

theorem scheduled_rank_discard {D : Trial} {ζ : Measure Level} [IsFiniteMeasure ζ]
    {r A v top C Δ : ℝ} {d j : ℕ} (F : CDFControls D top C Δ)
    (hr : 0 < r) (hA : 1 ≤ A) (hv : 0 < v) (hΔ : Δ ≤ v)
    (hζ : ∀ᵐ q ∂ζ, q ∈ closedBand D top A v)
    (hEnd : 2*upperRankShift r A d ≤ v/upperGrowth A j) :
    (volume.restrict (Ioo 0 (ζ.real univ))).real (scheduledRanks ζ r A d j)ᶜ ≤
      (1+6*C)*(v/upperGrowth A j) := by
  obtain ⟨b,hb,hζ'⟩ := closedBand_upper F hv hΔ hζ
  have hA₀ := zero_lt_one.trans_le hA
  have hP : 0 < upperGrowth A j := by unfold upperGrowth; positivity
  have hShift (i : ℕ) : 0 < 2*upperRankShift r A i := mul_pos (by norm_num) (upperRankShift_pos hr hA₀ i)
  have h := goodRanks_discard_le (d:=d+1) hζ' hShift hP (hShift d).le
  exact (h.trans (add_le_add hEnd (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hb hP.le) (by norm_num)))).trans_eq (by ring)

set_option maxHeartbeats 1300000 in
theorem scheduled_stage_ae {T : Type*} [MeasurableSpace T]
    {D : Trial} {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ]
    {χ : Measure T} {x : T → ℝ} {r A v : ℝ} {d j i : ℕ} {S : Finset (ℝ×ℝ)}
    (hx : Measurable x) (hχ : χ.map x ≤ scheduledRankLaw ζ r A d j)
    (hClock : VarianceClockGeometry D) (hr : 0 < r) (hA : 16 ≤ A)
    (hv : 0 < v) (hv₁ : v ≤ 1)
    (hζ : ζ ≤ ENNReal.ofReal (fineDensity A v) • levelLength) (hν : ζ ≤ ν)
    (hGood : ∀ᵐ q ∂ζ, BandIntervalAxis.coordinate D .scalar q ∉ coarseDiscard S)
    (hCoarse : ∀ y ∉ coarseDiscard S, ∀ a b : ℝ, y ∈ Icc a b →
      (ν.map (BandIntervalAxis.coordinate D .scalar)).real (Icc a b) ≤
        upperSlope A v*(b-a+rankWidth r A))
    (hi : i ≤ d) :
    let l := upperRankShift r A i
    let h := upperShift r A i
    let P := upperGrowth A j*(2:ℝ)^i
    ∀ᵐ z ∂χ, ∀ s ∈ Icc 0 (l/2),
      let q := rankMark ζ s (x z)
      let p := rankMark ζ l (x z)
      let p' := rankMark ζ (2*l) (x z)
      h ≤ fineDensity A v*((p:ℝ)-(q:ℝ)) ∧
      h ≤ (varianceMap D p':ℝ)-(varianceMap D p:ℝ) ∧
      (p':ℝ)-(q:ℝ) ≤ 2*P*l ∧
      (varianceMap D p':ℝ)-(varianceMap D q:ℝ) ≤ 8*P*l := by
  let l := upperRankShift r A i
  let L := 2*upperRankShift r A d
  have hA₀ : 0 < A := (by norm_num : (0:ℝ) < 16).trans_le hA
  have hl := upperRankShift_pos hr hA₀ i
  have hL : 2*l ≤ L := mul_le_mul_of_nonneg_left
    (upperRankShift_mono hr.le hA₀.le hi) (by norm_num)
  have hX : ∀ᵐ z ∂χ, x z ∈ scheduledRanks ζ r A d j := ae_of_ae_map hx.aemeasurable
    ((ae_restrict_mem (scheduledRanks_measurable (ζ:=ζ) r A d j)).filter_mono (ae_mono hχ))
  have hRanks : ∀ᵐ z ∂χ, x z+l ∈ Ioo 0 (ζ.real univ) :=
    hX.mono fun _ hz => (goodRanks_shift hz).1 _ ⟨hl.le, by linarith only [hl,hL]⟩
  have hm : ∀ᵐ z ∂χ, BandIntervalAxis.coordinate D .scalar
      (rankMark ζ l (x z)) ∉ coarseDiscard S :=
    rankMark_list_ae hx (hχ.trans Measure.restrict_le_self) hRanks hGood
  filter_upwards [hX,hm] with z hz hCoarse'
  intro s hs
  exact scheduled_rank_geometry hClock hr hA hv hv₁ hζ hν hi hs.1 hs.2 hz (hCoarse _ hCoarse')

end
end SKSharp.UpperFlank
