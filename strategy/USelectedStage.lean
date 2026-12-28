module
public import USelectedHistory
public import URankFullSpan
public import UStripDyadic

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1600000 in
theorem selected_history_stage {D : Trial} {ζ : Measure Level} [IsFiniteMeasure ζ]
    {π χ : Measure (Level×Level)} {r A W : ℝ} {d i m b : ℕ} {S : Finset (ℝ×ℝ)}
    (g : SelectedHistoryGeometry ζ π χ r A W d i) (hClock : VarianceClockGeometry D)
    (hr : 0 < r) (hA : 16 ≤ A) (hv : bandValue D.s b ≤ 1)
    (hζ : ζ ≤ ENNReal.ofReal (fineDensity A (bandValue D.s b)) • levelLength)
    (hν : ζ ≤ (freeMeasure D).restrict (cdfBand D b))
    (hBand : ∀ᵐ q ∂ζ, q ∈ cdfBand D b)
    (hGood : ∀ᵐ q ∂ζ, BandIntervalAxis.coordinate D .scalar q ∉ coarseDiscard S)
    (hCoarse : ∀ y ∉ coarseDiscard S, ∀ a b' : ℝ, y ∈ Icc a b' →
      (((freeMeasure D).restrict (cdfBand D b)).map (BandIntervalAxis.coordinate D .scalar)).real (Icc a b') ≤
        upperSlope A (bandValue D.s b)*(b'-a+rankWidth r A))
    (hPair : ∀ᵐ z ∂χ, z.2 ≤ z.1 ∧ (z.1:ℝ)-(z.2:ℝ) ≤ rankWidth r A ∧
      (varianceMap D z.1:ℝ)-(varianceMap D z.2:ℝ) ≤ rankWidth r A) (hm : m ≤ d) :
    let v := bandValue D.s b
    let l := upperRankShift r A m
    let h := upperShift r A m
    let R := upperTotalSpan r A i m
    let p := rankMark ζ l ∘ pairRank ζ
    let u := rankMark ζ (2*l) ∘ pairRank ζ
    let θ := BandIntervalAxis.coordinate D .scalar
    ∀ᵐ z ∂χ, z.2 ≤ z.1 ∧ z.1 ≤ p z ∧ p z ≤ u z ∧
      h ≤ fineDensity A v*((p z:ℝ)-(z.2:ℝ)) ∧ h ≤ θ (u z)-θ (p z) ∧
      ((u z:ℝ)-(z.2:ℝ) ≤ R) ∧ θ (u z)-θ z.2 ≤ R ∧ cdf D (u z)-cdf D z.2 ≤ R ∧
      ∀ s ∈ Icc 0 (l/2), h ≤ fineDensity A v*((p z:ℝ)-(rankMark ζ s (pairRank ζ z):ℝ)) := by
  let v := bandValue D.s b
  let l := upperRankShift r A m
  let h := upperShift r A m
  let R := upperTotalSpan r A i m
  let p := rankMark ζ l ∘ pairRank ζ
  let u := rankMark ζ (2*l) ∘ pairRank ζ
  let θ := BandIntervalAxis.coordinate D .scalar
  let ν := (freeMeasure D).restrict (cdfBand D b)
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((freeMeasure D).restrict (cdfBand D b)))
  have hv₀ : 0 < v := Geometry.bandValue_pos D b
  have hA₁ : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 16).trans hA
  have hA₀ := zero_lt_one.trans_le hA₁
  have hl : 0 < l := upperRankShift_pos hr hA₀ m
  have hlD : 2*l ≤ 2*upperRankShift r A d := mul_le_mul_of_nonneg_left (upperRankShift_mono hr.le hA₀.le hm) (by norm_num)
  have hpS : l ∈ Icc 0 (2*upperRankShift r A d) := ⟨hl.le,(by linarith only [hl] : l ≤ 2*l).trans hlD⟩
  have huS : 2*l ∈ Icc 0 (2*upperRankShift r A d) := ⟨by positivity,hlD⟩
  have hqBand := ae_of_ae_map measurable_snd.aemeasurable (hBand.filter_mono (ae_mono g.earlierMarginal))
  obtain ⟨hpRank,hpζ⟩ := g.rank_shift hpS
  obtain ⟨huRank,huζ⟩ := g.rank_shift huS
  have hpMeas : Measurable p := (rankMark_measurable ζ l).comp g.rankMeas
  have huMeas : Measurable u := (rankMark_measurable ζ (2*l)).comp g.rankMeas
  have hpGood : ∀ᵐ z ∂χ, θ (p z) ∉ coarseDiscard S :=
    ae_of_ae_map hpMeas.aemeasurable (hGood.filter_mono (ae_mono hpζ))
  have huBand : ∀ᵐ z ∂χ, u z ∈ cdfBand D b := ae_of_ae_map huMeas.aemeasurable (hBand.filter_mono (ae_mono huζ))
  have hStage := scheduled_stage_ae (ν:=ν) g.rankMeas g.rankMarginal hClock hr hA hv₀ hv hζ hν hGood hCoarse hm
  filter_upwards [g.latest,hPair,hqBand,hpGood,huBand,hpRank,huRank,hStage] with z hz hPair' hq hpg hu hpR huR hStage'
  have hp0 : z.1 ≤ p z := by
    rw [← hz]
    change restrictedQuantile ζ (pairRank ζ z+0) ≤ restrictedQuantile ζ (pairRank ζ z+l)
    rw [add_zero]
    have hLo : pairRank ζ z ≤ pairRank ζ z+l := le_add_of_nonneg_right hl.le
    exact quantile_monoOn (hLo.trans hpR.2.le) hpR.2.le hLo
  have hpu : p z ≤ u z :=
    quantile_monoOn hpR.2.le huR.2.le (by linarith only [hl])
  have hStage0 := hStage' 0 ⟨le_rfl,by positivity⟩
  dsimp only at hStage0
  rw [hz] at hStage0
  have hPos : 0 ≤ fineDensity A v := by unfold fineDensity; positivity
  have hGap : h ≤ fineDensity A v*((p z:ℝ)-(z.2:ℝ)) := by
    have hOrd : (z.2:ℝ) ≤ (z.1:ℝ) := hPair'.1
    exact hStage0.1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hOrd _) hPos)
  have hPhysical : (u z:ℝ)-(z.1:ℝ) ≤ 2*upperGrowth A i*(2:ℝ)^m*l :=
    hStage0.2.2.1.trans_eq (by unfold l; ring)
  have hScalar : θ (u z)-θ z.1 ≤ 8*upperGrowth A i*(2:ℝ)^m*l :=
    hStage0.2.2.2.trans_eq (by unfold l; ring)
  have hSpan := upper_total_span (j:=i) (i:=m) hClock hr hA₁ hv₀.le hv hPair'.1 hp0 hpu hq hu hPair'.2.1 hPair'.2.2
    hPhysical hScalar (hCoarse _ hpg)
  exact ⟨hPair'.1,hp0,hpu,hGap,hStage0.2.1,hSpan.1,hSpan.2.1,hSpan.2.2,fun s hs => (hStage' s hs).1⟩

end
end SKSharp.UpperFlank
