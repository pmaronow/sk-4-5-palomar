module
public import URankScale

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1200000 in
theorem scheduled_rank_geometry {D : Trial} (hClock : VarianceClockGeometry D)
    {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ]
    {r A v x s : ℝ} {d j i : ℕ} (hr : 0 < r) (hA : 16 ≤ A) (hv : 0 < v) (hv₁ : v ≤ 1)
    (hζ : ζ ≤ ENNReal.ofReal (fineDensity A v) • levelLength) (hν : ζ ≤ ν)
    (hi : i ≤ d) (hs : 0 ≤ s) (hPrev : s ≤ upperRankShift r A i/2)
    (hx : x ∈ goodRanks ζ (d+1) (fun m => 2*upperRankShift r A m)
      (upperGrowth A j) (2*upperRankShift r A d))
    (hCoarse : ∀ a b : ℝ,
      (varianceMap D (rankMark ζ (upperRankShift r A i) x):ℝ) ∈ Icc a b →
      (ν.map (BandIntervalAxis.coordinate D .scalar)).real (Icc a b) ≤
        upperSlope A v*(b-a+rankWidth r A)) :
    let l := upperRankShift r A i
    let h := upperShift r A i
    let P := upperGrowth A j*(2:ℝ)^i
    let q := rankMark ζ s x
    let p := rankMark ζ l x
    let p' := rankMark ζ (2*l) x
    h ≤ fineDensity A v*((p:ℝ)-(q:ℝ)) ∧
    h ≤ (varianceMap D p':ℝ)-(varianceMap D p:ℝ) ∧
    (p':ℝ)-(q:ℝ) ≤ 2*P*l ∧
    (varianceMap D p':ℝ)-(varianceMap D q:ℝ) ≤ 8*P*l := by
  let h := upperShift r A i
  let l := upperRankShift r A i
  let L := 2*upperRankShift r A d
  let q := rankMark ζ s x
  let p := rankMark ζ l x
  let p' := rankMark ζ (2*l) x
  have hA₀ : 0 < A := (by norm_num : (0:ℝ) < 16).trans_le hA
  have hl := upperRankShift_pos hr hA₀ i
  have hL : 2*l ≤ L := mul_le_mul_of_nonneg_left
    (upperRankShift_mono hr.le hA₀.le hi) (by norm_num)
  obtain ⟨hEnd,hShift⟩ := goodRanks_shift hx
  have hE : x+2*l ≤ ζ.real univ := (hEnd (2*l) ⟨by positivity, hL⟩).2.le
  have hGood := hShift i (Nat.lt_succ_of_le hi) (by positivity : 0 ≤ 2*l) hL
  have hGood' : (p':ℝ)-(rankMark ζ 0 x:ℝ) ≤ 2*(upperGrowth A j*(2:ℝ)^i)*l :=
    hGood.trans_eq (by ring)
  let φ := BandIntervalAxis.coordinate D .scalar
  have hφ : StrictMono φ := fun p q hp => hClock.2.2.2.2.1 hp
  have hφm : Measurable φ := (continuous_subtype_val.comp (varianceMap_continuous hClock)).measurable
  have hLip (p q : Level) (hp : p ≤ q) : φ q-φ p ≤ 4*((q:ℝ)-p) := by
    rcases hp.eq_or_lt with rfl|h
    · simp
    · exact (hClock.2.2.2.2.2.2.2.1 p q h).2
  have hK : 0 ≤ fineDensity A v := by unfold fineDensity; positivity
  have hG : 0 < upperSlope A v := mul_pos (Real.rpow_pos_of_pos hA₀ _)
    (Real.sqrt_pos.mpr (mul_pos hA₀ hv))
  obtain ⟨hWidth,hCost⟩ := upperRankShift_pays hr hA hv hv₁ i
  exact rank_shift_geometry hφ hφm hLip hK hG hζ hν hx.1.1.le hs hPrev hWidth hE hCost hCoarse hGood'

end
end SKSharp.UpperFlank
