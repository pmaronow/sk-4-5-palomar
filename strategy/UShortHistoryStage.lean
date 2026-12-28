module
public import UShortHistoryMarks

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.History

def upperHistoryLatest (r A : ℝ) (seed : Option ℝ) : Word → Option ℝ
  | [] => seed
  | b::w => some (upperChoiceShift r A w.length b)

theorem upperHistoryLatest_before {r A : ℝ} (hr : 0 < r) (hA : 0 < A)
    (w : Word) (seed : Option ℝ) (hseed : seed = none ∨ seed = some 0)
    {s : ℝ} (hs : upperHistoryLatest r A seed w = some s) :
    s ∈ Icc 0 (upperRankShift r A w.length/2) := by
  cases w with
  | nil =>
    change seed = some s at hs
    rcases hseed with rfl|rfl
    · cases hs
    · have he : s = 0 := (Option.some.inj hs).symm
      rw [he]
      exact ⟨le_rfl,by positivity [upperRankShift_pos hr hA 0]⟩
  | cons b w =>
    apply upperHistoryShifts_before hr hA
    change some (upperChoiceShift r A w.length b) = some s at hs
    rw [← Option.some.inj hs]
    exact List.mem_cons_self

set_option maxHeartbeats 1500000 in
theorem SelectedHistoryGeometry.latest_stage {D : Trial} {ζ : Measure Level} [IsFiniteMeasure ζ]
    {π χ : Measure (Level×Level)} {r A W : ℝ} {d i : ℕ} {v : ℝ}
    (g : SelectedHistoryGeometry ζ π χ r A W d i) (clock : VarianceClockGeometry D)
    (hr : 0 < r) (hA : 0 < A) (w : Word) (hw : w.length ≤ d)
    (seed : Option ℝ) (hseed : seed = none ∨ seed = some 0)
    (hPair : ∀ᵐ z ∂χ, z.2 ≤ z.1) :
    let m := w.length
    let l := upperRankShift r A m
    let h := upperShift r A m
    let R := upperTotalSpan r A i m
    let p := rankMark ζ l ∘ pairRank ζ
    let u := rankMark ζ (2*l) ∘ pairRank ζ
    let θ := BandIntervalAxis.coordinate D .scalar
    let t := rankHistoryMark ζ (pairRank ζ) Prod.snd (upperHistoryLatest r A seed w)
    (∀ᵐ z ∂χ, h ≤ fineDensity A v*((p z:ℝ)-(z.2:ℝ)) ∧
      (u z:ℝ)-(z.2:ℝ) ≤ R ∧ θ (u z)-θ z.2 ≤ R ∧ cdf D (u z)-cdf D z.2 ≤ R ∧ p z ≤ u z ∧
      ∀ s ∈ Icc 0 (l/2), h ≤ fineDensity A v*((p z:ℝ)-(rankMark ζ s (pairRank ζ z):ℝ))) →
    ∀ᵐ z ∂χ, t z < p z ∧ p z ≤ u z ∧
      h ≤ fineDensity A v*((p z:ℝ)-(t z:ℝ)) ∧
      (u z:ℝ)-(t z:ℝ) ≤ R ∧ θ (u z)-θ (t z) ≤ R ∧ cdf D (u z)-cdf D (t z) ≤ R := by
  intro m l h R p u θ t hStage
  have h₀ : 0 < h := upperShift_pos hr hA m
  have hl : 0 < l := upperRankShift_pos hr hA m
  have hlD : l ≤ upperRankShift r A d := upperRankShift_mono hr.le hA.le hw
  have hθ : Monotone θ := clock.2.2.2.2.1.monotone
  have hF : 0 ≤ fineDensity A v := by unfold fineDensity; positivity
  have hCDF := Paper.parisiCDF_monotone D.profile.val
  have hRead : (∀ᵐ z ∂χ, z.2 ≤ t z ∧ h ≤ fineDensity A v*((p z:ℝ)-(t z:ℝ))) := by
    rcases hs : upperHistoryLatest r A seed w with _|s
    · filter_upwards [hStage] with z hz
      simpa only [t,hs,rankHistoryMark,Function.comp_apply] using ⟨le_rfl,hz.1⟩
    · have hS := upperHistoryLatest_before hr hA w seed hseed hs
      have hSD : s ∈ Icc 0 (2*upperRankShift r A d) := ⟨hS.1,
        hS.2.trans (by linarith only [hlD,hl])⟩
      obtain ⟨hsRank,_⟩ := g.rank_shift hSD
      filter_upwards [g.latest,hPair,hStage,hsRank] with z hLatest hz hPrice hzRank
      have he : t z = rankMark ζ s (pairRank ζ z) := by simp only [t,hs,rankHistoryMark,Function.comp_apply]
      have hMono : z.1 ≤ t z := by
        rw [he,← hLatest]
        change restrictedQuantile ζ (pairRank ζ z+0) ≤ restrictedQuantile ζ (pairRank ζ z+s)
        rw [add_zero]
        have hn : pairRank ζ z ≤ pairRank ζ z+s := le_add_of_nonneg_right hS.1
        exact quantile_monoOn (hn.trans hzRank.2.le) hzRank.2.le hn
      exact ⟨hz.trans hMono,he ▸ hPrice.2.2.2.2.2 s hS⟩
  filter_upwards [hRead,hStage] with z hz hSpan
  have hlt : t z < p z := by
    by_contra! hle
    have hi : (p z:ℝ) ≤ t z := hle
    exact h₀.not_ge (hz.2.trans (mul_nonpos_of_nonneg_of_nonpos hF (sub_nonpos.mpr hi)))
  have hq : (z.2:ℝ) ≤ t z := hz.1
  exact ⟨hlt,hSpan.2.2.2.2.1,hz.2,
    (sub_le_sub_left hq _).trans hSpan.2.1,
    (sub_le_sub_left (hθ hz.1) _).trans hSpan.2.2.1,
    (sub_le_sub_left (hCDF hq) _).trans hSpan.2.2.2.1⟩

end
end SKSharp.UpperFlank
