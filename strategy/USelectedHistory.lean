module
public import UPairBaseRank
public import UCurvatureBin
public import ULinkedRankBands

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

def pairRank (ζ : Measure Level) : Level×Level → ℝ := retainedRank ζ ∘ Prod.fst

structure SelectedHistoryGeometry (ζ : Measure Level) (π χ : Measure (Level×Level))
    (r A W : ℝ) (d i : ℕ) [IsFiniteMeasure ζ] : Prop where
  rankMeas : Measurable (pairRank ζ)
  dominated : χ ≤ π
  rankMarginal : χ.map (pairRank ζ) ≤ scheduledRankLaw ζ r A d i
  earlierMarginal : χ.map Prod.snd ≤ ζ
  latest : ∀ᵐ z ∂χ, rankMark ζ 0 (pairRank ζ z) = z.1
  sameBin : ∀ᵐ z ∂χ, cellIndex W (z.2:ℝ) = cellIndex W (rankMark ζ 0 (pairRank ζ z):ℝ)
  goodRanks : ∀ᵐ z ∂χ, pairRank ζ z ∈ scheduledRanks ζ r A d i

theorem selected_history_geometry {ζ : Measure Level} [IsFiniteMeasure ζ] {K W r A : ℝ} {d i : ℕ}
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    {π : Measure (Level×Level)} (hEarly : π.map Prod.snd ≤ ζ) (hLate : π.map Prod.fst ≤ (2:ℝ≥0∞) • ζ)
    (hEnd : 0 ≤ 2*upperRankShift r A d)
    (hBin : ∀ᵐ z ∂π, cellIndex W (z.2:ℝ) = cellIndex W (z.1:ℝ)) :
    SelectedHistoryGeometry ζ π (selectedPairList π (pairRank ζ) ζ r A d i) r A W d i := by
  let x := pairRank ζ
  let χ := selectedPairList π x ζ r A d i
  obtain ⟨hx,hRank,hRecon⟩ := baseRank_projection measurable_fst hK hζ hLate
  have hχ : χ ≤ π := selectedPairList_le (χ:=π) x ζ r A d i
  have hMarg : χ.map x ≤ scheduledRankLaw ζ r A d i := selectedPairList_rank_dom hx hEnd hRank
  have hRecon' : ∀ᵐ z ∂χ, rankMark ζ 0 (x z) = z.1 := (hRecon.mono fun _ h => h.2).filter_mono (ae_mono hχ)
  refine ⟨hx,hχ,hMarg,(Measure.map_mono hχ measurable_snd).trans hEarly,hRecon',?_,?_⟩
  · filter_upwards [hRecon',hBin.filter_mono (ae_mono hχ)] with z hz hb
    exact hb.trans (congrArg (fun p : Level => cellIndex W (p:ℝ)) hz.symm)
  · exact ae_of_ae_map hx.aemeasurable
      ((ae_restrict_mem (scheduledRanks_measurable r A d i)).filter_mono (ae_mono hMarg))

theorem SelectedHistoryGeometry.rank_shift {ζ : Measure Level} [IsFiniteMeasure ζ]
    {π χ : Measure (Level×Level)} {r A W : ℝ} {d i : ℕ}
    (g : SelectedHistoryGeometry ζ π χ r A W d i) {s : ℝ} (hs : s ∈ Icc 0 (2*upperRankShift r A d)) :
    (∀ᵐ z ∂χ, pairRank ζ z+s ∈ Ioo 0 (ζ.real univ)) ∧ χ.map (rankMark ζ s ∘ pairRank ζ) ≤ ζ := by
  have h := g.goodRanks.mono fun _ hz => (goodRanks_shift hz).1 _ hs
  exact ⟨h,rankMark_list_marginal g.rankMeas (g.rankMarginal.trans Measure.restrict_le_self) h⟩

theorem orderedGeneration_WIndex {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (b : ℕ) {Q far C H W B : ℝ} {S : Set Level}
    (hC : 0 < C) (hH : 0 ≤ H) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hSub : S ⊆ hardNear D b far ∩ freeSupport D) (hNear : ScalarNearBandOn D b far C)
    {η : Measure Level} [IsFiniteMeasure η] (hatom : ∀ q : Level, η {q} = 0)
    (hCell : ∀ a, MeasurableSet (actualCurvaturePairCell D b S Q far C H W B a)) (j : ℕ) :
    ∀ᵐ z ∂orderedGeneration η (actualCurvaturePairCell D b S Q far C H W B) j,
      cellIndex W (z.2:ℝ) = cellIndex W (z.1:ℝ) := by
  filter_upwards [orderedGeneration_span hCell hatom j] with z hz
  obtain ⟨hOrd,a,hp,hq⟩ := hz
  exact actualCurvaturePairCell_WIndex hN clock b hC hH hW hB hSub hNear hp hq hOrd.le

end
end SKSharp.UpperFlank
