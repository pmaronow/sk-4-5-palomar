module
public import SKUpper.Assemblies.III.TaylorFourthNativeCellsV2
public import SKUpper.Assemblies.III.TaylorThirdNativeCellsV2

@[expose] public section
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SKUpper

structure TaylorEndpointRankChartV2 (D : Trial) (tag : MarkedTest)
    (value : Level × Level → ℝ) where
  cellCount : ℕ
  rankCount : Fin cellCount → ℕ
  density : (i : Fin cellCount) → (Level × Level) × (Fin (rankCount i) → ℝ) → ℝ
  measurableDensity : ∀ i, Measurable (density i)
  nativeValue : ∀ z, activeOriginalDomain D tag z.1 z.2 →
    value z = ∑ i, ∫ r, density i (z,r) ∂taylorCreationRankLawV2 D (rankCount i)

theorem TaylorEndpointRankChartV2.aestronglyMeasurable {D : Trial} {tag : MarkedTest}
    {value : Level × Level → ℝ} (chart : TaylorEndpointRankChartV2 D tag value)
    {π : Measure (Level × Level)} (h : ∀ᵐ z ∂π, activeOriginalDomain D tag z.1 z.2) :
    AEStronglyMeasurable value π := by
  let S (z : Level × Level) := ∑ i, ∫ r, chart.density i (z,r)
    ∂taylorCreationRankLawV2 D (chart.rankCount i)
  have hS : Measurable S :=
    Finset.measurable_sum _ fun i _ =>
      ((chart.measurableDensity i).stronglyMeasurable.integral_prod_right'
        (ν := taylorCreationRankLawV2 D (chart.rankCount i))).measurable
  exact hS.aestronglyMeasurable.congr (h.mono fun z hz => (chart.nativeValue z hz).symm)

structure TaylorEndpointRankChartsOnV2 (D : Trial) (tag : MarkedTest) : Prop where
  pure : ∀ full : Bool, Nonempty (TaylorEndpointRankChartV2 D tag
    (fun z => activeSplitCorner D tag z.1 z.2 [0,0,0] 1 full))
  mixed : ∀ full : Bool, Nonempty (TaylorEndpointRankChartV2 D tag
    (fun z => activeSplitCorner D tag z.1 z.2 [0,1,1] 1 full))
  restore : ∀ full : Bool, Nonempty (TaylorEndpointRankChartV2 D tag
    (fun z => quadraticRestorationSlope D tag z.1 z.2 1 full))
  quadratic : Nonempty (TaylorEndpointRankChartV2 D tag
    (fun z => activeQuadratic D tag z.1 z.2 1))

def TaylorEndpointRankChartsV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ tag : MarkedTest, TaylorEndpointRankChartsOnV2 D tag

theorem taylorEndpointSections_of_rankChartsV2 (charts : TaylorEndpointRankChartsV2Statement) :
    TaylorThirdEndpointSectionsV2Statement ∧ TaylorRestoredEndpointSectionsV2Statement := by
  have horig {D : Trial} {tag : MarkedTest} {j : ℕ} {d : ℝ} {π : Measure (Level × Level)}
      (hπ : TaylorPriceDomain D tag j d π) : ∀ᵐ z ∂π, activeOriginalDomain D tag z.1 z.2 :=
    hπ.2.1.mono fun _ h => by cases tag <;> first | exact h.1 | exact h
  have third : TaylorThirdEndpointSectionsV2Statement := by
    intro D K trial domain tag j d π hπ full
    have H := charts D K trial domain tag
    obtain ⟨p⟩ := H.pure full
    obtain ⟨m⟩ := H.mixed full
    obtain ⟨r⟩ := H.restore full
    exact ⟨p.aestronglyMeasurable (horig hπ), m.aestronglyMeasurable (horig hπ),
      r.aestronglyMeasurable (horig hπ)⟩
  refine ⟨third, taylorRestoredEndpointSections_of_quadratic_and_cubicV2 third ?_⟩
  intro D K trial domain tag j d π hπ
  obtain ⟨q⟩ := (charts D K trial domain tag).quadratic
  exact q.aestronglyMeasurable (horig hπ)

theorem taylorCreationRank_ae_prescribedSupportV2 (D : Trial) (n : ℕ)
    (terminal : (1 : Level) ∉ freeSupport D) :
    ∀ᵐ r ∂taylorCreationRankLawV2 D n, ∀ i : Fin n,
      freeQuantile D (r i) ∈ freeSupport D ∧ freeQuantile D (r i) ≠ 1 := by
  have hs : ∀ᵐ z ∂freeMeasure D, z ∈ freeSupport D := Measure.support_mem_ae
  apply ae_all_iff.2
  intro i
  have hm : Measurable (fun r : Fin n → ℝ => freeQuantile D (r i)) :=
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp (measurable_pi_apply i)
  have hmap : ∀ᵐ z ∂(taylorCreationRankLawV2 D n).map (fun r => freeQuantile D (r i)),
      z ∈ freeSupport D ∧ z ≠ 1 := by
    rw [taylorCreationRankLaw_mapV2]
    exact Measure.ae_smul_measure (hs.mono fun z hz => ⟨hz, fun h => terminal (h ▸ hz)⟩) _
  exact ae_of_ae_map hm.aemeasurable hmap

def TaylorFourthPureNativeCellsV2Statement : Prop := TaylorFourthNativeCellsV2Statement 0

def TaylorFourthMixedNativeCellsV2Statement : Prop := TaylorFourthNativeCellsV2Statement 1

def TaylorFourthQuadraticRestorationNativeCellsV2Statement : Prop := TaylorFourthNativeCellsV2Statement 2

def TaylorFourthCubicRestorationNativeCellsV2Statement : Prop := TaylorFourthNativeCellsV2Statement 3

theorem positiveTaylorOccurrencePrices_of_nativeRankChartsV2
    (root : CommonRootWidthStatement) (cubes : IntegratedCubeStatement)
    (fourths : IntegratedFourthFullStatement) (slope : PenalizedSlopeStatement)
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (corners : ActiveRowCornersStatement) (endpoint : TaylorEndpointRankChartsV2Statement)
    (third : TaylorThirdNativeCellsV2Statement)
    (pure : TaylorFourthPureNativeCellsV2Statement) (mixed : TaylorFourthMixedNativeCellsV2Statement)
    (quad : TaylorFourthQuadraticRestorationNativeCellsV2Statement)
    (cubic : TaylorFourthCubicRestorationNativeCellsV2Statement) :
    PositiveTaylorPricePositiveThirdMomentStatement ∧ PositiveTaylorPricePositiveFourthMomentStatement := by
  obtain ⟨hc, hr⟩ := taylorEndpointSections_of_rankChartsV2 endpoint
  have fourth (kind : Fin 4) : TaylorFourthNativeCellsV2Statement kind := by
    fin_cases kind
    · exact pure
    · exact mixed
    · exact quad
    · exact cubic
  exact ⟨positiveTaylorPriceThird_of_occurrence_envelope root cubes fourths slope
      (taylorThirdOccurrenceEnvelope_of_nativeCellsV2 root cubes fourths slope third hc),
    positiveTaylorPriceFourth_of_occurrence_envelope root cubes fourths slope
      (taylorFourthOccurrenceEnvelope_of_derivativesV2 appends jets normal corners hr
        (taylorFourthDerivativeOccurrences_of_nativeCellsV2 fourth slope))⟩

end SKUpper
