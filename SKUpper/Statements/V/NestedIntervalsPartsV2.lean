module
public import SKUpper.Statements.V.NestedIntervalsV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def NestedIntervalsRetainedRankCutterV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (cutC cutP : ℝ), 1 < β → 0 < cutC → 0 ≤ cutP →
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : β = D.β) (μ : Profile D.s) (i : ℕ) (cuts : CutData),
        N₀ ≤ D.N → NestedIntervalsCallV2 D μ (hβ ▸ K) i cuts cutC cutP →
        HardIncreasingOn D μ i cuts ∧ ∃ firstPayment,
          HardFirstBranchOn D μ cuts (Geometry.hardFirstParentIndices D μ cuts) firstPayment ∧
          ((Geometry.hardFirstParentIndices D μ cuts).length : ℝ) ≤
            3 + 2 * bandValue D.s i / endpointWidth D.N ∧
          firstPayment ≤ C * (logSize D.N)^p *
            (varianceBudget D.N D.β D.ρ * (bandScale D.N D.ρ)^(1/3 : ℝ) +
              (clockMass D.N D.β D.ρ * endpointWidth D.N)⁻¹)

def NestedIntervalsRootV2Statement : Prop :=
  ∀ (cutter : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ)
    (analytic : Geometry.BandCutAnalyticInput D K i) (hρ : 0 < D.ρ)
    [NullSingletonClass (freeMeasure D)] (cutC cutP : ℝ),
    let cuts := Geometry.buildTrialBandCuts D K i false analytic
    let h := Geometry.buildHardHierarchyV2 cutter windows D μ K i analytic hρ
    NestedIntervalsCallV2 D μ K i cuts cutC cutP → cutC ≤ K.rootFactor →
    HardGeometryScaleDomain K D.N D.ρ → HardIncreasingOn D μ i cuts →
    ∀ root, h.root = some root → HardRootOn D μ K i cuts root

def NestedIntervalsDeletionGeometryV2Statement : Prop :=
  HardHierarchyCountsV2Statement →
  ∀ (cutter : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (β : ℝ) (K : Constants β), 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (hβ : β = D.β) (μ : Profile D.s) (i : ℕ)
      (analytic : Geometry.BandCutAnalyticInput D (hβ ▸ K) i) (hρ : 0 < D.ρ)
      [NullSingletonClass (freeMeasure D)] (cutC cutP : ℝ),
      let cuts := Geometry.buildTrialBandCuts D (hβ ▸ K) i false analytic
      let h := Geometry.buildHardHierarchyV2 cutter windows D μ (hβ ▸ K) i analytic hρ
      NestedIntervalsCallV2 D μ (hβ ▸ K) i cuts cutC cutP →
      HardIncreasingOn D μ i cuts → HardHierarchySweepGeometryOn D μ (hβ ▸ K) i h →
      HardHierarchyExpenseGeometryOn D μ i cuts h C

def NestedIntervalsGeometricDeletionPriceV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (widthC : ℝ), 1 < β → 0 < widthC →
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : β = D.β) (μ : Profile D.s) (i : ℕ) (h : Hierarchy)
        (cutC cutP : ℝ),
        N₀ ≤ D.N → NestedIntervalsCallV2 D μ (hβ ▸ K) i h.cuts cutC cutP →
        HardGeometryScaleDomain (hβ ▸ K) D.N D.ρ → HardIncreasingOn D μ i h.cuts →
        HardHierarchySweepGeometryOn D μ (hβ ▸ K) i h →
        HardHierarchyExpenseGeometryOn D μ i h.cuts h widthC →
        ∃ payment,
          VariancePaidOn D (retainedIncreasing D μ h.cuts) h.charged h.paidPieces payment ∧
          payment ≤ C * (logSize D.N)^p * (varianceBudget D.N D.β D.ρ +
            (clockMass D.N D.β D.ρ * endpointWidth D.N)⁻¹)

def NestedIntervalsOverlayBoundsV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (cutC cutP widthC : ℝ),
    1 < β → 0 < cutC → 0 ≤ cutP → 0 < widthC →
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : β = D.β) (μ : Profile D.s) (i : ℕ) (h : Hierarchy),
        N₀ ≤ D.N → NestedIntervalsCallV2 D μ (hβ ▸ K) i h.cuts cutC cutP →
        HardHierarchySweepGeometryOn D μ (hβ ▸ K) i h →
        (h.positions.card : ℝ) ≤ widthC * (1+bandValue D.s i/bottomWidth D.N D.ρ) →
        (retainedIncreasing D μ h.cuts ≠ 0 →
          IsIntervalPart (extractionOverlayDomain h.cuts (hierarchySources h)) ∧
            ∀ I ∈ hierarchySources h, (ownedLevels I).Nonempty) ∧
        (bandScale D.N D.ρ ≤ bandValue D.s i →
          ∀ O, OverlayOnV2 D h.cuts (hierarchySources h) 0 0 O → OverlayBounds D i O C p)

end SKUpper
