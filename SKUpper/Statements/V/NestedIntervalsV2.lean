module
public import SKUpper.Definitions.Local.V.NestedIntervalsDataV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def NestedIntervalsV2Statement : Prop :=
  ∀ (cutter : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (β : ℝ) (K : Constants β) (cutC cutP : ℝ), 1 < β → 0 < cutC → 0 ≤ cutP →
    cutC ≤ K.rootFactor → 2*K.lagFraction < K.guardFraction*K.rootFactor →
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : β = D.β) (μ : Profile D.s) (i : ℕ)
        (analytic : Geometry.BandCutAnalyticInput D (hβ ▸ K) i)
        (hρ : 0 < D.ρ) [NullSingletonClass (freeMeasure D)] (prior : Option Overlay),
        let K' : Constants D.β := hβ ▸ K
        let cuts := Geometry.buildTrialBandCuts D K' i false analytic
        N₀ ≤ D.N → NestedIntervalsCallV2 D μ K' i cuts cutC cutP →
        NestedIntervalsSavedOnV2 D μ i cuts prior →
        ∃ h completed E firstPayment payment,
          Geometry.HardHierarchyCertificateV2 cutter windows D μ K' i analytic hρ h completed E ∧
          h.cuts = cuts ∧ h.guardBottom = false ∧
          HardGeometryScaleDomain K' D.N D.ρ ∧
          HardHierarchySweepGeometryOn D μ K' i h ∧ HardIncreasingOn D μ i cuts ∧
          HardFirstBranchOn D μ cuts h.firstParents firstPayment ∧
          VariancePaidOn D (retainedIncreasing D μ cuts) h.charged h.paidPieces payment ∧
          integratedVariance D h.charged = integratedVariance D (retainedIncreasing D μ cuts) -
            integratedVariance D E.measure ∧
          HardHierarchyExtractionOnV2 D μ K' i h prior completed E ∧
          HardHierarchyBounds D i h E firstPayment payment C p

end SKUpper
