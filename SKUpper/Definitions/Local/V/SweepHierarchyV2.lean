module
public import SKUpper.Geometry.HardReceiving
public import SKUpper.Definitions.Local.V.NestedIntervalsData
public import SKUpper.Definitions.Local.V.SweepHierarchy

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

structure HardSweepOnV2 (D : Trial) (μ : Profile D.s) (K : Constants D.β)
    (i : ℕ) (h : Hierarchy) (cuts : CutData) (E : ExtractionInput)
    (firstPayment payment : ℝ) : Prop where
  temperature : 1 < D.β
  standing : Standing K D.N
  eligible : bandValue D.s i ≤ 1
  time : D.ρ ∈ Icc (hardStart D.N) (middleStart D.N K.cutoff)
  trial : HardTrialAgainst D μ
  scale : HardGeometryScaleDomain K D.N D.ρ
  cuts_eq : h.cuts = cuts
  unguarded : h.guardBottom = false
  trace : HierarchyOn D μ h cuts
  roots : ∀ root, h.root = some root → HardRootOn D μ K i cuts root
  guards : HardGuardsOn D K i false h
  ancestry : HardHierarchyAncestryOn D μ K i cuts h
  firstCharge : HardFirstBranchOn D μ cuts h.firstParents firstPayment
  charged : VariancePaidOn D (retainedIncreasing D μ cuts) h.charged h.paidPieces payment
  provenance :
    ∃ (cutter : SKPortable.EndWindowCutterStatement)
      (windows : SKPortable.RankWindowLawStatement)
      (analytic : Geometry.BandCutAnalyticInput D K i)
      (hρ : 0 < D.ρ) (atomless : NullSingletonClass (freeMeasure D)) (completed : Option Overlay),
      cuts = Geometry.buildTrialBandCuts D K i false analytic ∧
      @Geometry.HardHierarchyCertificateV2 cutter windows D μ K i analytic hρ atomless h completed E ∧
      (∀ O, completed = some O → OverlayOnV2 D cuts (hierarchySources h) 0 0 O) ∧
      (completed = none → E.measure = 0)

theorem HardSweepOnV2.carrier_eq {D : Trial} {μ : Profile D.s} {K : Constants D.β}
    {i : ℕ} {h : Hierarchy} {cuts : CutData} {E : ExtractionInput} {firstPayment payment : ℝ}
    (on : HardSweepOnV2 D μ K i h cuts E firstPayment payment) :
    E.carrier = hardFinalCarrier D μ h := by
  obtain ⟨_, _, _, _, _, _, _, hc, _, _⟩ := on.provenance
  rw [hc.2]
  rfl

end SKUpper
