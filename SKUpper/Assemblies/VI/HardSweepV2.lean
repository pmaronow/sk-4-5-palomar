module
public import SKUpper.Statements.V.HardSweepV2
public import SKUpper.Assemblies.VI.HardBottomCapV2

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

structure HardSweepBandFactsOnV2 (D : Trial) (μ : Profile D.s) (K : Constants D.β)
    (i : ℕ) (B : HardBandDataV2 D μ) : Prop where
  roots : ∀ root, B.hierarchy.root = some root → HardRootOn D μ K i B.cuts root
  guards : HardGuardsOn D K i false B.hierarchy
  ancestry : HardHierarchyAncestryOn D μ K i B.cuts B.hierarchy
  firstCharge : HardFirstBranchOn D μ B.cuts B.hierarchy.firstParents B.firstPayment

private theorem hardPaidIntegral (D : Trial) (base : Measure Level)
    (hbase : Integrable (varianceIntegrand D) base) (pieces : List OwnedInterval) :
    let μ := (pieces.map fun p => base.restrict (ownedLevels p)).sum
    Integrable (varianceIntegrand D) μ ∧
      integratedVariance D μ =
        (pieces.map fun p => integratedVariance D (base.restrict (ownedLevels p))).sum := by
  induction pieces with
  | nil => simp [integratedVariance]
  | cons p tail ih =>
    obtain ⟨hint, heq⟩ := ih
    have hp : Integrable (varianceIntegrand D) (base.restrict (ownedLevels p)) :=
      hbase.mono_measure Measure.restrict_le_self
    simp only [List.map_cons, List.sum_cons]
    refine ⟨hp.add_measure hint, ?_⟩
    change (∫ q, varianceIntegrand D q
        ∂(base.restrict (ownedLevels p) + (tail.map fun a => base.restrict (ownedLevels a)).sum)) =
      integratedVariance D (base.restrict (ownedLevels p)) +
        (tail.map fun a => integratedVariance D (base.restrict (ownedLevels a))).sum
    rw [integral_add_measure hp hint, ← heq]
    rfl

private theorem HardPhysicalVarianceOnV2.sweepPaid {D : Trial} {μ : Profile D.s}
    {K : Constants D.β} {I : Finset ℕ} {B : ℕ → HardBandDataV2 D μ} {Cgeom : ℝ}
    (physical : HardPhysicalVarianceOnV2 D K μ I B Cgeom)
    {i : ℕ} (hi : i ∈ I) :
    VariancePaidOn D (retainedIncreasing D μ (B i).cuts) (B i).hierarchy.charged
      (B i).hierarchy.paidPieces (B i).hierarchyPayment := by
  let H := (B i).hierarchy
  let base := retainedIncreasing D μ (B i).cuts
  have payment := physical.payments i hi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, paid⟩ := payment.geometry.traversal
  have hbase : Integrable (varianceIntegrand D) base :=
    physical.varianceIntegrable.mono_measure
      ((Geometry.retainedIncreasing_le D μ (B i).cuts).trans Measure.restrict_le_self)
  have hsum := (hardPaidIntegral D base hbase H.paidPieces).2
  have heq := paid.2.2.2.1
  refine ⟨hbase, fun p _ => hbase.mono_measure Measure.restrict_le_self, ?_,
    payment.hierarchyVariance⟩
  rw [heq]
  exact hsum

theorem HardPhysicalVarianceOnV2.sweepDomain {D : Trial} {μ : Profile D.s}
    {K : Constants D.β} {I : Finset ℕ} {B : ℕ → HardBandDataV2 D μ} {Cgeom : ℝ}
    (physical : HardPhysicalVarianceOnV2 D K μ I B Cgeom)
    {i : ℕ} (hi : i ∈ I) (facts : HardSweepBandFactsOnV2 D μ K i (B i)) :
    HardSweepOnV2 D μ K i (B i).hierarchy (B i).cuts (B i).rawInput
      (B i).firstPayment (B i).hierarchyPayment := by
  have geometry := (physical.payments i hi).geometry
  refine ⟨physical.standing.1, physical.standing.2.2.1, (physical.bands i).mp hi,
    physical.standing.2.2.2.1, physical.trial, physical.scales, rfl, geometry.unshortened,
    geometry.traversal, facts.roots, facts.guards, facts.ancestry, facts.firstCharge,
    physical.sweepPaid hi, ?_⟩
  refine ⟨geometry.cutter, geometry.windows, geometry.analytic, geometry.timePositive,
    ⟨geometry.atomless⟩, (B i).overlay, geometry.cuts_eq, geometry.hierarchyOn,
    geometry.overlayOn, geometry.noOverlayInputZero⟩

def HardSweepBandFactsV2Statement : Prop :=
  ∀ (D : Trial) (μ : Profile D.s) (K : Constants D.β) (I : Finset ℕ)
    (B : ℕ → HardBandDataV2 D μ) (Cgeom : ℝ),
    HardPhysicalVarianceOnV2 D K μ I B Cgeom →
      ∀ i ∈ I, HardSweepBandFactsOnV2 D μ K i (B i)

theorem hardSweepBottomCapV2_of_deps (sweep : HardSweepV2Statement)
    (facts : HardSweepBandFactsV2Statement) : HardSweepBottomCapV2Statement := by
  intro β K hβ
  obtain ⟨C, _, _, hC, _, _, ⟨Nwidth, width⟩, tails⟩ := sweep β K hβ
  refine ⟨C, hC, ?_⟩
  intro k₀ hk
  obtain ⟨Ctail, hCtail, Ntail, tail⟩ := tails k₀ hk
  refine ⟨Ctail, hCtail, max Nwidth Ntail, ?_⟩
  intro D htemp hs K' threshold μ I B Cgeom physical
  have hband0 : bandValue D.s 0 ≤ 1 := by
    simpa [bandValue] using D.floorRange.2.trans (by norm_num : (1/2 : ℝ) ≤ 1)
  have h0 : 0 ∈ I := (physical.bands 0).mpr hband0
  have hon := physical.sweepDomain h0 (facts D μ K' I B Cgeom physical 0 h0)
  refine ⟨(width D htemp ((le_max_left _ _).trans hs) μ 0 (B 0).hierarchy (B 0).cuts
    (B 0).rawInput (B 0).firstPayment (B 0).hierarchyPayment hon).1, ?_⟩
  intro i hi p hp
  have hi' := physical.sweepDomain hi (facts D μ K' I B Cgeom physical i hi)
  have h := tail D htemp ((le_max_right _ _).trans hs) μ i (B i).hierarchy (B i).cuts
    (B i).rawInput (B i).firstPayment (B i).hierarchyPayment hi' p hp
  simpa only [hardLaterTailSq, max_comm] using h

theorem hardDefectReportApplyBottomCapV2_of_sweep :
    HardSweepV2Statement → HardSweepBandFactsV2Statement →
    SKPortable.HardOverflowPowersStatement → HardDefectReportApplyBottomCapV2Statement :=
  fun sweep facts powers =>
    hardDefectReportApplyBottomCapV2_of_deps (hardSweepBottomCapV2_of_deps sweep facts) powers

end SKUpper
