module
public import SKUpper.Definitions.Local.V.NestedIntervalsData
public import SKUpper.Geometry.API

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

structure NestedIntervalsCutBoundsV2 (D : Trial) (K : Constants D.β) (i : ℕ)
    (cuts : CutData) (cutC cutP : ℝ) : Prop where
  canonical : Geometry.CutInputV2 D K i false cuts
  gap : ∀ q ∈ cuts.retained, D.ρ / 2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1
  ineligible : bandValue D.s i < bandScale D.N D.ρ → cuts.retained = ∅
  cdfContinuous : ContinuousOn (fun q : Level => cdf D q) (extractionPhysicalHull cuts)
  eligibleBounds : bandScale D.N D.ρ ≤ bandValue D.s i →
    (∀ x ∈ cuts.physicalHull, ∀ y ∈ cuts.physicalHull, |x-y| ≤ cutC * bandValue D.s i) ∧
    (∀ x ∈ cuts.meanHull, ∀ y ∈ cuts.meanHull, |x-y| ≤ cutC * bandValue D.s i) ∧
    (cuts.nearPositions.card : ℝ) ≤ cutC *
      (1 + bandValue D.s i / bottomWidth D.N D.ρ + bandValue D.s i / Real.sqrt D.ρ) ∧
    ((cuts.counted \ cuts.nearPositions).card : ℝ) ≤ cutC * (logSize D.N) ^ cutP

def NestedIntervalsSavedOnV2 (D : Trial) (μ : Profile D.s) (i : ℕ) (cuts : CutData)
    (prior : Option Overlay) : Prop :=
  ∀ O, prior = some O →
    retainedIncreasing D μ cuts = 0 ∧ bandScale D.N D.ρ ≤ bandValue D.s i ∧
    OverlayOnV2 D cuts [] 0 0 O

structure NestedIntervalsCallV2 (D : Trial) (μ : Profile D.s) (K : Constants D.β)
    (i : ℕ) (cuts : CutData) (cutC cutP : ℝ) : Prop where
  standing : Standing K D.N
  time : D.ρ ∈ Icc (hardStart D.N) (middleStart D.N K.cutoff)
  trial : HardTrialAgainst D μ
  cut : NestedIntervalsCutBoundsV2 D K i cuts cutC cutP

def HardHierarchySweepGeometryOn (D : Trial) (μ : Profile D.s) (K : Constants D.β)
    (i : ℕ) (h : Hierarchy) : Prop :=
  let cuts := h.cuts
  HierarchyOn D μ h cuts ∧
    (∀ root, h.root = some root → HardRootOn D μ K i cuts root) ∧
    HardGuardsOn D K i false h ∧ HardHierarchyAncestryOn D μ K i cuts h

theorem hardCutPhysicalHullV2 {D : Trial} {K : Constants D.β} {i : ℕ} {cuts : CutData}
    (hCut : Geometry.CutInputV2 D K i false cuts) :
    cuts.physicalHull = occupiedHull cuts.ambient (fun q => (q : ℝ)) :=
  hCut.toCutInput.2.2.2.1

def HardHierarchyExtractionOnV2 (D : Trial) (μ : Profile D.s) (K : Constants D.β)
    (i : ℕ) (h : Hierarchy) (prior completed : Option Overlay) (E : ExtractionInput) : Prop :=
  ∃ hCut : Geometry.CutInputV2 D K i false h.cuts,
    E.carrier = freeQuantile D '' hardFinalRanks D μ h ∧
    (bandValue D.s i < bandScale D.N D.ρ →
      retainedIncreasing D μ h.cuts = 0 ∧ completed = none) ∧
    (retainedIncreasing D μ h.cuts ≠ 0 → ∃ O, completed = some O) ∧
    (retainedIncreasing D μ h.cuts = 0 → completed = prior) ∧
    (∀ O, completed = some O → OverlayOnV2 D h.cuts (hierarchySources h) 0 0 O) ∧
    (let F := Geometry.hardExtractionInputOnHullV2 D μ h (hardCutPhysicalHullV2 hCut) completed
     ExtractionDomainV2 D F i (hierarchySources h) 0 0 ∧
       ∀ precision : ℝ, extractIndexedV2 D F precision = extractIndexedV2 D E precision)

end SKUpper
