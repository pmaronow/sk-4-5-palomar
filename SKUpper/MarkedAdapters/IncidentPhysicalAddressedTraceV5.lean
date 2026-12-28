module
public import SKUpper.MarkedAdapters.IncidentProfileSlopeIdentificationV5
public import SKUpper.MarkedAdapters.IncidentRecordSpatialJetsV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter QuantitativePaper FourPapersCommon
open scoped BigOperators Classical Topology
set_option maxHeartbeats 900000
namespace SKUpper.Marked.IncidentSpatial
open private row_at_entered_parameter rootNormalizer_eq_selected_heat rowTestValue_eq_selected_heat rootWeight_heatBounds from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

theorem incidentSelectedQuotientDerivativeV5 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (hrow : ∀ x ∈ Icc (0 : ℝ) 1, AdmissibleRow (incidentOnlyRow D ζ color x))
    (hfinite : ∀ x ∈ Icc (0 : ℝ) 1, IsFiniteMeasure
      (rawLaw (incidentOnlyRow D ζ color x) G.level G.tree))
    (x₀ : ℝ) (hx : x₀ ∈ Icc (0:ℝ) 1)
    (hN : GaussianHeatBounds (weightedTreeTest D (incidentOnlyRow D ζ color 1) G P)) :
    let p := incidentMask D color
    let N := weightedTreeTest D (incidentOnlyRow D ζ color 1) G P
    let Z := rootWeight (incidentOnlyRow D ζ color 1)
    HasDerivWithinAt (fun x => rowTestValue D (incidentOnlyRow D ζ color x) G P)
      ((gaussianHeatTrace p N x₀ * gaussianSelectedSpatialHeat p Z x₀ -
        gaussianSelectedSpatialHeat p N x₀ * gaussianHeatTrace p Z x₀) /
        (gaussianSelectedSpatialHeat p Z x₀)^2) (Icc 0 1) x₀ := by
  intro p N Z
  let R := incidentOnlyRow D ζ color x₀
  have hr : AdmissibleRow R := hrow x₀ hx
  have hZeq : gaussianSelectedSpatialHeat p Z x₀ = rootNormalizer R :=
    rootNormalizer_eq_selected_heat D ζ color hx (fun i => (hr.2.2.2 i).2.1.measurable)
  have hpos : gaussianSelectedSpatialHeat p Z x₀ ≠ 0 :=
    hZeq.symm ▸ (rootNormalizer_pos R (Marked.rootTilt _ R hr)).ne'
  have hr₁ := hrow 1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hZ : GaussianHeatBounds Z := rootWeight_heatBounds _ (fun i => (hr₁.2.2.2 i).2.1)
  have hder := (hasDerivWithinAt_selected_heat p N hN hx).div
    (hasDerivWithinAt_selected_heat p Z hZ hx) hpos
  refine hder.congr_of_mem (f₁ := fun x => rowTestValue D (incidentOnlyRow D ζ color x) G P) ?_ hx
  intro x hx'
  have := hfinite x hx'
  exact rowTestValue_eq_selected_heat D ζ color G P hx' (hrow x hx')

def PhysicalAddressedTraceV5 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D), 0 < X.arity →
  ∀ A : AddressedSource D X.history, CanonicalAppendGeometry A → ∀ x ∈ Icc (0:ℝ) 1,
    let S := incidentOnlyRow D ζ color 1
    let N := weightedTreeTest D S X.history.original X.test
    let Z := rootWeight S
    let p := incidentMask D color
    gaussianHeatTrace p N x = PartialVarianceDirection.incident.score D ζ color X A x *
      gaussianSelectedSpatialHeat p Z x +
      rowTestValue D (incidentOnlyRow D ζ color x) X.history.original X.test * gaussianHeatTrace p Z x

theorem incidentPhysicalSlope_fromAddressedTraceV5 (trace : PhysicalAddressedTraceV5) :
    IncidentFinite.IncidentPhysicalSlopeV5 := by
  intro D K tag domain ζ color X hk A hA x hx
  let S := incidentOnlyRow D ζ color 1
  let R := fun u : ℝ => incidentOnlyRow D ζ color u
  let p := incidentMask D color
  let N := weightedTreeTest D S X.history.original X.test
  let Z := rootWeight S
  let G := X.history.original
  have hr u : AdmissibleRow (R u) := PartialVarianceDirection.incident.admissible D K tag domain ζ color u
  have hf u : IsFiniteMeasure (rawLaw (R u) G.level G.tree) := by
    let _ : IsProbabilityMeasure (rawLaw (R u) G.level G.tree) :=
      (normalizedRowLawsV3.1 _ _ (hr u)).2.2.2.2.2.2.2 _ G.level G.tree
        G.schedule.2.1 G.schedule.1 G.schedule.2.2
    infer_instance
  let _ := hf x
  have hz := rootNormalizer_eq_selected_heat D ζ color hx (fun i => ((hr x).2.2.2 i).2.1.measurable)
  have hpos : gaussianSelectedSpatialHeat p Z x ≠ 0 :=
    hz.trans_ne (rootNormalizer_pos (R x) (Marked.rootTilt _ _ (hr x))).ne'
  have hm := rowTestValue_eq_selected_heat D ζ color G X.test hx (hr x)
  have hn := (eq_div_iff hpos).mp hm
  have hd := incidentSelectedQuotientDerivativeV5 D ζ color G X.test (fun u _ => hr u)
    (fun u _ => hf u) x hx (weightedNumeratorControlV4 D K tag domain ζ color X hk)
  have hu := uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num) x hx
  rw [hd.derivWithin hu]
  let c := PartialVarianceDirection.incident.score D ζ color X A x
  change (gaussianHeatTrace p N x * gaussianSelectedSpatialHeat p Z x -
    gaussianSelectedSpatialHeat p N x * gaussianHeatTrace p Z x) / (gaussianSelectedSpatialHeat p Z x)^2 = c
  have ht := trace D K tag domain ζ color X hk A hA x hx
  change gaussianHeatTrace p N x = c*gaussianSelectedSpatialHeat p Z x +
    rowTestValue D (R x) G X.test * gaussianHeatTrace p Z x at ht
  change rowTestValue D (R x) G X.test * gaussianSelectedSpatialHeat p Z x =
    gaussianSelectedSpatialHeat p N x at hn
  rw [ht,← hn]
  apply (div_eq_iff (pow_ne_zero 2 hpos)).mpr
  ring

theorem incidentRetained_fromAddressedTraceV5 (trace : PhysicalAddressedTraceV5) :
    IncidentNormalizedRetainedScoresV4 :=
  IncidentFinite.incidentRetainedScores_fromPhysicalV5 (incidentPhysicalSlope_fromAddressedTraceV5 trace)

theorem incidentEnteredAddressedTrace_fromAllV5 (trace : PhysicalAddressedTraceV5) : AddressedTraceV4 := by
  intro D K tag domain ζ color X hk A hA
  have h := trace D K tag domain ζ color X hk A hA (ζ color) (ζ color).property
  have ev (Y : RawTreeTest D) : rowTestValue D (twoProbeRow D ζ) Y.history.original Y.test = Y.value ζ := rfl
  simpa only [PartialVarianceDirection.score,PartialVarianceDirection.row,row_at_entered_parameter,ev] using h

theorem incidentTreeHeat_fromAddressedTraceV5 (trace : PhysicalAddressedTraceV5) :
    IncidentBondVarianceTreeHeatV3Statement :=
  incidentTreeHeat_of_spatialTraceV4 weightedNumeratorControlV4 (incidentEnteredAddressedTrace_fromAllV5 trace)

end SKUpper.Marked.IncidentSpatial
