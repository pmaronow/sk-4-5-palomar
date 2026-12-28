module
public import SKUpper.Geometry.Extraction
public import SKUpper.Geometry.ReserveReceiving

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace SKUpper.Geometry

theorem extractionPhysicalHull_closed (C : CutData)
    (h : C.physicalHull = occupiedHull C.ambient (fun q => (q : ℝ))) :
    IsClosed (extractionPhysicalHull C) := by
  change IsClosed ((fun q : Level => (q : ℝ)) ⁻¹' C.physicalHull)
  rw [h, occupiedHull]
  split_ifs
  · simp
  · exact isClosed_Icc.preimage continuous_subtype_val

theorem extractionPhysicalHull_interval (C : CutData)
    (h : C.physicalHull = occupiedHull C.ambient (fun q => (q : ℝ))) :
    IsIntervalPart (extractionPhysicalHull C) := by
  intro x hx y hy z hz
  change (x : ℝ) ∈ C.physicalHull at hx
  change (y : ℝ) ∈ C.physicalHull at hy
  change (z : ℝ) ∈ C.physicalHull
  rw [h, occupiedHull] at hx hy ⊢
  split_ifs at hx hy ⊢
  · exact hx.elim
  · exact ⟨hx.1.trans (show (x : ℝ) ≤ (z : ℝ) from hz.1),
      (show (z : ℝ) ≤ (y : ℝ) from hz.2).trans hy.2⟩

def extractionInputOnHull (E : ExtractionInput)
    (hHull : MeasurableSet (extractionPhysicalHull E.cuts)) : ExtractionInput :=
  { E with carrier := E.carrier ∩ extractionPhysicalHull E.cuts
           carrierBorel := E.carrierBorel.inter hHull }

theorem extractIndexedV2_onHull (D : Trial) (E : ExtractionInput)
    (hHull : MeasurableSet (extractionPhysicalHull E.cuts)) (precision : ℝ) :
    extractIndexedV2 D (extractionInputOnHull E hHull) precision =
      extractIndexedV2 D E precision := rfl

theorem extractionInputOnHull_carried (E : ExtractionInput)
    (hHull : MeasurableSet (extractionPhysicalHull E.cuts))
    (hB : E.measure.restrict E.carrier = E.measure)
    (hSup : occupiedHull E.measure (fun q => (q : ℝ)) ⊆ E.cuts.physicalHull) :
    let F := extractionInputOnHull E hHull
    F.measure.restrict F.carrier = F.measure := by
  dsimp only [extractionInputOnHull]
  refine Eq.trans (Measure.restrict_congr_set ?_) hB
  have hAE := physicalOccupiedHull_ae E.measure
  filter_upwards [hAE] with q hq
  have hqh : q ∈ extractionPhysicalHull E.cuts := hSup hq
  simp only [mem_inter_iff, hqh, and_true]

theorem overlay_part_widths (D : Trial) (O : Overlay) (hO : OverlayOn D O) :
    ∀ p ∈ O.parts, ∀ x ∈ p, ∀ y ∈ p,
      x ∈ extractionPhysicalHull O.cuts →
      |(x : ℝ) - y| ≤ endpointWidth D.N ∧ |cdf D x - cdf D y| ≤ endpointWidth D.N :=
  fun p hp x hx y hy hHull => reserveOverlay_axis_width D O hO p hp x y hx hy hHull

end SKUpper.Geometry
