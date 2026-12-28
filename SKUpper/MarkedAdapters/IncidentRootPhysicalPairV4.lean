module
public import SKUpper.MarkedAdapters.IncidentIndependentPairSquareV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.RetainedIndependentPairV4
import SKUpper.Joint.ContractedMeets
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped BigOperators

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private rawLaw_integral_records from SKUpper.MarkedAdapters.IncidentSpatialHeatV4
open private meets_two from SKUpper.MarkedAdapters.RetainedIndependentPairV4

theorem rootFutureSquare_oldIntegralV4 (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    (r : Level) (F : SourceSpin D → ℝ) :
    (∫ g, sourceFutureSquare R g 0 r 0 F ∂rowRoot R) =
      rowTestValue D R (independentPairTreeV4 r) (fun σ => F (σ 0) * F (σ 1)) := by
  let T := IndependentGenealogy.tree
  let q := IndependentGenealogy.schedule r
  let P := independentNativePairProductV4 F
  have hc (i : Fin ((D.N-1)+2)) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  let := rowRoot_probability R (rootTilt _ R hR)
  have : IsProbabilityMeasure (rawLaw R q T) := (normalizedRowLawsV3.1 _ R hR).2.2.2.2.2.2.2
    2 q T (independentPairTreeV4 r).schedule.2.1 (independentPairTreeV4 r).schedule.1 (independentPairTreeV4 r).schedule.2.2
  obtain ⟨C,hC⟩ := (Set.finite_range fun σ => ‖F σ‖).bddAbove
  have hc₀ : 0 ≤ C := (norm_nonneg _).trans (hC ⟨fun _ => false,rfl⟩)
  have hi : Integrable (P ∘ Prod.snd) (rawLaw R q T) :=
    Integrable.of_bound ((measurable_independentNativePairProductV4 F).comp measurable_snd).aestronglyMeasurable (C*C)
      (.of_forall fun _ => by
        simp only [Function.comp_apply,P,independentNativePairProductV4,norm_mul]
        exact mul_le_mul (hC ⟨_,rfl⟩) (hC ⟨_,rfl⟩) (norm_nonneg _) hc₀)
  calc
    _ = ∫ g, ∫ y, P y ∂treeContinuation R g q T 0 ∂rowRoot R := by
      apply integral_congr_ae
      exact .of_forall fun g => sourceFutureSquare_eq_independentConditionalV4 R hR g r 0 F
    _ = ∫ z : RawSample ((D.N-1)+2) T, (P ∘ Prod.snd) z ∂rawLaw R q T :=
      (rawLaw_integral_records R q T hc P hi).symm
    _ = _ := rfl

theorem incidentIndependent_value_eq_canonicalV4 (D : Trial) (ζ : SourceParameters)
    (hR : AdmissibleRow (twoProbeRow D ζ)) (color : Fin 2) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geometry : CanonicalAppendGeometry A) {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) :
    (rawIndependentTest D (A.independent w) (sourcePairTest D color (fun _ => sourceRestOverlap D))).value ζ =
      rowTestValue D (twoProbeRow D ζ) (independentPairTreeV4 (freeQuantile D w))
        (fun σ => sourcePairTest D color (fun _ => sourceRestOverlap D) (freeQuantile D w) (σ 0) (σ 1)) := by
  let G := (A.independent w).original
  obtain ⟨z,_,hcut,_⟩ := geometry.2.2.2.2.2 w hw
  have hmeet : meetLevel G.level (G.labels 0) (G.labels 1) = freeQuantile D w :=
    (sameOriginalTerminal_of_contraction _ _ _ _ ⟨(A.independent w).contraction⟩ 0 1).trans hcut
  change rowTestValue D (twoProbeRow D ζ) G _ = _
  apply rowTestValue_eq_of_labelled_meetsV4 D _ hR
  exact meets_two hmeet

end SKUpper.Marked.IncidentSpatial
