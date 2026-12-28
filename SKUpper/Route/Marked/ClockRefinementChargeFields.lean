module
public import SKUpper.Route.Marked.ClockRefinementEndpointLaw
public import SKUpper.MarkedAdapters.NativeCanonicalGraftFieldsV4
public import SKUpper.MarkedAdapters.NativeCanonicalGraftKernelsV4

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open SKUpper.Marked SKUpper.Subdivision

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

theorem sourceClockRefinement_chargeFields_law {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (j : ℕ)
    (v : Fin l → FiniteCascadeRecordVertex ((sourceClockRefinement G j).refine G).tree)
    (path : Fin l → Fin k)
    (descends : ∀ i, nativeVertexPath (v i) <+:
      terminalNode ((sourceClockRefinement G j).refine G).tree (((sourceClockRefinement G j).refine G).labels (path i))) :
    let J := (sourceClockRefinement G j).refine G
    (rawLaw R J.level J.tree).map (fun z => (z.1,
      (fun i : Fin k => spinAt (E := VectorBrownianSample m) (J.labels i) z.2),
      (fun i : Fin l => (nativeGraftEntranceV4 R J.level (v i) z).2))) =
        observedTreeLaw R G path (fun i => J.level (v i).depth) := by
  intro J
  rw [← sourceClockRefinement_observedTreeLaw R hR G j path (fun i => J.level (v i).depth)]
  unfold observedTreeLaw
  apply congrArg (fun f => (rawLaw R J.level J.tree).map f)
  funext z
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext i
      exact (fieldAlong_eq_nativeVertexEntranceV4 R J.level J.schedule.1 (v i)
        (J.labels (path i)) (descends i) ((z.1,0),z.2)).symm

theorem sourceClockRefinement_chargeFields_integral {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (j : ℕ)
    (v : Fin l → FiniteCascadeRecordVertex ((sourceClockRefinement G j).refine G).tree)
    (path : Fin l → Fin k)
    (descends : ∀ i, nativeVertexPath (v i) <+:
      terminalNode ((sourceClockRefinement G j).refine G).tree (((sourceClockRefinement G j).refine G).labels (path i)))
    (P : ObservedTreeSample m k l → ℝ) (hP : Measurable P) :
    let J := (sourceClockRefinement G j).refine G
    (∫ z, P (z.1,(fun i => spinAt (E := VectorBrownianSample m) (J.labels i) z.2),
      (fun i => (nativeGraftEntranceV4 R J.level (v i) z).2)) ∂rawLaw R J.level J.tree) =
        ∫ z, P z ∂observedTreeLaw R G path (fun i => J.level (v i).depth) := by
  intro J
  let read : RawSample m J.tree → ObservedTreeSample m k l := fun z => (z.1,
    (fun i => spinAt (E := VectorBrownianSample m) (J.labels i) z.2),
    (fun i => (nativeGraftEntranceV4 R J.level (v i) z).2))
  have hm : Measurable read := measurable_fst.prodMk ((Measurable.of_eval fun i =>
    (measurable_observationLeafSpin J.tree (J.labels i)).comp measurable_snd).prodMk
      (Measurable.of_eval fun i => (measurable_nativeGraftEntranceV4 R J.level (v i)).snd))
  change (∫ z, P (read z) ∂rawLaw R J.level J.tree) = _
  rw [← sourceClockRefinement_chargeFields_law R hR G j v path descends]
  exact (integral_map hm.aemeasurable hP.aestronglyMeasurable).symm

end SKUpper.Route.MarkedHeat
