module
public import SKUpper.Route.Marked.ClockRefinementChargeFields
public import SKUpper.Route.Marked.ClockRefinedLeafAddress
public import SKUpper.Route.Marked.ClockVertexLabels
import all SKUpper.MarkedAdapters.NativeCanonicalGraftFieldsV4
import all SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open SKUpper.Marked SKUpper.Subdivision

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

open private common_vertex_le_original_meet from SKUpper.MarkedAdapters.NativeCanonicalGraftFieldsV4
open private measurable_sourceAddressField from SKUpper.W.K_III_1_1_2ccaf4d729a5.Main

theorem sourceAddressField_eq_descending_of_le {m k : ℕ} (R : CascadeRow m) (H : HistoryTree k)
    (a : TreeAddress H.vertices) (ha : a.2 ≤ H.skeleton.level a.1)
    (i : Fin k) (hi : onAncestry H.skeleton a.1 (H.skeleton.terminal i)) (z : RowRecord m k H) :
    sourceAddressField R H a z =
      fieldAlong R H.original.level H.original.tree (H.original.labels i) 0 z.2 a.2 := by
  classical
  have he : ∃ j, onAncestry H.skeleton a.1 (H.skeleton.terminal j) := ⟨i,hi⟩
  unfold sourceAddressField
  rw [dite_eq_left he]
  exact fieldAlong_agree_before_meet R H.original.level H.original.schedule.1 H.original.tree
    (H.original.labels he.choose) (H.original.labels i) 0 z.2 a.2
    (ha.trans (common_vertex_le_original_meet H _ _ a.1 he.choose_spec hi))

theorem sourceClockRefinement_sourceAddressFields_law {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (H : HistoryTree k) (j : ℕ)
    (v : Fin l → FiniteCascadeRecordVertex ((sourceClockRefinement H.original j).refine H.original).tree) :
    let C := sourceClockRefinement H.original j
    let G := C.refine H.original
    let a := fun i => C.vertexAddress H H.original.tree [] (v i)
    (rawLaw R G.level G.tree).map (fun z => (z.1,
      (fun i : Fin k => spinAt (E := VectorBrownianSample m) (G.labels i) z.2),
      (fun i : Fin l => (nativeGraftEntranceV4 R G.level (v i) z).2))) =
      (rawLaw R H.original.level H.original.tree).map (fun z => (z.1,
        (fun i : Fin k => spinAt (E := VectorBrownianSample m) (H.original.labels i) z.2),
        (fun i : Fin l => sourceAddressField R H (a i) z))) := by
  intro C G a
  let path := fun i => clockVertexLabel G (v i)
  have hBelow (i : Fin l) : vertexCarriesLeaf G.tree (v i) (G.labels (path i)) := clockVertexLabel_carries G (v i)
  have hPrefix (i : Fin l) : nativeVertexPath (v i) <+: terminalNode G.tree (G.labels (path i)) :=
    clockVertexLabel_prefix G (v i)
  have hAddr (i : Fin l) : onAncestry H.skeleton (a i).1 (H.skeleton.terminal (path i)) ∧
      H.skeleton.level (H.skeleton.parent (a i).1) ≤ (a i).2 ∧
      (a i).2 ≤ H.skeleton.level (a i).1 ∧ (a i).2 = G.level (v i).depth :=
    C.vertexAddress_on_descendant H (v i) (path i) (hBelow i)
  rw [sourceClockRefinement_chargeFields_law R hR H.original j v path hPrefix]
  unfold observedTreeLaw
  apply congrArg (fun f => (rawLaw R H.original.level H.original.tree).map f)
  funext z
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext i
      change fieldAlong R H.original.level H.original.tree (H.original.labels (path i)) 0 z.2
        (G.level (v i).depth) = sourceAddressField R H (a i) z
      rw [← (hAddr i).2.2.2]
      exact (sourceAddressField_eq_descending_of_le R H (a i) (hAddr i).2.2.1 (path i) (hAddr i).1 z).symm

theorem sourceClockRefinement_sourceAddressFields_integral {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (H : HistoryTree k) (j : ℕ)
    (v : Fin l → FiniteCascadeRecordVertex ((sourceClockRefinement H.original j).refine H.original).tree)
    (P : ObservedTreeSample m k l → ℝ) (hP : Measurable P) :
    let C := sourceClockRefinement H.original j
    let G := C.refine H.original
    let a := fun i => C.vertexAddress H H.original.tree [] (v i)
    (∫ z, P (z.1,(fun i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2),
      (fun i => (nativeGraftEntranceV4 R G.level (v i) z).2)) ∂rawLaw R G.level G.tree) =
      ∫ z, P (z.1,(fun i => spinAt (E := VectorBrownianSample m) (H.original.labels i) z.2),
        (fun i => sourceAddressField R H (a i) z)) ∂rawLaw R H.original.level H.original.tree := by
  intro C G a
  let F : RawSample m G.tree → ObservedTreeSample m k l := fun z => (z.1,
    (fun i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2),
    (fun i => (nativeGraftEntranceV4 R G.level (v i) z).2))
  let f : RawSample m H.original.tree → ObservedTreeSample m k l := fun z => (z.1,
    (fun i => spinAt (E := VectorBrownianSample m) (H.original.labels i) z.2),
    (fun i => sourceAddressField R H (a i) z))
  have hF : Measurable F := measurable_fst.prodMk ((Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd).prodMk
      (Measurable.of_eval fun i => (measurable_nativeGraftEntranceV4 R G.level (v i)).snd))
  have hf' (i : Fin l) : Measurable (fun z : RowRecord m k H => sourceAddressField R H (a i) z) :=
    (measurable_sourceAddressField (fun i => (hR.2.2.2 i).2.1.measurable) H).comp
      (measurable_const.prodMk measurable_id)
  have hf : Measurable f := measurable_fst.prodMk ((Measurable.of_eval fun i =>
    (measurable_observationLeafSpin H.original.tree (H.original.labels i)).comp measurable_snd).prodMk
      (Measurable.of_eval hf'))
  change (∫ z, P (F z) ∂rawLaw R G.level G.tree) = ∫ z, P (f z) ∂rawLaw R H.original.level H.original.tree
  rw [← integral_map hF.aemeasurable hP.aestronglyMeasurable,← integral_map hf.aemeasurable hP.aestronglyMeasurable]
  exact congrArg (fun μ => ∫ z, P z ∂μ) (sourceClockRefinement_sourceAddressFields_law R hR H j v)

end SKUpper.Route.MarkedHeat
