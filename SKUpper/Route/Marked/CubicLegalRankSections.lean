module
public import SKUpper.Route.Marked.CubicRankVariation
public import SKUpper.Route.ScheduledSignedSections
public import SKUpper.Assemblies.VI.ReservedCanonicalConnectedTransportV9
import all SKUpper.Route.ScheduledSignedSections
import all SKUpper.Marked.GenealogyRanks
import all SKUpper.Marked.GenealogySourceSectionAssembly
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace SKUpper.Route.MarkedHeat
open PrivateForkGeometry (withinMoveSectionTestsV6)
open private SKUpper.Route.rankedSections_of_borel from SKUpper.Route.ScheduledSignedSections
open private measurable_legalChoice from SKUpper.Marked.GenealogyRanks
open private Marked.integrable_of_abs_bound from SKUpper.Marked.GenealogySourceSectionAssembly

theorem connectedRankSections_of_legalChart {D : Trial} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (f g : WithinMove H.vertices k → ℝ)
    (chart : FusionUnitMoveMeasurableV5 (D := D) H g)
    (agree : ∀ u, ReservedMoveLegalV4 D H u → g u = f u) :
    Marked.RankedSourceSections D H.skeleton (withinMoveSectionTestsV6 f) := by
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  let legal : Set (AddressChoice H.vertices) := {a | legalChoice D H.skeleton a}
  let free := Ioo (0 : ℝ) (1-D.s)
  have hm : MeasurableSet legal := measurable_legalChoice D H.skeleton
  have ha : ∀ᵐ a ∂ω, a ∈ legal := (addressRankMeasureLaw D _ _ H.skeleton hk).2.1
  have hw : ∀ᵐ w ∂ν, w ∈ free := ae_restrict_mem measurableSet_Ioo
  have pair {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {S : Set Y}
      (hs : MeasurableSet S) (hs' : ∀ᵐ y ∂μ, y ∈ S) :
      ∀ᵐ z ∂ω.prod μ, z ∈ legal ×ˢ S := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hm.prod hs)).mpr
    filter_upwards [ha] with a ha'
    filter_upwards [hs'] with y hy
    exact ⟨ha',hy⟩
  obtain ⟨hFresh,hSep,hSame,hBranch,hInd⟩ := rankedSections_of_borel H g chart
  refine ⟨fun i => (hFresh i).congr ?_, hSep.congr ?_, hSame.congr ?_, hBranch.congr ?_, hInd⟩
  · filter_upwards [ha] with a h
    exact agree (.oldFresh i a) h
  · filter_upwards [pair hm ha] with z h
    exact agree (.separate z.1 z.2) h
  · filter_upwards [ha] with a h
    exact congrArg (fun r => cdf D (choiceAddress D H.skeleton a).2 * r) (agree (.same a) h)
  · filter_upwards [pair measurableSet_Ioo hw] with z h
    dsimp only [withinMoveSectionTestsV6]
    split_ifs with hcut
    · exact agree (.branch z.1 z.2) ⟨h.1,h.2,hcut⟩
    · rfl

theorem splitRankIntegrable_of_legalCharts {D : Trial} (X : SplitRawTreeTest D)
    (A : AddressedSource D X.history) (c : Fin 2) (full : Bool)
    (receive : List (SplitRawTreeTest D) → ℝ) (hk : 0 < X.arity)
    (g : WithinMove X.history.vertices X.arity → ℝ)
    (chart : FusionUnitMoveMeasurableV5 (D := D) X.history g)
    (agree : ∀ u, ReservedMoveLegalV4 D X.history u → g u = receive [X.insert (u.apply A) c full])
    (ind : AEStronglyMeasurable (fun w => receive [X, splitIndependentRawTest D
      (A.independent w) c full]) (freeRanks D.s))
    {M : ℝ} (hM : 0 ≤ M)
    (withinBound : ∀ u : WithinMove X.history.vertices X.arity, |receive [X.insert (u.apply A) c full]| ≤ M)
    (indBound : ∀ w, |receive [X, splitIndependentRawTest D (A.independent w) c full]| ≤ M) :
    RankedSourceIntegrable D X.history.skeleton (activeSplitTestsV3 X A c full receive) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := PrivateForkGeometry.withinMoveRankedIntegrableV6_of_bounded_sections
    X.history hM withinBound (connectedRankSections_of_legalChart X.history hk _ g chart agree)
  exact ⟨h₁,h₂,h₃,h₄,Marked.integrable_of_abs_bound ind M indBound⟩

end SKUpper.Route.MarkedHeat
