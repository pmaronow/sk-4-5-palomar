module
public import SKUpper.Assemblies.III.RouteCubicSiteAbsoluteBounds
public import SKUpper.Route.Marked.CubicScheduledSuffix
public import SKUpper.Route.FusionUnitSectionCoordinates
public import SKUpper.Route.Marked.CubicLegalRankSections
import all SKUpper.Route.RestorationSlopeAxis
import all SKUpper.Route.FreshReuseTailSections
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Route.CubicSite

open Marked.NativeSchedule
open MarkedHeat (ScheduledSplitFactor rankHistoryRelabelRefl
  splitRankIntegrable_of_legalCharts independentSplitPayoff)
open private RestorationSlope.fixedTest RestorationSlope.fixedTest_eq from SKUpper.Route.RestorationSlopeAxis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private def fixedFactor {D : Trial} (X : SplitRawTreeTest D) : ScheduledSplitFactor D Unit :=
  ⟨X.arity,_,RestorationSlope.fixedTest X⟩

private theorem fixedFactor_test {D : Trial} (X : SplitRawTreeTest D) :
    (fixedFactor X).test () = X :=
  RestorationSlope.fixedTest_eq X

theorem rankedIntegrable_of_scheduledSuffix {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (geometry : AllGeometry A)
    (t : ℝ) (full : Bool) (moves : List (Fin 2)) (c : Fin 2)
    {I : Type} [MeasurableSpace I] (before : List (ScheduledSplitFactor D I))
    (X : ScheduledSplitFactor D I) (after : List (ScheduledSplitFactor D I)) (x : I) :
    RankedSourceIntegrable D (X.test x).history.skeleton
      (activeSplitTestsV3 (X.test x) (A X.arity (X.history.history x)) c full (fun ys =>
        splitSourceJet A t full moves (before.map (fun Y => Y.test x) ++ ys ++ after.map (fun Y => Y.test x)))) := by
  let H := X.history.history x
  let S := A X.arity H
  let f := MarkedHeat.connectedSplitPayoff A t full moves before X after c
  let g (u : WithinMove H.vertices X.arity) := f x (u.apply (Marked.NativeSchedule.sourceAt A X.history x))
  have hCell (s : MoveSlot X.history.ref.vertices X.arity) (C : Marked.NativeSchedule.Patterns D X.history s) :
      Measurable (fun p : Marked.NativeSchedule.PatternFiber C => f p.val.1 ((Marked.NativeSchedule.cellOf A C).append p)) := by
    simpa only [MarkedHeat.appendCellFactors_test, f, MarkedHeat.connectedSplitPayoff] using
      MarkedHeat.measurable_scheduledSplitJet dom A geometry t full moves
        (MarkedHeat.appendCellFactors before X after (Marked.NativeSchedule.cellOf A C) c full)
  have chart : FusionUnitMoveMeasurableV5 (D := D) H g := by
    apply fusionUnitMoveMeasurable_of_slotMeasurable
    intro s
    have hp : Measurable (fun w : ℝ × ℝ => (x,w)) := measurable_const.prodMk measurable_id
    simpa only [g,Function.comp_def] using
      (MarkedHeat.measurable_scheduledAppend_slot A X.history f s (hCell s)).comp hp
  have agree (u : WithinMove H.vertices X.arity) (hu : ReservedMoveLegalV4 D H u) :
      g u = f x (u.apply S) := by
    let R := rankHistoryRelabelRefl H
    have names : u.mapNamesV6 R.spin R.rankEquiv = u := by
      have addr (a : AddressChoice H.vertices) : R.rankEquiv a = a := by
        rcases a with a | ⟨a,w⟩ <;> rfl
      have spin (i : Fin X.arity) : R.spin i = i := rfl
      cases u <;> simp only [WithinMove.mapNamesV6,addr,spin]
    let M := reservedCanonicalMoveRelabelV9 R (Marked.NativeSchedule.sourceAt A X.history x) S
      (Marked.NativeSchedule.sourceAt_geometry A geometry X.history x) (geometry _ H) u hu
    have e := MarkedHeat.connectedSuffix_relabel dom A geometry t full moves before X after c x M
    rw [names] at e
    exact e
  have hm := MarkedHeat.measurable_masked_independentSplitPayoff dom A geometry t full moves before X after c
    (fun _ _ fs => MarkedHeat.measurable_scheduledSplitJet dom A geometry t full moves fs)
  have hP : Measurable (fun w : ℝ => (x,w)) := measurable_const.prodMk measurable_id
  have hI : AEStronglyMeasurable (independentSplitPayoff A t full moves before X after c x)
      (freeRanks D.s) := by
    refine (hm.comp hP).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1-D.s))]
      with w hw
    exact indicator_of_mem hw _
  obtain ⟨M,hM,hc,hi⟩ := continuation_uniform dom A full t moves
    (before.map (fun Y => Y.test x)) (X.test x) (after.map (fun Y => Y.test x)) c
  let receive (ys : List (SplitRawTreeTest D)) :=
    splitSourceJet A t full moves (before.map (fun Y => Y.test x) ++ ys ++ after.map (fun Y => Y.test x))
  change RankedSourceIntegrable D H.skeleton (activeSplitTestsV3 (X.test x) S c full receive)
  refine splitRankIntegrable_of_legalCharts (X.test x) S c full receive
    (history_arity_pos H) g chart ?_ ?_ hM ?_ ?_
  · intro u hu
    simpa only [f,receive,MarkedHeat.connectedSplitPayoff] using agree u hu
  · change AEStronglyMeasurable (independentSplitPayoff A t full moves before X after c x)
      (freeRanks D.s)
    exact hI
  · intro u
    simpa only [receive,S,H,ScheduledSplitFactor.test,RestorationSlope.SplitTestOn.test,
      List.append_assoc,List.cons_append,List.nil_append] using hc u
  · intro w
    simpa only [receive,S,H,ScheduledSplitFactor.test,RestorationSlope.SplitTestOn.test,
      List.append_assoc,List.cons_append,List.nil_append] using hi w

theorem rankedIntegrable_of_suffixBorel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (geometry : AllGeometry A)
    (t : ℝ) (full : Bool) (moves : List (Fin 2)) (c : Fin 2)
    (before : List (SplitRawTreeTest D)) (X : SplitRawTreeTest D) (after : List (SplitRawTreeTest D)) :
    RankedSourceIntegrable D X.history.skeleton
      (activeSplitTestsV3 X (A X.arity X.history) c full (fun ys =>
        splitSourceJet A t full moves (before ++ ys ++ after))) := by
  have h := rankedIntegrable_of_scheduledSuffix dom A geometry t full moves c
    (before.map fixedFactor) (fixedFactor X) (after.map fixedFactor) ()
  have he : ∀ fs : List (SplitRawTreeTest D),
      (fs.map fixedFactor).map (fun Y => Y.test ()) = fs := by
    intro fs
    rw [List.map_map]
    exact by simp [Function.comp_def,fixedFactor_test]
  change RankedSourceIntegrable D ((fixedFactor X).test ()).history.skeleton
    (activeSplitTestsV3 ((fixedFactor X).test ()) (A ((fixedFactor X).test ()).arity
      ((fixedFactor X).test ()).history) c full (fun ys =>
        splitSourceJet A t full moves
          ((before.map fixedFactor).map (fun Y => Y.test ()) ++ ys ++
            (after.map fixedFactor).map (fun Y => Y.test ())))) at h
  rw [fixedFactor_test X,he before,he after] at h
  exact h

theorem rankSections_native {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (geometry : AllGeometry A)
    (colors : List (Fin 2)) (start : List (Factor D)) :
    RankSections A colors start := by
  intro c moves before X after _ full
  exact rankedIntegrable_of_suffixBorel dom A geometry 1 full moves c
    (before.map (Factor.read full)) (X.read full) (after.map (Factor.read full))

end SKUpper.Route.CubicSite
