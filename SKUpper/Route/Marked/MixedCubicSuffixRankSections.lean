module
public import SKUpper.Route.Marked.CubicScheduledSuffix
public import SKUpper.Route.Marked.CubicReachableRankBound
public import SKUpper.Route.Marked.CubicOriginalAxis
import all SKUpper.Route.RestorationSlopeTransport
import all SKUpper.Route.FreshReuseTailSections
public import SKUpper.Route.PureCubicAxis
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical ContDiff
namespace SKUpper.Route.MarkedHeat
open Marked.NativeSchedule

open private RestorationSlope.mapMove_identity from SKUpper.Route.RestorationSlopeTransport
open private FreshReuseTailSections.fixedFamily FreshReuseTailSections.fixedFamily_eq
  from SKUpper.Route.FreshReuseTailSections

private def constantFactor {D : Trial} (X : SplitRawTreeTest D) : ScheduledSplitFactor D Unit where
  arity := X.arity
  history := FreshReuseTailSections.fixedFamily X.history
  payoff := ⟨fun z => X.scalarTest z.2,fun z => X.restTest z.2,
    (measurable_of_finite _).comp measurable_snd,(measurable_of_finite _).comp measurable_snd⟩

@[simp] private theorem constantFactor_test {D : Trial} (X : SplitRawTreeTest D) :
    (constantFactor X).test () = X := by
  cases X
  simp only [ScheduledSplitFactor.test,RestorationSlope.SplitTestOn.test,constantFactor]
  congr 1
  exact FreshReuseTailSections.fixedFamily_eq _

private def RankChartsAt {D : Trial} (A : SourceChoices D) (c : Fin 2) (suffix : List (Fin 2))
    (full : Bool) (t : ℝ) (pre : List (SplitRawTreeTest D)) (X : SplitRawTreeTest D)
    (post : List (SplitRawTreeTest D)) : Prop :=
  let receive := fun ys => splitSourceJet A t full suffix (pre ++ ys ++ post)
  let S := A X.arity X.history
  (∃ g, FusionUnitMoveMeasurableV5 (D := D) X.history g ∧
    ∀ u, ReservedMoveLegalV4 D X.history u → g u = receive [X.insert (u.apply S) c full]) ∧
  AEStronglyMeasurable (fun w => receive [X,splitIndependentRawTest D (S.independent w) c full])
    (freeRanks D.s)

private theorem rankChartsAt_schedule {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (geo : Marked.NativeSchedule.AllGeometry A) (c : Fin 2)
    (suffix : List (Fin 2)) (full : Bool) (t : ℝ) {I : Type} [MeasurableSpace I]
    (pre : List (ScheduledSplitFactor D I)) (X : ScheduledSplitFactor D I)
    (post : List (ScheduledSplitFactor D I)) (x : I) :
    RankChartsAt A c suffix full t (pre.map (fun Y => Y.test x)) (X.test x)
      (post.map (fun Y => Y.test x)) := by
  let F := X.history
  let S := A X.arity (F.history x)
  let T := Marked.NativeSchedule.sourceAt A F x
  let P := connectedSplitPayoff A t full suffix pre X post c
  let read (w : WithinMove (F.history x).vertices X.arity) := P x (w.apply T)
  have tail (J : Type) [MeasurableSpace J] (ys : List (ScheduledSplitFactor D J)) :=
    measurable_scheduledSplitJet dom A geo t full suffix ys
  constructor
  · refine ⟨read, fusionUnitMoveMeasurable_of_slotMeasurable (F.history x) read ?_, ?_⟩
    · intro s
      have cells (p : Marked.NativeSchedule.Patterns D F s) : Measurable (fun z : Marked.NativeSchedule.PatternFiber p =>
          P z.val.1 ((Marked.NativeSchedule.cellOf A p).append z)) := by
        simpa only [P,connectedSplitPayoff,appendCellFactors_test] using
          tail _ (appendCellFactors pre X post (Marked.NativeSchedule.cellOf A p) c full)
      have hm := measurable_scheduledAppend_slot A F P s cells
      exact hm.comp ((measurable_const (a := x)).prodMk (measurable_id (α := ℝ × ℝ)))
    · intro w hw
      let R := rankHistoryRelabelRefl (F.history x)
      have M := reservedCanonicalMoveRelabelV9 R T S (Marked.NativeSchedule.sourceAt_geometry A geo F x)
        (geo _ _) w hw
      have he : w.mapNamesV6 R.spin R.rankEquiv = w := RestorationSlope.mapMove_identity (F.history x) w
      rw [he] at M
      exact connectedSuffix_relabel dom A geo t full suffix pre X post c x M
  · have hi := (measurable_masked_independentSplitPayoff dom A geo t full suffix pre X post c tail).comp
      ((measurable_const (a := x)).prodMk (measurable_id (α := ℝ)))
    apply hi.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1-D.s))] with w hw
    exact indicator_of_mem hw _

private theorem rankChartsAt_fixed {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (realized : RealizedSourceChoices D A)
    (c : Fin 2) (suffix : List (Fin 2)) (t : ℝ) (pre : List (SplitRawTreeTest D))
    (X : SplitRawTreeTest D) (post : List (SplitRawTreeTest D)) :
    RankChartsAt A c suffix false t pre X post := by
  let geo : Marked.NativeSchedule.AllGeometry A := fun k H => (realized k H (history_arity_pos H)).1
  simpa only [List.map_map,Function.comp_def,constantFactor_test,List.map_id'] using
    rankChartsAt_schedule dom A geo c suffix false t (pre.map constantFactor) (constantFactor X)
      (post.map constantFactor) ()

private theorem rankSectionsAt_start {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (realized : RealizedSourceChoices D A)
    (start : List (SplitRawTreeTest D)) {L : ℕ} {B : ℝ} (hb : 1 ≤ B)
    (size : (start.map SplitRawTreeTest.arity).sum ≤ L)
    (bounds : ∀ X ∈ start, 0 < X.arity ∧ (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B) :
    MixedCubicRankSections A start :=
  mixedCubicRankSections_of_legalCharts dom A start hb size bounds
    (fun c moves pre X post _ t _ => rankChartsAt_fixed dom A realized c moves t pre X post)

theorem mixedCubicSuffixRankSections {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (realized : RealizedSourceChoices D A) :
    MixedCubicOriginalRankSections D A := by
  constructor
  · intro p _ h
    let H := (Classical.choice h).val.base
    obtain ⟨hs,hb⟩ := mixedCubicOneOriginalFactorBounds D H
    exact rankSectionsAt_start dom A realized _ le_rfl hs hb
  · intro p q _ h
    let H := (Classical.choice h).val.base
    have both (separate : Bool) := mixedCubicProtectedFactorBounds D q H separate
    exact ⟨rankSectionsAt_start dom A realized _ (both false).1 (both false).2.1 (both false).2.2,
      rankSectionsAt_start dom A realized _ (both true).1 (both true).2.1 (both true).2.2⟩

theorem mixedCubicAxis {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (test : MarkedTest) (p q : Level)
    (h : activeOriginalDomain D test p q) :
    ContDiffOn ℝ 1 (fun t => activeSplitCorner D test p q [0,1,1] t false) (Icc 0 1) :=
  mixedCubicAxis_of_originalRankSections
    (fun _ _ _ hd hA => mixedCubicSuffixRankSections hd _ (Classical.choice hA).property)
    D K tag dom test p q h

theorem mixedCubicAxisV1 : SKUpper.Route.MixedCubicAxisV1Statement :=
  fun _ _ _ dom tag p q h => mixedCubicAxis dom tag p q h

example : ActiveCubicSplitAxesSmoothV3Statement := SKUpper.Route.cubicAxes_of_mixed mixedCubicAxisV1

end SKUpper.Route.MarkedHeat
