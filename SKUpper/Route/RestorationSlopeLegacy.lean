module
public import SKUpper.Route.RestorationSlopeSmooth
public import SKUpper.Route.RestorationSlopeChoice
public import SKUpper.Route.RestorationNativeSmooth
import SKUpper.Route.Marked.SourceHeatHandoff
import all SKUpper.Route.FreshReuseTailSections
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Topology

namespace SKUpper.Route.RestorationSlope
open Marked.NativeSchedule
open RestorationNative (Protection)

open private FreshReuseTailSections.fixedFamily FreshReuseTailSections.fixedFamily_eq
  from SKUpper.Route.FreshReuseTailSections

set_option backward.isDefEq.respectTransparency false

theorem contDiffOn_packet {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (jets : CompensatedSourceRepeatedSourceJetStatement)
    {A : SourceChoices D} (a : RealizedSourceChoices D A) (g : AllGeometry A)
    {k : ℕ} (C : ConnectedAppends D k) (left right : Fin k) (protect : Protection k) (paired : Bool) :
    ContDiffOn ℝ 1 (fun t => sourcePrefactor D paired *
      C.integral (fun u v => term D A left right protect t (C.summand u v))) (Icc 0 1) := by
  let F : Marked.NativeSchedule.HistoryFamily Unit k := FreshReuseTailSections.fixedFamily C.base
  let E : ConnectedAppends D k := Marked.NativeSchedule.connectedAt (I := Unit) A g F ()
  have he : C.base = E.base := (FreshReuseTailSections.fixedFamily_eq C.base).symm
  have h := scheduled_contDiffOn (I := Unit) dom jets a g F left right protect ()
  have h' : ContDiffOn ℝ 1 (fun t => C.integral (fun u v =>
      term D A left right protect t (C.summand u v))) (Icc 0 1) :=
    h.congr (fun t _ => integral_eq_on_same_base dom g C E left right protect t he)
  simpa only [Pi.mul_def] using (contDiffOn_const (c := sourcePrefactor D paired)).mul h'

theorem activeRestorationAxisSmooth : ActiveRestorationAxisSmoothV3Statement := by
  intro D K tag dom mark p q originals
  have available : Nonempty (realizedChoices D) := by
    obtain ⟨A,a,_⟩ := Marked.realizedRankFamilyV4 D K tag dom
    exact ⟨⟨A,a⟩⟩
  let A := Classical.choice available
  let g : AllGeometry A.val := fun k H => (A.property k H (history_arity_pos H)).1
  cases mark with
  | oneOriginal =>
    let packet := singleForkScheduledChoice A.val g ⟨p,originals.1⟩
    have selected : Nonempty (singleForkAppendsChoice D p) := ⟨packet⟩
    have h := contDiffOn_packet dom MarkedHeat.repeatedSourceJet A.property g
      (Classical.choice selected).val 0 1 none false
    refine h.congr (fun t _ => ?_)
    simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left available,dite_eq_left selected]
    rfl
  | protectedPair =>
    change orderedOriginals D p q at originals
    let packet := scheduledProtectedEndpointPacket g originals
    have selected : Nonempty (protectedAppendsChoice D p q) := ⟨packet⟩
    have h := contDiffOn_packet dom MarkedHeat.repeatedSourceJet A.property g
      (Classical.choice selected).val 0 1 (some (q,2,3)) true
    refine h.congr (fun t _ => ?_)
    simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left available,dite_eq_left selected]
    rfl

theorem activeCoefficientRegularity_of_splitAxes (split : ActiveCubicSplitAxesSmoothV3Statement) :
    ActiveCoefficientRegularityStatement :=
  RestorationNative.activeCoefficientRegularity_of_native split activeRestorationAxisSmooth

end SKUpper.Route.RestorationSlope
