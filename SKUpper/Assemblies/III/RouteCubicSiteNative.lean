module
public import SKUpper.Assemblies.III.RouteCubicSiteEndpoint
public import SKUpper.Assemblies.III.RouteCubicSiteScheduledSlope
import all SKUpper.Route.FreshReuseTailSections
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper.Route.CubicSite

open Marked.NativeSchedule (AllGeometry history_arity_pos connectedAt)
open RestorationNative (Protection)
open private FreshReuseTailSections.fixedFamily FreshReuseTailSections.fixedFamily_eq from
  SKUpper.Route.FreshReuseTailSections

set_option backward.isDefEq.respectTransparency false

private theorem slopeComparison_native {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {k : ℕ} (hSize : k ≤ 4) (C : ConnectedAppends D k) (left right : Fin k) (protect : Protection k) :
    SlopeComparison A C left right protect := by
  let F := FreshReuseTailSections.fixedFamily C.base
  let E := connectedAt A g F ()
  have base : E.base = C.base := FreshReuseTailSections.fixedFamily_eq C.base
  refine ⟨E,base,slopeSections_scheduled (F := F) dom g hSize left right protect (),?_⟩
  exact fun full => slopePayoffIntegral_eq_on_same_base dom g C E left right protect full base.symm

theorem scheduledEndpointRankData_native : ScheduledEndpointRankDataStatement := by
  intro D K trial dom h
  let a := Classical.choice h
  let g : AllGeometry a.val := fun k H => (a.property k H (history_arity_pos H)).1
  refine ⟨fun moves fs _ => rankSections_native dom a.val g moves fs, ?_, ?_⟩
  · intro p _ hC
    exact slopeComparison_native dom g (by decide : (2 : ℕ) ≤ 4) (Classical.choice hC).val 0 1 none
  · intro p q _ hC
    exact slopeComparison_native dom g (by decide : (4 : ℕ) ≤ 4) (Classical.choice hC).val 0 1 (some (q,2,3))

theorem endpointChange_native (contact : OrdinaryContactStatement)
    (slope : PenalizedSlopeStatement) : EndpointChangeStatement :=
  endpointChange_of_scheduledRankData contact slope scheduledEndpointRankData_native

end SKUpper.Route.CubicSite
