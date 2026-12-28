module
public import SKUpper.Route.FusionUnitScheduledIntegration
public import SKUpper.Assemblies.III.ReservedPrivateForkChargeV6
import all SKUpper.Route.FusionUnitScheduledIntegration
import all SKUpper.Assemblies.III.ReservedPrivateForkChargeV6

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Classical

namespace SKUpper.Route

open Marked.NativeSchedule
open PrivateForkGeometry (withinMoveSectionTestsV6)

open private SKUpper.Route.innerSections from SKUpper.Route.FusionUnitScheduledIntegration
open private SKUpper.PrivateForkGeometry.withinMoveChargeIntegrable_of_bounded_sections
  from SKUpper.Assemblies.III.ReservedPrivateForkChargeV6

set_option backward.isDefEq.respectTransparency false

theorem signedWithinMoveIntegrable_of_rankedSections {D : Trial} {k : ℕ}
    (H : HistoryTree k) (f : WithinMove H.vertices k → ℝ)
    (sections : Marked.RankedSourceSections D H.skeleton (withinMoveSectionTestsV6 f))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ u, |f u| ≤ M) :
    ProtectedReuseChoiceV2.WithinMoveIntegrable (D := D) H f :=
  PrivateForkGeometry.withinMoveChargeIntegrable_of_bounded_sections (D := D) H hM bound sections

private theorem rankedSections_of_borel {D : Trial} {k : ℕ} (H : HistoryTree k)
    (f : WithinMove H.vertices k → ℝ) (sections : FusionUnitMoveMeasurableV5 (D := D) H f) :
    Marked.RankedSourceSections D H.skeleton (withinMoveSectionTestsV6 f) := by
  obtain ⟨hOldFresh,hSeparate,hSame,hBranch⟩ := sections
  have hc : Measurable (fun a : AddressChoice H.vertices => cdf D (choiceAddress D H.skeleton a).2) :=
    (Paper.parisiCDF_measurable D.profile.val).comp
      (measurable_subtype_coe.comp (measurable_choiceAddress D H.skeleton).snd)
  exact ⟨fun i => (hOldFresh i).aestronglyMeasurable, hSeparate.aestronglyMeasurable,
    (hc.mul hSame).aestronglyMeasurable, hBranch.aestronglyMeasurable, aestronglyMeasurable_const⟩

section Scheduled

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} (g : AllGeometry choices) (F : HistoryFamily I k)
  (f : ScheduledMoveRows.Readout (pipeline choices g F))

def ScheduledSignedFixedFirstSections : Prop :=
  ∀ x u, Marked.RankedSourceSections D (u.apply ((pipeline choices g F).first x)).after.skeleton
    (withinMoveSectionTestsV6 (f x u))

theorem scheduledSignedFixedFirstSections_of_rawRows
    (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f)) :
    ScheduledSignedFixedFirstSections g F f :=
  fun x u => rankedSections_of_borel (u.apply ((pipeline choices g F).first x)).after
    (f x u) (innerSections g F f hm x u)

theorem scheduledSignedInnerIntegrable_of_rankSections
    (sections : ScheduledSignedFixedFirstSections g F f)
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ x u v, |f x u v| ≤ M) :
    ∀ x u, ProtectedReuseChoiceV2.WithinMoveIntegrable (D := D)
      (u.apply ((pipeline choices g F).first x)).after (f x u) :=
  fun x u => signedWithinMoveIntegrable_of_rankedSections _ _ (sections x u) hM (bound x u)

theorem scheduledSignedInnerIntegrable_of_rawRows
    (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ x u v, |f x u v| ≤ M) :
    ∀ x u, ProtectedReuseChoiceV2.WithinMoveIntegrable (D := D)
      (u.apply ((pipeline choices g F).first x)).after (f x u) :=
  scheduledSignedInnerIntegrable_of_rankSections g F f
    (scheduledSignedFixedFirstSections_of_rawRows g F f hm) hM bound

end Scheduled

end SKUpper.Route
