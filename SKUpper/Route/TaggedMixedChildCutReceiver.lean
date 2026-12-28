module
public import SKUpper.Route.TaggedMixedChildGrouping
import all SKUpper.Route.TaggedMixedChildCurrent
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Route.ThermalPhaseSchedule
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace SKUpper.Route
open TaggedDisconnectedV3
open private ThermalPhaseSchedule.section_five_pos from SKUpper.Route.ThermalPhaseSchedule

def TaggedFirstActiveUniqueCutStatement : Prop :=
  OnPrescribedPackets (fun {D} {_} A _ _ r s =>
    ∀ u, legalWithinMove D A.base u → firstTagWeight A r u = 1 →
      let U := u.apply A.first
      ∃ q : Fin (U.after.vertices+1),
        UniqueOriginalCut U.after q ∧ U.after.skeleton.level q = s)

private theorem selectedMixed_eq_placement {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    (A : ConnectedAppends D k) (a b : Fin k) (r s : Level)
    (hs : s ∈ physicalInterior) (u : A.FirstChoice)
    (hu : firstTagWeight A r u = 1)
    (q : Fin ((u.apply A.first).after.vertices+1))
    (hq : UniqueOriginalCut (u.apply A.first).after q)
    (hLevel : (u.apply A.first).after.skeleton.level q = s) :
    let U := u.apply A.first
    let H := U.after
    let V := A.second u
    withinMoveIntegral (D := D) H (selectedMoment A a b r s {1,2} u) =
      (∑ p ∈ taggedCutPairs H.skeleton q, withinMoveIntegral (D := D) H
        (taggedCurrentCutComponent V U.first U.second q p)) ∧
    withinMoveIntegral (D := D) H (selectedMoment A a b r s {0,2} u) =
      (∑ p ∈ taggedCutPairs H.skeleton q, withinMoveIntegral (D := D) H
        (taggedCurrentCutComponent V (U.keep.spin a) (U.keep.spin b) q p)) := by
  let U := u.apply A.first
  let H := U.after
  let V := A.second u
  have hk : 0 < U.arity := Nat.zero_lt_of_lt U.first.isLt
  have hInterior : H.skeleton.level q ∈ physicalInterior := hLevel ▸ hs
  have hUse (i j : Fin U.arity) :
      TaggedEarlierV3.oldAndCurrentIntegral (D := D) H
        (fun v => taggedSecondFourSpin D (v.apply V) i j s) =
      ∑ p ∈ taggedCutPairs H.skeleton q, withinMoveIntegral (D := D) H
        (taggedCurrentCutComponent V i j q p) := by
    have h := taggedFourthMoment_withinMove_eq_cutComponent_sum hρ V
      (A.secondGeometry u) i j q hq hInterior
    change withinMoveIntegral (D := D) H
      (fun v => taggedSecondFourSpin D (v.apply V) i j (H.skeleton.level q)) = _ at h
    rw [hLevel] at h
    exact (taggedFourthMoment_withinMove_eq_current V (A.secondGeometry u) hk i j s).symm.trans h
  obtain ⟨hFirst,hOld⟩ := taggedMixedCurrentBlocks A a b r s u
  constructor
  · simpa only [hu,one_mul] using hFirst.trans (congrArg (firstTagWeight A r u * ·) (hUse U.first U.second))
  · simpa only [hu,one_mul] using
      hOld.trans (congrArg (firstTagWeight A r u * ·) (hUse (U.keep.spin a) (U.keep.spin b)))

theorem selectedMixedCurrentPlacements_of_uniqueCut (hCut : TaggedFirstActiveUniqueCutStatement) :
    OnPrescribedPackets (fun {D} {_} A a b r s =>
      ∀ u, legalWithinMove D A.base u → firstTagWeight A r u = 1 →
        let U := u.apply A.first
        let H := U.after
        let V := A.second u
        ∃ q : Fin (H.vertices+1), UniqueOriginalCut H q ∧ H.skeleton.level q = s ∧
          withinMoveIntegral (D := D) H (selectedMoment A a b r s {1,2} u) =
            (∑ p ∈ taggedCutPairs H.skeleton q, withinMoveIntegral (D := D) H
              (taggedCurrentCutComponent V U.first U.second q p)) ∧
          withinMoveIntegral (D := D) H (selectedMoment A a b r s {0,2} u) =
            (∑ p ∈ taggedCutPairs H.skeleton q, withinMoveIntegral (D := D) H
              (taggedCurrentCutComponent V (U.keep.spin a) (U.keep.spin b) q p))) := by
  intro D K tag hTag hD p hp
  have hρ : 0 < D.ρ := ThermalPhaseSchedule.section_five_pos hD
  obtain ⟨hSingle,hProtected⟩ := hCut D K tag hTag hD p hp
  constructor
  · intro A u hu hActive
    obtain ⟨q,hq,hLevel⟩ := hSingle A u hu hActive
    exact ⟨q,hq,hLevel,selectedMixed_eq_placement hρ A.val 0 1 p p hp.2 u hActive q hq hLevel⟩
  · intro q hq hpq A r s hr hs u hu hActive
    obtain ⟨v,hv,hLevel⟩ := hProtected q hq hpq A r s hr hs u hu hActive
    have hInterior : s ∈ physicalInterior := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact hp.2
      · exact hq.2
    exact ⟨v,hv,hLevel,selectedMixed_eq_placement hρ A.val 0 1 r s hInterior u hActive v hv hLevel⟩

end SKUpper.Route
