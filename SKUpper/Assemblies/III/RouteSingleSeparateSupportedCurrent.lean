module
public import SKUpper.Assemblies.III.RouteCurrentNonterminalSupport
public import SKUpper.Route.Marked.SingleSeparateCurrentCut

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route
open TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false

theorem singleForkRestrictedSecondMoment_eq_supportedCurrentTransition {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior)
    (u : A.val.FirstChoice) (hu : currentMoveLegal (D := D) A.val.base u)
    (atom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ (1 : Level)) :
    let U := u.apply A.val.first
    let H := U.after
    let q := U.keep.vertex (singleTaggedVertex A)
    Function.Injective H.skeleton.terminal →
    ∀ (m : ℝ → ℝ) (e : Fin (H.vertices+1) → ℝ → ℝ)
      (old : ℝ → Fin (H.vertices+1) → Fin U.arity → ℝ)
      (rank : ℝ → Fin (H.vertices+1) → AddressChoice H.vertices → ℝ),
    (∀ x i, i ∈ taggedVertexChildren H.skeleton q → ∀ a,
      ¬onAncestry H.skeleton i (H.skeleton.terminal a) → old x i a = 0) →
    (∀ x i, i ∈ taggedVertexChildren H.skeleton q → ∀ a,
      ¬onAncestry H.skeleton i (choiceAddress D H.skeleton a).1 → rank x i a = 0) →
    let F := fun v x =>
      singleSeparateCurrentRead (D := D) H q (fun i => e i x) (m x) (old x) (rank x) v
    (∀ v, currentMoveLegal (D := D) H v → CurrentRankBelowTerminal (D := D) H v →
      taggedCurrentMoveAtCut (D := D) H q v →
      scalarPairMoment D (A.val.summand u v) 0 1 {0,1,2} =
        scalarColumnTransition D 0 (varianceMap D p) (F v) 0) →
    restrictedSecondMoment A.val 0 1 p u =
      oldAndCurrentIntegral (D := D) H (fun v => scalarColumnTransition D 0 (varianceMap D p) (F v) 0) := by
  intro U H q distinct m e old rank hOld hRank F hPhysical
  rw [singleForkRestrictedSecondMoment_eq_current_cut A hp u hu]
  apply oldAndCurrentIntegral_congr_belowTerminal H (Nat.zero_lt_of_lt U.first.isLt) distinct atom
  intro v hv support
  by_cases pay : taggedCurrentMoveAtCut (D := D) H q v
  · rw [ite_eq_left pay]
    exact hPhysical v hv support pay
  · rw [ite_eq_right pay]
    have zero : F v = fun _ => 0 := funext fun x =>
      singleSeparateCurrentRead_zero_off_cut H q (fun i => e i x) (m x) (old x) (rank x)
        (hOld x) (hRank x) v hv pay
    rw [zero]
    simp [scalarColumnTransition,QuantitativeFollowup.scalarTransitionExpectation]

end SKUpper.Route
