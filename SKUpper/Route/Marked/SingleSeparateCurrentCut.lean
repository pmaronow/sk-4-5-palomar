module
public import SKUpper.Route.Marked.SingleSeparateCurrentGrouping
public import SKUpper.Route.TaggedSingleChildCurrentProduct
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Route.TaggedMixedChildCuts
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SKUpper.Route

open TaggedEarlierV3
open private taggedCutPairs_mem taggedInCutPart_unique taggedCutPartSet_some
  from SKUpper.Route.TaggedMixedChildPlacement
open private oldAndCurrentIntegral_congr from SKUpper.Assemblies.III.TaggedEarlierV3
open private legal_choice_addr from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

set_option backward.isDefEq.respectTransparency false

theorem currentChildBilinear_at_cut_pair {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (e : Fin (v+1) → ℝ) (m : ℝ) (f g : Option (Fin (v+1)) → ℝ)
    (a b : TreeAddress v) (p : Option (Fin (v+1)) × Option (Fin (v+1)))
    (hp : p ∈ taggedCutPairs T q) (ha : taggedInCutPart T q p.1 a) (hb : taggedInCutPart T q p.2 b)
    (left : ∀ i ∈ taggedCutPartSet T q, ¬taggedInCutPart T q i a → f i = 0)
    (right : ∀ i ∈ taggedCutPartSet T q, ¬taggedInCutPart T q i b → g i = 0) :
    currentChildBilinear T q e m f g =
      currentChildWeight (taggedVertexChildren T q) e m p.1 p.2 * f p.1 * g p.2 := by
  unfold currentChildBilinear
  apply Finset.sum_eq_single_of_mem p hp
  intro r hr hne
  obtain ⟨pl,pr,_⟩ := (taggedCutPairs_mem T q p).1 hp
  obtain ⟨rl,rr,_⟩ := (taggedCutPairs_mem T q r).1 hr
  by_cases hrLeft : taggedInCutPart T q r.1 a
  · have hn : ¬taggedInCutPart T q r.2 b := by
      intro hrRight
      exact hne (Prod.ext (taggedInCutPart_unique T q rl pl hrLeft ha)
        (taggedInCutPart_unique T q rr pr hrRight hb))
    rw [right _ rr hn,mul_zero]
  · rw [left _ rl hrLeft,mul_zero,zero_mul]

private theorem currentChildBilinear_zero_off_cut {v k : ℕ} (T : MarkedSkeleton v k)
    (q : Fin (v+1)) (e : Fin (v+1) → ℝ) (m : ℝ) (f g : Option (Fin (v+1)) → ℝ)
    (a b : TreeAddress v) (ha : legalAddress T a) (hb : legalAddress T b)
    (left : ∀ i ∈ taggedCutPartSet T q, ¬taggedInCutPart T q i a → f i = 0)
    (right : ∀ i ∈ taggedCutPartSet T q, ¬taggedInCutPart T q i b → g i = 0)
    (off : ¬taggedAddressCut T q a b) : currentChildBilinear T q e m f g = 0 := by
  unfold currentChildBilinear
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨pl,pr,_⟩ := (taggedCutPairs_mem T q p).1 hp
  by_cases hl : taggedInCutPart T q p.1 a
  · have hn : ¬taggedInCutPart T q p.2 b := fun hr =>
      off ((taggedAddressCut_iff_cutPair T q a b ha hb).2 ⟨p,hp,hl,hr⟩)
    rw [right p.2 pr hn,mul_zero]
  · rw [left p.1 pl hl,mul_zero,zero_mul]

theorem singleSeparateCurrentRead_zero_off_cut {D : Trial} {k : ℕ} (H : HistoryTree k)
    (q : Fin (H.vertices+1)) (e : Fin (H.vertices+1) → ℝ) (m : ℝ)
    (old : Fin (H.vertices+1) → Fin k → ℝ)
    (rank : Fin (H.vertices+1) → AddressChoice H.vertices → ℝ)
    (hOld : ∀ i ∈ taggedVertexChildren H.skeleton q, ∀ a,
      ¬onAncestry H.skeleton i (H.skeleton.terminal a) → old i a = 0)
    (hRank : ∀ i ∈ taggedVertexChildren H.skeleton q, ∀ a,
      ¬onAncestry H.skeleton i (choiceAddress D H.skeleton a).1 → rank i a = 0)
    (u : WithinMove H.vertices k) (hu : currentMoveLegal (D := D) H u)
    (off : ¬taggedCurrentMoveAtCut (D := D) H q u) :
    singleSeparateCurrentRead (D := D) H q e m old rank u = 0 := by
  let T := H.skeleton
  have O (l : Fin k) : legalAddress T (T.terminal l,1) := Or.inl (T.ends l).symm
  have hO (l : Fin k) : ∀ i ∈ taggedCutPartSet T q,
      ¬taggedInCutPart T q i (T.terminal l,1) → currentOldEnds old l i = 0 := by
    intro i hi off
    cases i with
    | none => rfl
    | some i => exact hOld i ((taggedCutPartSet_some T q i).1 hi) l off
  have hN (a : AddressChoice H.vertices) : ∀ i ∈ taggedCutPartSet T q,
      ¬taggedInCutPart T q i (choiceAddress D T a) → currentRankEnds (D := D) T q rank a i = 0 := by
    intro i hi off
    cases i with
    | none =>
      change ¬choiceAddress D T a = (q,T.level q) at off
      exact ite_eq_right off
    | some i => exact hRank i ((taggedCutPartSet_some T q i).1 hi) a off
  cases u with
  | oldPair l r _ =>
    exact currentChildBilinear_zero_off_cut T q e m _ _ _ _ (O l) (O r) (hO l) (hO r) off
  | oldFresh l b =>
    exact currentChildBilinear_zero_off_cut T q e m _ _ _ _ (O l) (legal_choice_addr hu) (hO l) (hN b) off
  | separate a b =>
    exact currentChildBilinear_zero_off_cut T q e m _ _ _ _ (legal_choice_addr hu.1) (legal_choice_addr hu.2)
      (hN a) (hN b) off
  | same a => exact ite_eq_right off
  | branch _ _ => rfl

theorem singleForkRestrictedSecondMoment_eq_current_cut {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior)
    (u : A.val.FirstChoice) (hu : currentMoveLegal (D := D) A.val.base u) :
    let U := u.apply A.val.first
    let q := U.keep.vertex (singleTaggedVertex A)
    restrictedSecondMoment A.val 0 1 p u =
      oldAndCurrentIntegral (D := D) U.after (fun v =>
        if taggedCurrentMoveAtCut (D := D) U.after q v then
          scalarPairMoment D (A.val.summand u v) 0 1 {0,1,2} else 0) := by
  intro U q
  have hc : UniqueOriginalCut U.after q ∧ U.after.skeleton.level q = p :=
    singleForkCurrent_keepsUniqueCut A u hu
  unfold restrictedSecondMoment
  apply oldAndCurrentIntegral_congr U.after (Nat.zero_lt_of_lt U.first.isLt)
  intro v hv
  have legal : TaggedDisconnectedV3.legalWithinMove D U.after v := by
    cases v <;> first | exact hv | exact (show False from hv).elim
  have hm := taggedCurrentMoveAtCut_iff (A.val.second u) (A.val.secondGeometry u) q hc.1
    (hc.2.symm ▸ hp) v legal
  change atOriginalTag (A.val.summand u v).history (A.val.summand u v).second
    (U.after.skeleton.level q) ↔ taggedCurrentMoveAtCut (D := D) U.after q v at hm
  rw [hc.2] at hm
  exact if_congr hm rfl rfl

theorem singleForkRestrictedSecondMoment_eq_current_transition {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior)
    (u : A.val.FirstChoice) (hu : currentMoveLegal (D := D) A.val.base u) :
    let U := u.apply A.val.first
    let H := U.after
    let q := U.keep.vertex (singleTaggedVertex A)
    ∀ (m : ℝ → ℝ) (e : Fin (H.vertices+1) → ℝ → ℝ)
      (old : ℝ → Fin (H.vertices+1) → Fin U.arity → ℝ)
      (rank : ℝ → Fin (H.vertices+1) → AddressChoice H.vertices → ℝ),
    (∀ x i, i ∈ taggedVertexChildren H.skeleton q → ∀ a,
      ¬onAncestry H.skeleton i (H.skeleton.terminal a) → old x i a = 0) →
    (∀ x i, i ∈ taggedVertexChildren H.skeleton q → ∀ a,
      ¬onAncestry H.skeleton i (choiceAddress D H.skeleton a).1 → rank x i a = 0) →
    let F := fun v x =>
      singleSeparateCurrentRead (D := D) H q (fun i => e i x) (m x) (old x) (rank x) v
    (∀ v, currentMoveLegal (D := D) H v → taggedCurrentMoveAtCut (D := D) H q v →
      scalarPairMoment D (A.val.summand u v) 0 1 {0,1,2} =
        scalarColumnTransition D 0 (varianceMap D p) (F v) 0) →
    restrictedSecondMoment A.val 0 1 p u =
      oldAndCurrentIntegral (D := D) H (fun v => scalarColumnTransition D 0 (varianceMap D p) (F v) 0) := by
  intro U H q m e old rank hOld hRank F hPhysical
  rw [singleForkRestrictedSecondMoment_eq_current_cut A hp u hu]
  apply oldAndCurrentIntegral_congr H (Nat.zero_lt_of_lt U.first.isLt)
  intro v hv
  by_cases pay : taggedCurrentMoveAtCut (D := D) H q v
  · rw [ite_eq_left pay]
    exact hPhysical v hv pay
  · rw [ite_eq_right pay]
    have zero : F v = fun _ => 0 := funext fun x =>
      singleSeparateCurrentRead_zero_off_cut H q (fun i => e i x) (m x) (old x) (rank x)
        (hOld x) (hRank x) v hv pay
    rw [zero]
    simp [scalarColumnTransition,QuantitativeFollowup.scalarTransitionExpectation]

end SKUpper.Route
