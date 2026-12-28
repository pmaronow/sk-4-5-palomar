module
public import SKUpper.Route.TaggedSingleChildOldFresh
public import SKUpper.Route.TaggedSingleChildPlacement
public import SKUpper.Route.TaggedSingleChildGrouping
public import SKUpper.Route.TaggedMixedChildRetainedCut
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Route.TaggedMixedChildCuts
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedDegrees
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators Classical

namespace SKUpper.Route
open TaggedDisconnectedV3
open private OriginalNamesAt.keep from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private kept_level from SKUpper.Assemblies.III.RouteTiedTaggedDegrees
open private dropStrictFuture from SKUpper.Assemblies.III.TaggedEarlierV3
open private freeMeasure_atomless scalarTransition_at_levels from SKUpper.Assemblies.III.TaggedLaterV3
open private sectionFive_positive_time from SKUpper.Assemblies.III.TaggedDisconnectedV3
open private legal_choice_addr through_child children
  from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private freshExit_old_pairMeet from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

theorem singleFirstOldFresh_keepsCut {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (i : Fin 2) (b : AddressChoice A.val.base.vertices) (hb : legalChoice D A.val.base.skeleton b) :
    let U := A.val.first.oldFresh i b
    let q := U.keep.vertex (singleTaggedVertex A)
    UniqueOriginalCut U.after q ∧ U.after.skeleton.level q = p := by
  intro U q
  obtain ⟨v,_,_,_,_,hM⟩ := A.val.firstGeometry.2.1 i b hb
  have drawn (m : HistoryMark U.after.vertices) (hm : m ∈ newChoiceMark A.val.base.nextMark v b) :
      m.rank ≠ none := by
    cases b with
    | inl r => exact (List.not_mem_nil hm).elim
    | inr iw =>
      obtain ⟨r,w⟩ := iw
      have eq := List.mem_singleton.mp hm
      rw [eq]
      exact Option.some_ne_none _
  have named := (singleTaggedVertex_originalNames A).keep U hM drawn
  have ht : U.after.skeleton.level q = p :=
    (kept_level U.keep (singleTaggedVertex A)).trans (singleTaggedVertex_level A)
  refine ⟨?_,ht⟩
  unfold UniqueOriginalCut
  refine ⟨named.1,?_⟩
  rintro c _ ⟨m,hm,hn⟩
  have hv : m.vertex = c := by simpa only [decide_eq_true_eq] using List.find?_some hm
  exact hv.symm.trans (named.2 m (List.mem_of_find?_eq_some hm) hn)

theorem singleFirstOldFresh_second_eq_withinMove {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior)
    (i j : Fin 2) (hij : i ≠ j) (b : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) :
    let u : A.val.FirstChoice := .oldFresh i b
    let U := u.apply A.val.first
    TaggedEarlierV3.restrictedSecondMoment A.val 0 1 p u =
      withinMoveIntegral (D := D) U.after
        (fun v => taggedSecondFourSpin D (v.apply (A.val.second u)) (U.keep.spin j) U.second p) := by
  intro u U
  let q := U.keep.vertex (singleTaggedVertex A)
  let E := A.val.second u
  let F := fun v : A.val.SecondChoice u => taggedSecondFourSpin D (v.apply E) (U.keep.spin j) U.second p
  obtain ⟨hq,hLevel⟩ := singleFirstOldFresh_keepsCut A i b hb
  have hSet : U.after.skeleton.level q = p := hLevel
  have hInside : U.after.skeleton.level q ∈ physicalInterior := hSet.symm ▸ hp
  rw [taggedSingleOldFresh_eq_fourSpin A i j hij b hb]
  change TaggedEarlierV3.oldAndCurrentIntegral (D := D) U.after F = withinMoveIntegral (D := D) U.after F
  symm
  apply dropStrictFuture U.after (Nat.zero_lt_of_lt U.first.isLt) F
  intro a ha
  exact .of_forall fun w hw hlt => by
    let B := (WithinMove.branch a w).apply E
    have hv := taggedCurrentMoveAtCut_iff E (A.val.secondGeometry u) q hq hInside
      (.branch a w) (show legalWithinMove D U.after (.branch a w) from ⟨ha,hw,hlt⟩)
    have no : ¬atOriginalTag B.after (B.first,B.second) (U.after.skeleton.level q) := fun hh => hv.mp hh
    have noP : ¬atOriginalTag B.after (B.first,B.second) p :=
      fun hh => no (Eq.mpr (congrArg (fun s => atOriginalTag B.after (B.first,B.second) s) hSet) hh)
    unfold F taggedSecondFourSpin
    exact ite_eq_right noP

theorem taggedSingleFirstOldFresh_offCut_zero {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior) (hρ : 0 < D.ρ)
    (hAtom : (freeMeasure D) {p} = 0) (i : Fin 2) (b : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b)
    (hOff : choiceAddress D A.val.base.skeleton b ≠ (singleTaggedVertex A,p)) :
    taggedSingleFirstRead A (.oldFresh i b) = 0 := by
  let u : A.val.FirstChoice := .oldFresh i b
  let U := u.apply A.val.first
  let T := A.val.base.skeleton
  let q := U.keep.vertex (singleTaggedVertex A)
  let j := Fin.rev i
  have hij : i ≠ j := by fin_cases i <;> decide
  change (if atOriginalTag U.after (U.first,U.second) p then
    TaggedEarlierV3.restrictedSecondMoment A.val 0 1 p u else 0) = 0
  by_cases hFirst : atOriginalTag U.after (U.first,U.second) p
  · rw [ite_eq_left hFirst,singleFirstOldFresh_second_eq_withinMove A hp i j hij b hb]
    let E := A.val.second u
    obtain ⟨hq,hLevel⟩ := singleFirstOldFresh_keepsCut A i b hb
    have hSet : U.after.skeleton.level q = p := hLevel
    have hInside : U.after.skeleton.level q ∈ physicalInterior := hSet.symm ▸ hp
    have hFree : (freeMeasure D) {U.after.skeleton.level q} = 0 := hSet.symm ▸ hAtom
    have target := ((singleTaggedFirstOldFresh_iff A hp i j hij b hb).mp hFirst).resolve_left hOff
    obtain ⟨v,hv,hfirst,hfresh,_,_⟩ := A.val.firstGeometry.2.1 i b hb
    let α := choiceAddress D T b
    have hAddr : legalAddress T α := legal_choice_addr hb
    have hMeet := freshExit_old_pairMeet sameOriginalTerminal_of_contraction U α hAddr v hv U.second hfresh j
    have eq : addressMeet T (T.terminal j,1) α = α.2 := by
      change (if T.terminal j = α.1 then min 1 α.2 else _) = α.2
      rw [ite_eq_left target.symm]
      exact min_eq_right (show α.2 ≤ (1 : Level) from α.2.property.2)
    have hChild : T.terminal j ∈ children T (singleTaggedVertex A) := by
      change T.terminal j ∈ taggedVertexChildren T (singleTaggedVertex A)
      rw [(singleTaggedVertex_children A hp).2]
      have choices : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
      rcases choices j with he | he
      · exact Finset.mem_insert.mpr (Or.inl (congrArg T.terminal he))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg T.terminal he)))
    have hAnc : onAncestry T (T.terminal j) α.1 := by
      rw [target]
      exact Subdivision.ancestry_refl T _
    have hGt := (through_child T hAddr hChild hAnc).2
    have hGreater : p < pairMeet U.after.original (U.keep.spin j,U.second) := by
      rw [hMeet,eq]
      have ht : T.level (singleTaggedVertex A) = p := singleTaggedVertex_level A
      exact ht.symm.trans_lt hGt
    have hDistinct : U.keep.spin j ≠ U.second := hfresh.1 j
    have hInactive : ¬atOriginalTag U.after (U.keep.spin j,U.second) (U.after.skeleton.level q) :=
      fun h => hGreater.ne (h.1.trans hSet).symm
    have hZero := taggedFourthMoment_eq_zero_of_inactiveRetainedPair hρ E (A.val.secondGeometry u)
      (U.keep.spin j) U.second hDistinct q hq hInside hFree hInactive
    exact (congrArg (fun s => withinMoveIntegral (D := D) U.after (fun v =>
      taggedSecondFourSpin D (v.apply E) (U.keep.spin j) U.second s)) hSet).symm.trans hZero
  · exact ite_eq_right hFirst

def SingleTaggedFirstOldFreshAtCutV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ (A : singleForkAppendsChoice D p) (i : Fin 2),
        let a := varianceMap D p
        let v := deriv (scalarColumnGradient D a)
        taggedSingleFirstRead A (.oldFresh i (.inl (singleTaggedVertex A))) =
          2 * scalarColumnTransition D 0 a (fun x => v x ^ 2) 0

theorem singleTaggedOldFreshRows_of_cut
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (hCut : SingleTaggedFirstOldFreshAtCutV1Statement) : SingleTaggedOldFreshRowsV1Statement := by
  intro D K tag htag dom p hp A
  let a := varianceMap D p
  let v := deriv (scalarColumnGradient D a)
  let c := cdf D p
  let K₀ := scalarColumnTransition D 0 a (fun x => v x ^ 2) 0
  let ν := addressRankMeasure D A.val.base.skeleton
  have hρ := sectionFive_positive_time dom
  have hA := freeMeasure_atomless source htag dom p
  have atom := (source.2.2.2 D K tag ⟨dom.1,dom.2.1,dom⟩ htag).1 p
  have hLegal : ∀ᵐ b ∂ν, legalChoice D A.val.base.skeleton b :=
    (addressRankMeasureLaw D A.val.base.vertices 2 A.val.base.skeleton (by decide)).2.1
  have heq (i : Fin 2) : (∫ b, taggedSingleFirstRead A (.oldFresh i b) ∂ν) = c * (2 * K₀) := by
    let F := fun b => taggedSingleFirstRead A (.oldFresh i b)
    have h : F =ᵐ[ν] fun b => if choiceAddress D A.val.base.skeleton b = (singleTaggedVertex A,p)
        then F b else 0 := hLegal.mono fun b hb => by
      change F b = if choiceAddress D A.val.base.skeleton b = (singleTaggedVertex A,p) then F b else 0
      by_cases e : choiceAddress D A.val.base.skeleton b = (singleTaggedVertex A,p)
      · exact (ite_eq_left e).symm
      · rw [ite_eq_right e]
        exact taggedSingleFirstOldFresh_offCut_zero A hp.2 hρ hA i b hb e
    rw [integral_congr_ae h,singleTaggedCut_rankIntegral A hp.2 atom]
    congr 1
    exact hCut D K tag htag dom p hp A i
  rw [show (∑ i : Fin 2, ∫ b, taggedSingleFirstRead A (.oldFresh i b) ∂ν) = ∑ _ : Fin 2, c * (2 * K₀)
    from Finset.sum_congr rfl (fun i _ => heq i),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hT (F : ℝ → ℝ) : scalarColumnTransition D 0 a F 0 =
      ∫ w, F (parisiPhysicalRestartEndpoint (Real.sqrt (scalarSpeed D)) (imageProfile D)
        (0 : Level) a a.property.1 (0,w)) ∂Paper.canonicalWienerMeasure := by
    change scalarColumnTransition D ((0 : Level) : ℝ) a F 0 = _
    rw [scalarTransition_at_levels D (0 : Level) a a.property.1]
    rfl
  change 2 * (c * (2 * K₀)) = scalarColumnTransition D 0 a (fun x => 4 * c * v x ^ 2) 0
  calc
    _ = (4 * c) * K₀ := by ring
    _ = _ := by
      rw [hT,integral_const_mul]
      exact congrArg ((4*c) * ·) (hT _)

end SKUpper.Route
