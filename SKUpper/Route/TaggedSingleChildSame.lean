module
public import SKUpper.Route.TaggedSingleChildGrouping
public import SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedMixedChildRank
public import SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.TaggedEarlierV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativeFollowup
open scoped BigOperators Classical

namespace SKUpper.Route
open private singleFork_namedMark scalarTransition_at_levels from SKUpper.Assemblies.III.TaggedLaterV3
open private commonPointGeometry ancestryParent ancestryLevel_le ancestor_eq_of_level_eq
  terminalMeets_of_contraction from SKUpper.Assemblies.III.TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

def singleTaggedVertex {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    Fin (A.val.base.vertices+1) := A.val.base.testedVertex (0,1)

private theorem singleTaggedVertex_path {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    commonFieldPath A.val.base.original.tree (A.val.base.original.labels 0) (A.val.base.original.labels 1) =
      [.advance] := by
  let F (G : OriginalTree 2) := commonFieldPath G.tree (G.labels 0) (G.labels 1)
  change F A.val.base.original = _
  rw [A.property.1.2]; rfl

private theorem singleTaggedVertex_level {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    A.val.base.skeleton.level (singleTaggedVertex A) = p := by
  obtain ⟨h,_,_,_⟩ := commonPointGeometry A.val.base.contraction 0 1
  change A.val.base.skeleton.level (singleTaggedVertex A) = pairMeet A.val.base.original (0,1) at h
  rw [h,A.property.1.2]; rfl

private theorem singleTaggedVertex_originalNames {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    OriginalNamesAt A.val.base (singleTaggedVertex A) := by
  let H := A.val.base
  obtain ⟨_,⟨M,hM,_,hRank,hPoint⟩,_⟩ := A.property
  obtain ⟨J,_,_,_,unique⟩ := singleFork_namedMark A
  have hu (L : HistoryMark H.vertices) (hL : L ∈ H.marks) : L = M :=
    (unique L hL).trans (unique M hM).symm
  have hvertex : singleTaggedVertex A = M.vertex := by
    unfold singleTaggedVertex HistoryTree.testedVertex
    rw [singleTaggedVertex_path A,hPoint]
  rw [hvertex]
  constructor
  · cases hfind : H.marks.find? (fun m => decide (m.vertex = M.vertex)) with
    | none =>
      have hh := List.find?_eq_none.mp hfind M hM
      simp at hh
    | some L => exact ⟨L,rfl,hu L (List.mem_of_find?_eq_some hfind) ▸ hRank⟩
  · intro L hL _
    exact congrArg HistoryMark.vertex (hu L hL)

theorem singleTaggedVertex_children {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) :
    let T := A.val.base.skeleton
    T.terminal 0 ≠ T.terminal 1 ∧
      taggedVertexChildren T (singleTaggedVertex A) = {T.terminal 0,T.terminal 1} := by
  dsimp only
  let H := A.val.base
  let T := H.skeleton
  let t := singleTaggedVertex A
  have ht : T.level t = p := singleTaggedVertex_level A
  have hp0 : (0 : Level) < p := hp.1
  have hp1 : p < (1 : Level) := hp.2
  have hG := A.property.1.2
  have hPair : pairMeet H.original (0,1) = p := by simp only [H,hG]; rfl
  obtain ⟨_,ha,hb,_⟩ := commonPointGeometry H.contraction 0 1
  have han (i : Fin 2) : onAncestry T t (T.terminal i) := by
    fin_cases i <;> assumption
  have hlevels (i : Fin (H.vertices+1)) : T.level i = 0 ∨ T.level i = p ∨ T.level i = 1 := by
    obtain ⟨path,d,hd,hpoint⟩ := H.contraction.onto i
    have h := (H.contraction.location path d hd).2
    rw [hpoint] at h
    change T.level i = A.val.base.original.level d at h
    rw [hG] at h
    cases d with
    | zero => exact Or.inr (Or.inr h)
    | succ d =>
      cases d with
      | zero => exact Or.inr (Or.inl h)
      | succ d => exact Or.inl h
  have hterm (i : Fin 2) : T.terminal i ≠ 0 := by
    intro h
    have e := (T.ends i).symm.trans (congrArg T.level h)
    rw [T.rootLevel] at e
    exact zero_ne_one e.symm
  have hchildren (i : Fin 2) : T.parent (T.terminal i) = t := by
    have hd : t ≠ T.terminal i := fun e =>
      hp1.ne (ht.symm.trans ((congrArg T.level e).trans (T.ends i)))
    have hanc := ancestryParent (han i) hd
    have hl := ancestryLevel_le hanc
    have hu := (T.parentEarlier _ (hterm i)).2
    rw [ht] at hl
    rw [T.ends] at hu
    have hej := (hlevels (T.parent (T.terminal i))).resolve_left (fun e => hp0.not_ge (e ▸ hl))
    exact ancestor_eq_of_level_eq ⟨0,Nat.zero_le _,rfl⟩ hanc ((hej.resolve_right hu.ne).trans ht.symm)
  have hne : T.terminal 0 ≠ T.terminal 1 := by
    intro e
    have h := terminalMeets_of_contraction _ _ _ _ ⟨H.contraction⟩ (0 : Fin 2) 1
    change pairMeet H.original (0,1) = addressMeet T (T.terminal 0,1) (T.terminal 1,1) at h
    rw [hPair,e] at h
    exact hp1.ne (by simpa [addressMeet] using h)
  have childSet : Finset.univ.filter (fun i => i ≠ 0 ∧ T.parent i = t) = {T.terminal 0,T.terminal 1} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hi,hparent⟩
      have hlt := (T.parentEarlier i hi).2
      rw [hparent,ht] at hlt
      obtain ⟨a,e⟩ := T.occupied i
        ((hlevels i).resolve_left (fun h => hp0.not_gt (h ▸ hlt)) |>.resolve_left
          (fun h => (lt_irrefl p) (h ▸ hlt)))
      fin_cases a
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    · rintro (rfl | rfl)
      · exact ⟨hterm 0,hchildren 0⟩
      · exact ⟨hterm 1,hchildren 1⟩
  exact ⟨hne,childSet⟩

theorem singleTaggedVertex_degree {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) : outgoingCount A.val.base.skeleton (singleTaggedVertex A) = 2 := by
  let T := A.val.base.skeleton
  let t := singleTaggedVertex A
  have ht : T.level t = p := singleTaggedVertex_level A
  obtain ⟨hne,childSet⟩ := singleTaggedVertex_children A hp
  have noSpin : Finset.univ.filter (fun i => T.terminal i = t) = ∅ := by
    apply Finset.filter_false_of_mem
    intro i _ h
    have hp1 : p < (1 : Level) := hp.2
    exact hp1.ne (ht.symm.trans ((congrArg T.level h).symm.trans (T.ends i)))
  change (taggedVertexChildren T t).card + (Finset.univ.filter (fun i => T.terminal i = t)).card = 2
  rw [childSet,noSpin]
  simp [hne]

theorem taggedSingleFirstSame_eq_structural {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p) :
    (∫ a, cdf D (choiceAddress D A.val.base.skeleton a).2 * taggedSingleFirstRead A (.same a)
      ∂addressRankMeasure D A.val.base.skeleton) =
      cdf D p ^ 2 * TaggedEarlierV3.restrictedSecondMoment A.val 0 1 p (.same (.inl (singleTaggedVertex A))) := by
  have h := taggedSameIntegral_eq_structuralAtom (by decide : 0 < 2) A.val.firstGeometry
    (singleTaggedVertex_originalNames A) (singleTaggedVertex_level A) hatom
    (fun a => TaggedEarlierV3.restrictedSecondMoment A.val 0 1 p (.same a))
  rw [singleTaggedVertex_degree A hp] at h
  norm_num at h
  simpa [taggedSingleFirstRead,WithinMove.apply] using h

def SingleTaggedSameUpdatedV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : singleForkAppendsChoice D p,
        TaggedEarlierV3.restrictedSecondMoment A.val 0 1 p (.same (.inl (singleTaggedVertex A))) =
          scalarColumnTransition D 0 (varianceMap D p) (fun x =>
            12 * deriv (scalarColumnGradient D (varianceMap D p)) x ^ 2 *
              scalarColumnGradient D (varianceMap D p) x ^ 2) 0

theorem singleTaggedSameRows_of_updated (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (jet : SingleTaggedSameUpdatedV1Statement) : SingleTaggedSameRowsV1Statement := by
  intro D K tag htag dom p hp A
  rw [taggedSingleFirstSame_eq_structural A hp.2 ((source.2.2.2 D K tag ⟨dom.1,dom.2.1,dom⟩ htag).1 p),
    jet D K tag htag dom p hp A]
  have h : singleSameTrace D p = fun x => cdf D p ^ 2 *
      (12 * deriv (scalarColumnGradient D (varianceMap D p)) x ^ 2 *
        scalarColumnGradient D (varianceMap D p) x ^ 2) := by
    funext x
    simp [singleSameTrace]
    ring
  rw [h]
  change cdf D p ^ 2 * scalarColumnTransition D ((0 : Level) : ℝ) (varianceMap D p) _ 0 =
    scalarColumnTransition D ((0 : Level) : ℝ) (varianceMap D p) _ 0
  simp only [scalarTransition_at_levels D (0 : Level) (varianceMap D p) (varianceMap D p).property.1,
    scalarTransitionExpectation,integral_const_mul]

end SKUpper.Route
