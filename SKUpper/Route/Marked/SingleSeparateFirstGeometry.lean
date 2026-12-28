module
public import SKUpper.Route.Marked.SingleFirstSeparateLayout
public import SKUpper.Route.TaggedSingleChildFirstSeparateContacts
public import SKUpper.Route.TaggedSingleChildFirstSeparateGeometry
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route

open private singleTaggedVertex_level from SKUpper.Route.TaggedSingleChildSame
open private terminalMeets_of_contraction atOriginalTag_iff from SKUpper.Assemblies.III.TaggedEarlierV3
open private legal_choice_addr children child_unique anc_child through_child meet_gt located_ancestry
  from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

structure SingleSeparateArmRoster {v k : ℕ} (T : MarkedSkeleton v k)
    (q : Fin (v+1)) (old fresh : Fin k) (r : Level) where
  oldChild : Fin (v+1)
  freshChild : Fin (v+1)
  old_mem : oldChild ∈ taggedVertexChildren T q
  fresh_mem : freshChild ∈ taggedVertexChildren T q
  old_descends : onAncestry T oldChild (T.terminal old)
  fresh_descends : onAncestry T freshChild (T.terminal fresh)
  atCut : r = T.level q → oldChild ≠ freshChild
  strict : r ≠ T.level q → oldChild = freshChild ∧ T.level oldChild = r ∧
    TiedFourTwoLeafChild T q oldChild old fresh

private theorem originalSingle_terminal_mem {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (i : Fin 2) :
    A.val.base.skeleton.terminal i ∈ taggedVertexChildren A.val.base.skeleton (singleTaggedVertex A) := by
  rw [(singleTaggedVertex_children A hp).2]
  fin_cases i <;> simp

private theorem firstSeparate_namedSides {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (b c : AddressChoice A.val.base.vertices)
    (paid : (singleForkFirstLocation A b).pays (singleForkFirstLocation A c)) :
    let T := A.val.base.skeleton
    let q := singleTaggedVertex A
    let a := choiceAddress D T b
    let d := choiceAddress D T c
    ∃ i j : Fin 2, i ≠ j ∧ (a = (q,p) ∨ a.1 = T.terminal i) ∧
      (d = (q,p) ∨ d.1 = T.terminal j) := by
  intro T q a d
  obtain ⟨bC,bL,bR⟩ := singleForkFirstLocation_spec A hp b
  obtain ⟨cC,cL,cR⟩ := singleForkFirstLocation_spec A hp c
  rcases paid with ⟨hB,hC,hL,hR⟩
  rcases hB with rB | rB | rB <;> rcases hC with rC | rC | rC
  · exact ⟨0,1,by decide,Or.inl (bC.mp rB),Or.inl (cC.mp rC)⟩
  · exact ⟨1,0,by decide,Or.inl (bC.mp rB),Or.inr (cL.mp rC)⟩
  · exact ⟨0,1,by decide,Or.inl (bC.mp rB),Or.inr (cR.mp rC)⟩
  · exact ⟨0,1,by decide,Or.inr (bL.mp rB),Or.inl (cC.mp rC)⟩
  · exact (hL ⟨rB,rC⟩).elim
  · exact ⟨0,1,by decide,Or.inr (bL.mp rB),Or.inr (cR.mp rC)⟩
  · exact ⟨1,0,by decide,Or.inr (bR.mp rB),Or.inl (cC.mp rC)⟩
  · exact ⟨1,0,by decide,Or.inr (bR.mp rB),Or.inr (cL.mp rC)⟩
  · exact (hR ⟨rB,rC⟩).elim

private def separateArmRoster_of_children {k : ℕ} (H : HistoryTree k)
    (q : Fin (H.vertices+1)) (j l : Fin k) (r : Level)
    (O : Fin k → {i // i ∈ taggedVertexChildren H.skeleton q})
    (desc : ∀ i, onAncestry H.skeleton (O i).1 (H.skeleton.terminal i))
    (cut : r = H.skeleton.level q → (O j).1 ≠ (O l).1)
    (late : r ≠ H.skeleton.level q → ∃ z, H.skeleton.level z = r ∧
      TiedFourTwoLeafChild H.skeleton q z j l) :
    SingleSeparateArmRoster H.skeleton q j l r := by
  let T := H.skeleton
  refine ⟨(O j).val,(O l).val,(O j).property,(O l).property,desc j,desc l,cut,?_⟩
  intro hr
  obtain ⟨z,hz,h⟩ := late hr
  have zChild : z ∈ children T q := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,h.split_nonroot,h.split_parent⟩
  have hL : onAncestry T z (T.terminal j) := h.left_parent ▸ Subdivision.ancestry_parent T (T.terminal j)
  have hR : onAncestry T z (T.terminal l) := h.right_parent ▸ Subdivision.ancestry_parent T (T.terminal l)
  have eL := child_unique T (O j).property zChild (desc j) hL
  have eR := child_unique T (O l).property zChild (desc l) hR
  exact ⟨eL.trans eR.symm,eL.symm ▸ hz,eL.symm ▸ h⟩

private theorem separateChildren_ne_of_meet {k : ℕ} (H : HistoryTree k)
    (q : Fin (H.vertices+1)) {i j : Fin k} {a b : Fin (H.vertices+1)}
    (ha : a ∈ taggedVertexChildren H.skeleton q)
    (hi : onAncestry H.skeleton a (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton b (H.skeleton.terminal j))
    (meet : pairMeet H.original (i,j) = H.skeleton.level q) : a ≠ b := by
  intro same
  let T := H.skeleton
  have li : legalAddress T (T.terminal i,1) := Or.inl (T.ends i).symm
  have lj : legalAddress T (T.terminal j,1) := Or.inl (T.ends j).symm
  have hJoin : onAncestry T a (T.terminal j) := same.symm ▸ hj
  have gt := (meet_gt T q li lj (through_child T li ha hi).1 (through_child T lj ha hJoin).1).2
    ⟨a,ha,hi,hJoin⟩
  have hm := terminalMeets_of_contraction _ _ _ _ ⟨H.contraction⟩ i j
  change pairMeet H.original (i,j) = addressMeet T (T.terminal i,1) (T.terminal j,1) at hm
  rw [← hm,meet] at gt
  exact (lt_irrefl _) gt

theorem singleSeparateFirstArms {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (b c : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) (hc : legalChoice D A.val.base.skeleton c)
    (bt : (choiceAddress D A.val.base.skeleton b).2 < (1 : Level))
    (ct : (choiceAddress D A.val.base.skeleton c).2 < (1 : Level))
    (paid : (singleForkFirstLocation A b).pays (singleForkFirstLocation A c)) :
    let U := A.val.first.separate b c
    let T := U.after.skeleton
    let q := U.keep.vertex (singleTaggedVertex A)
    let rb := (choiceAddress D A.val.base.skeleton b).2
    let rc := (choiceAddress D A.val.base.skeleton c).2
    T.level q = p ∧
    ((rb = p) ↔ singleForkFirstLocation A b = .cut) ∧
    ((rc = p) ↔ singleForkFirstLocation A c = .cut) ∧
    ∃ (i j : Fin 2) (_ : i ≠ j)
      (L : SingleSeparateArmRoster T q (U.keep.spin i) U.first rb)
      (R : SingleSeparateArmRoster T q (U.keep.spin j) U.second rc),
      L.oldChild ≠ R.oldChild ∧ L.oldChild ≠ R.freshChild ∧
      L.freshChild ≠ R.oldChild ∧ L.freshChild ≠ R.freshChild := by
  intro U T q rb rc
  let S := A.val.base.skeleton
  let t := singleTaggedVertex A
  let α := choiceAddress D S b
  let γ := choiceAddress D S c
  obtain ⟨i,j,ne,hB,hC⟩ := firstSeparate_namedSides A hp b c paid
  have lev : S.level t = p := singleTaggedVertex_level A
  have qLoc : Located U (t,S.level t) q := U.keep.keep_vertex t
  have qLevel : T.level q = p := by
    have h := U.keep.same_time (t,S.level t) (Or.inl rfl)
    rw [show U.keep.point (t,S.level t) = (q,T.level q) from qLoc] at h
    exact h.trans lev
  have par (l : Fin 2) : S.parent (S.terminal l) = t :=
    (Finset.mem_filter.mp (originalSingle_terminal_mem A hp l)).2.2
  have late (a : TreeAddress A.val.base.vertices) (ha : legalAddress S a) (l : Fin 2)
      (on : a.1 = S.terminal l) (top : a.2 < 1) : p < a.2 := by
    rcases ha with h | ⟨h,_⟩
    · exact (top.ne (h.trans (on ▸ S.ends l))).elim
    · rwa [on, par, lev] at h
  have cutIff (d : AddressChoice A.val.base.vertices) (hd : legalChoice D S d)
      (top : (choiceAddress D S d).2 < 1) (l : Fin 2)
      (hd' : choiceAddress D S d = (t,p) ∨ (choiceAddress D S d).1 = S.terminal l) :
      ((choiceAddress D S d).2 = p ↔ singleForkFirstLocation A d = .cut) := by
    have spec := (singleForkFirstLocation_spec A hp d).1
    exact ⟨fun h => spec.mpr (hd'.resolve_right (fun on => (late _ (legal_choice_addr hd) l on top).ne h.symm)),
      fun h => congrArg Prod.snd (spec.mp h)⟩
  have aLegal : legalAddress S α := legal_choice_addr hb
  have gLegal : legalAddress S γ := legal_choice_addr hc
  obtain ⟨z,w,hz,hw,hf,hg,_,_,_⟩ := A.val.firstGeometry.2.2.1 b c hb hc
  have oldTipLoc (l : Fin 2) : Located U (S.terminal l,1) (T.terminal (U.keep.spin l)) := by
    rw [← S.ends l]
    exact (U.keep.keep_vertex (S.terminal l)).trans
      (congrArg (fun r => (r,T.level r)) (U.keep.terminals l))
  have oldReach (l : Fin 2) : onAncestry T q (T.terminal (U.keep.spin l)) := by
    have a := Subdivision.ancestry_parent S (S.terminal l)
    rw [par l] at a
    exact (located_ancestry U (Or.inl (S.ends l).symm) (oldTipLoc l) t).2
      ⟨a,(S.level t).property.2⟩
  have placed (a : TreeAddress A.val.base.vertices) (ha : legalAddress S a) (l : Fin 2)
      (on : a = (t,p) ∨ a.1 = S.terminal l) (atZ : Fin (U.after.vertices+1))
      (loc : Located U a atZ) (top : a.2 < 1) (f : Fin U.arity) (exit : FreshExit U atZ f) :
      onAncestry T q (T.terminal f) := by
    have above : onAncestry S t a.1 ∧ S.level t ≤ a.2 := by
      rcases on with he | ha'
      · rw [he,lev]
        exact ⟨Subdivision.ancestry_refl S _,le_rfl⟩
      · have h := Subdivision.ancestry_parent S (S.terminal l)
        rw [par l] at h
        exact ⟨ha'.symm ▸ h,lev.symm ▸ (late a ha l ha' top).le⟩
    have base := (located_ancestry U ha loc t).2 above
    have desc : onAncestry T atZ (T.terminal f) := by
      have h := exit.2
      split at h
      · exact h ▸ Subdivision.ancestry_refl T _
      · exact h.2.1 ▸ Subdivision.ancestry_parent T (T.terminal f)
    exact Subdivision.ancestry_trans T base desc
  have reach (l : Fin U.arity) : onAncestry T q (T.terminal l) := by
    rcases U.exhaustive l with ⟨i,rfl⟩ | rfl | rfl
    · exact oldReach i
    · exact placed α aLegal i hB z hz bt U.first hf
    · exact placed γ gLegal j hC w hw ct U.second hg
  have ex (l : Fin U.arity) : ∃ d ∈ taggedVertexChildren T q, onAncestry T d (T.terminal l) :=
    anc_child T (reach l) (fun eq => (show p < (1 : Level) from hp.2).ne (qLevel.symm.trans ((congrArg T.level eq).trans (T.ends l))))
  let O (l : Fin U.arity) : {d // d ∈ taggedVertexChildren T q} :=
    ⟨(ex l).choose,(ex l).choose_spec.1⟩
  have Oreach (l : Fin U.arity) : onAncestry T (O l).val (T.terminal l) := (ex l).choose_spec.2
  obtain ⟨tag,bmeet,cmeet,oo,of,fo⟩ := singleFirstSeparate_trueContacts A hp i j ne b c hb hc hB hC
  have ff := ((atOriginalTag_iff U.after U.first U.second p).mp tag).1
  have distinct (l r : Fin U.arity) (h : pairMeet U.after.original (l,r) = p) : (O l).val ≠ (O r).val :=
    separateChildren_ne_of_meet U.after q (O l).property (Oreach l) (Oreach r) (h.trans qLevel.symm)
  let L : SingleSeparateArmRoster T q (U.keep.spin i) U.first rb :=
    separateArmRoster_of_children U.after q (U.keep.spin i) U.first rb O Oreach
      (fun h => distinct _ _ (bmeet.trans (h.trans qLevel))) (fun h => by
        have edge := hB.resolve_left fun eq => h ((congrArg Prod.snd eq).trans qLevel.symm)
        exact singleFirstSeparate_enlargedLeft A hp i j ne b c hb hc edge hC (late α aLegal i edge bt) bt ct)
  let R : SingleSeparateArmRoster T q (U.keep.spin j) U.second rc :=
    separateArmRoster_of_children U.after q (U.keep.spin j) U.second rc O Oreach
      (fun h => distinct _ _ (cmeet.trans (h.trans qLevel))) (fun h => by
        have edge := hC.resolve_left fun eq => h ((congrArg Prod.snd eq).trans qLevel.symm)
        exact singleFirstSeparate_enlargedRight A hp i j ne b c hb hc hB edge (late γ gLegal j edge ct) bt ct)
  refine ⟨qLevel,cutIff b hb bt i hB,cutIff c hc ct j hC,i,j,ne,L,R,?_⟩
  change (O (U.keep.spin i)).val ≠ (O (U.keep.spin j)).val ∧
    (O (U.keep.spin i)).val ≠ (O U.second).val ∧
    (O U.first).val ≠ (O (U.keep.spin j)).val ∧ (O U.first).val ≠ (O U.second).val
  exact ⟨distinct _ _ oo,distinct _ _ of,distinct _ _ fo,distinct _ _ ff⟩

end SKUpper.Route
