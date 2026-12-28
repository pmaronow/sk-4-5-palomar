module
public import KSpineRetainedLocality
public import KSitesMovingGeometry
public import EnergySpineReadout

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree
variable {X : Type}

structure LeafFocus (X : Type) where
  stem : Spine X
  terminal : Multiset X

structure ForestFocus (X : Type) where
  left : CompactForest X
  stem : Spine X
  right : CompactForest X
  terminal : Multiset X

local infixr:65 " +++ " => CompactForest.append

mutual
  def CompactTree.focus (x : X) : CompactTree X → Option (LeafFocus X)
    | .leaf A => if x∈A then some ⟨.hole,A⟩ else none
    | .fork p P => (P.focus x).map (fun F => ⟨.fork p F.left F.stem F.right,F.terminal⟩)
  termination_by structural T => T

  def CompactForest.focus (x : X) : CompactForest X → Option (ForestFocus X)
    | .nil => none
    | .cons T P =>
      match T.focus x with
      | some F => some ⟨.nil,F.stem,P,F.terminal⟩
      | none => (P.focus x).map (fun F => ⟨.cons T F.left,F.stem,F.right,F.terminal⟩)
  termination_by structural P => P
end

mutual
  theorem CompactTree.focus_none (x : X) (T : CompactTree X) : T.focus x=none ↔ x∉T.labels := by
    cases T with
    | leaf A => by_cases h : x∈A <;> simp [focus,labels,h]
    | fork p P => rw [focus,Option.map_eq_none_iff,CompactForest.focus_none,labels]
  termination_by structural T

  theorem CompactForest.focus_none (x : X) (P : CompactForest X) :
      P.focus x=none ↔ x∉forestLabels P := by
    cases P with
    | nil => simp [CompactForest.focus,forestLabels]
    | cons T P =>
      cases h : T.focus x with
      | none =>
        rw [CompactForest.focus,h,Option.map_eq_none_iff,CompactForest.focus_none,forestLabels,Multiset.mem_add,not_or,
          and_iff_right ((CompactTree.focus_none x T).mp h)]
      | some F =>
        have hx : x∈T.labels := by
          by_contra he
          rw [(CompactTree.focus_none x T).mpr he] at h
          cases h
        simp [CompactForest.focus,h,forestLabels,hx]
  termination_by structural P
end

mutual
  theorem CompactTree.focus_facts (x : X) (T : CompactTree X) (F : LeafFocus X)
      (h : T.focus x=some F) : T=F.stem.plug (.leaf F.terminal) ∧ x∈F.terminal := by
    cases T with
    | leaf A =>
      by_cases hx : x∈A
      · have e : F = ⟨.hole,A⟩ := (Option.some.inj ((ite_eq_left hx).symm.trans h)).symm
        subst F
        exact ⟨rfl,hx⟩
      · simp [focus,hx] at h
    | fork p P =>
      cases he : P.focus x with
      | none => simp [focus,he] at h
      | some E =>
        have h' : F=⟨.fork p E.left E.stem E.right,E.terminal⟩ := by
          simpa [focus,he,eq_comm] using h
        subst F
        obtain ⟨hT,hx⟩ := CompactForest.focus_facts x P E he
        exact ⟨congrArg (CompactTree.fork p) hT,hx⟩
  termination_by structural T

  theorem CompactForest.focus_facts (x : X) (P : CompactForest X) (F : ForestFocus X)
      (h : P.focus x=some F) :
      P=F.left +++ .cons (F.stem.plug (.leaf F.terminal)) F.right ∧ x∈F.terminal := by
    cases P with
    | nil => cases h
    | cons T P =>
      cases he : T.focus x with
      | none =>
        cases hP : P.focus x with
        | none => simp [CompactForest.focus,he,hP] at h
        | some E =>
          have h' : F=⟨.cons T E.left,E.stem,E.right,E.terminal⟩ := by
            simpa [CompactForest.focus,he,hP,eq_comm] using h
          subst F
          obtain ⟨e,hx⟩ := CompactForest.focus_facts x P E hP
          exact ⟨congrArg (CompactForest.cons T) e,hx⟩
      | some E =>
        have h' : F=⟨.nil,E.stem,P,E.terminal⟩ := by
          simpa [CompactForest.focus,he,eq_comm] using h
        subst F
        obtain ⟨e,hx⟩ := CompactTree.focus_facts x T E he
        exact ⟨congrArg (fun t => CompactForest.cons t P) e,hx⟩
  termination_by structural P
end

theorem CompactForest.focus_append_none (x : X) (L R : CompactForest X) (hx : x∉forestLabels L) :
    (L +++ R).focus x = (R.focus x).map (fun F => ⟨L +++ F.left,F.stem,F.right,F.terminal⟩) := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => cases h : R.focus x <;> simp [CompactForest.append,h]
  | cons T L _ ih =>
    simp only [forestLabels,Multiset.mem_add,not_or] at hx
    rw [CompactForest.append,CompactForest.focus,(CompactTree.focus_none x T).mpr hx.1,ih hx.2]
    cases R.focus x <;> rfl

theorem Spine.focus_plug (x : X) (S : Spine X) (A : Multiset X) (hx : x∈A) (hS : S.omitsOutside x) :
    (S.plug (.leaf A)).focus x = some ⟨S,A⟩ := by
  induction S with
  | hole => simp [Spine.plug,CompactTree.focus,hx]
  | fork p L S R ih =>
    simp only [Spine.plug,CompactTree.focus,CompactForest.focus_append_none x L _ hS.1,
      CompactForest.focus,ih hS.2.1,Option.map_some,CompactForest.append_nil]

theorem CompactTree.focus_of_nodup (x : X) (T : CompactTree X) (hT : T.labels.Nodup) (hx : x∈T.labels) :
    ∃ F, T.focus x=some F ∧ T=F.stem.plug (.leaf F.terminal) ∧ x∈F.terminal ∧ F.stem.omitsOutside x := by
  have hn : T.focus x≠none := fun he => ((T.focus_none x).mp he) hx
  obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨hA,hX⟩ := T.focus_facts x F hF
  exact ⟨F,hF,hA,hX,F.stem.omitsOutside_of_plug_nodup (.leaf F.terminal) (hA ▸ hT) hX⟩

end
end SKSharp.Heat
