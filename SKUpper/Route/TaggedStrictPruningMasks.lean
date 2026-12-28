module
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterTagCrop
public import SKUpper.Statements.III.TaggedTransportV2
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterTagCrop
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSignedRows
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

@[expose] public section
noncomputable section
open FourPapersCommon MeasureTheory Set
open scoped Classical BigOperators

namespace SKUpper.Route.TaggedStrictPruning

open EarlierFirstLaterTagCrop (base_later_named rankedAppendMarks onLaterRows_of_exactTag)
open EarlierFirstLaterSignedRows (onLaterRows withinMoveIntegral_laterOnly laterCurrentIntegral)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def OriginalMarkAt {k : ℕ} (H : HistoryTree k) (t : Fin (H.vertices + 1)) : Prop :=
  ∃ m, H.marks.find? (fun m => decide (m.vertex = t)) = some m ∧ m.rank = none

def UniqueTagAt {k : ℕ} (H : HistoryTree k) (p : Level)
    (t : Fin (H.vertices + 1)) : Prop :=
  H.skeleton.level t = p ∧ ∀ j, H.skeleton.level j = p → OriginalMarkAt H j → j = t

private theorem UniqueTagAt.keep {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hS : CanonicalAppendGeometry S)
    {p : Level} {t : Fin (H.vertices + 1)} (h : UniqueTagAt H p t)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u) :
    let U := u.apply S
    UniqueTagAt U.after p (U.keep.vertex t) := by
  intro U
  refine ⟨(keep_level U.keep t).trans h.1, ?_⟩
  intro j hj hm
  obtain ⟨extra, hAppend, hRanked⟩ := rankedAppendMarks hS u hu
  obtain ⟨i, hi, hOrig⟩ := (mark_transport U hAppend hRanked j).mp hm
  have hLevel : H.skeleton.level i = p := (keep_level U.keep i).symm.trans (hi ▸ hj)
  exact hi.symm.trans (congrArg U.keep.vertex (h.2 i hLevel hOrig))

private theorem onLaterRows_eq_zero {D : Trial} {k : ℕ} {H : HistoryTree k}
    (t : Fin (H.vertices + 1)) (F : WithinMove H.vertices k → ℝ)
    (u : WithinMove H.vertices k) (h : F u = 0) :
    onLaterRows (D := D) H t F u = 0 := by
  cases u <;> simp [onLaterRows,h]

private theorem crop_tagged_move {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hS : CanonicalAppendGeometry S)
    {p : Level} {t : Fin (H.vertices + 1)} (h : UniqueTagAt H p t) (hp : p < 1)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u)
    (F : WithinMove H.vertices k → ℝ)
    (zero : (let U := u.apply S; ¬ atOriginalTag U.after (U.first,U.second) p) → F u = 0) :
    onLaterRows (D := D) H t F u = F u := by
  let U := u.apply S
  by_cases hTag : atOriginalTag U.after (U.first,U.second) p
  · have hKeep := h.keep hS u hu
    have hv := hKeep.2 _ ((testedVertex_level U.after (U.first,U.second)).trans hTag.1)
      ((isOriginal_iff U.after U.first U.second).mp hTag.2)
    exact onLaterRows_of_exactTag hS u hu t (h.1.symm ▸ hp) p hTag hv F
  · have hz := zero hTag
    exact (onLaterRows_eq_zero t F u hz).trans hz.symm

theorem restrictedScalarJointMoment_eq_laterCurrentIntegrals {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (a b : Fin k) {p : Level} (hp : p < 1)
    {t : Fin (A.base.vertices + 1)} (h : UniqueTagAt A.base p t) :
    restrictedScalarJointMoment D A a b p p =
      laterCurrentIntegral (D := D) A.base t (fun u =>
        let U := u.apply A.first
        laterCurrentIntegral (D := D) U.after (U.keep.vertex t) (fun v =>
          let X := A.summand u v
          if atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p
          then scalarPairMoment D X a b {0,1,2} else 0)) := by
  let F (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
    let X := A.summand u v
    if atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p
    then scalarPairMoment D X a b {0,1,2} else 0
  let G (u : A.FirstChoice) : ℝ :=
    let U := u.apply A.first
    withinMoveIntegral (D := D) U.after (F u)
  let J (u : A.FirstChoice) : ℝ :=
    let U := u.apply A.first
    withinMoveIntegral (D := D) U.after (onLaterRows (D := D) U.after (U.keep.vertex t) (F u))
  have hk := Nat.zero_lt_of_lt a.isLt
  have hInner (u : A.FirstChoice) (hu : legalMove D A.base.skeleton u) : G u = J u := by
    let U := u.apply A.first
    apply withinMoveIntegral_congr_legalV6 (H := U.after) (Nat.zero_lt_of_lt U.first.isLt)
    intro v hv
    exact (crop_tagged_move (A.secondGeometry u) (h.keep A.firstGeometry u hu) hp v hv
      (F u) (fun hz => by simp [F,show ¬ atOriginalTag (A.summand u v).history
        (A.summand u v).second p from hz])).symm
  have hFirst (u : A.FirstChoice) (hu : legalMove D A.base.skeleton u) :
      onLaterRows (D := D) A.base t J u = J u := by
    let U := u.apply A.first
    apply crop_tagged_move A.firstGeometry h hp u hu J
    intro hz
    rw [← hInner u hu]
    have hz' : G u = withinMoveIntegral (D := D) U.after (fun _ => 0) := by
      apply withinMoveIntegral_congr_legalV6 (H := U.after) (Nat.zero_lt_of_lt U.first.isLt)
      intro v hv
      let V := v.apply (A.second u)
      obtain ⟨extra,hAppend,hRanked⟩ := rankedAppendMarks (A.secondGeometry u) v hv
      have hTag := (TaggedEarlierV3.keepOriginalTag V hAppend hRanked U.first U.second p).not.mpr hz
      simp [F,show ¬ atOriginalTag (A.summand u v).history
        (A.summand u v).first p from hTag]
    rw [hz']
    simp [withinMoveIntegral,rankedSourceEvaluation]
  change withinMoveIntegral (D := D) A.base G = _
  calc
    _ = withinMoveIntegral (D := D) A.base (onLaterRows (D := D) A.base t J) :=
      withinMoveIntegral_congr_legalV6 hk _ _ fun u hu =>
        (hInner u hu).trans (hFirst u hu).symm
    _ = _ := by
      rw [withinMoveIntegral_laterOnly A.base hk]
      congr 1
      funext u
      exact withinMoveIntegral_laterOnly _ (Nat.zero_lt_of_lt (u.apply A.first).first.isLt) _ _

theorem protectedLater_uniqueTag {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) :
    UniqueTagAt A.val.base p (A.val.base.testedVertex (0,1)) := by
  refine ⟨?_, fun _ hLevel hMark => base_later_named A hLevel hMark⟩
  obtain ⟨_, hG⟩ := A.property.1
  rw [testedVertex_level,pairMeet,hG]
  rfl

end SKUpper.Route.TaggedStrictPruning
