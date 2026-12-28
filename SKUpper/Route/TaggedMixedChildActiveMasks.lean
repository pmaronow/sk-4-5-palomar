module
public import SKUpper.Route.TaggedMixedChildCutReceiver
public import SKUpper.Route.TaggedMixedChildNative
import all SKUpper.Route.TaggedMixedChildCurrent
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Route.ThermalPhaseSchedule
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SKUpper.Route
open TaggedDisconnectedV3
open private legalAppendMarks from SKUpper.Route.TaggedMixedChildCurrent
open private keepOriginalTag from SKUpper.Assemblies.III.TaggedEarlierV3
open private ThermalPhaseSchedule.section_five_pos from SKUpper.Route.ThermalPhaseSchedule

theorem taggedMixed_retainedMasks_of_firstActive {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (a b : Fin k) (r s : Level) (u : A.FirstChoice)
    (hu : legalWithinMove D A.base u) (hActive : firstTagWeight A r u = 1) :
    let U := u.apply A.first
    (atOriginalTag U.after (U.first,U.second) s ↔ s = r) ∧
    (atOriginalTag U.after (U.keep.spin a,U.keep.spin b) s ↔
      atOriginalTag A.base (a,b) s) := by
  let U := u.apply A.first
  have hFirst : atOriginalTag U.after (U.first,U.second) r := by
    by_contra h
    have hzero : firstTagWeight A r u = 0 := ite_eq_right h
    exact zero_ne_one (hzero.symm.trans hActive)
  obtain ⟨_,hMarks,hDrawn⟩ := legalAppendMarks A.firstGeometry u hu
  refine ⟨⟨fun ht => ht.1.symm.trans hFirst.1,fun ht => ht.symm ▸ hFirst⟩,?_⟩
  exact keepOriginalTag U hMarks hDrawn a b s

theorem taggedMixedMomentsV3_of_evaluatedCut
    (hard : HardTrialGeometryStatement) (middle : MiddleTrialConstructionStatement)
    (cut : TaggedFirstActiveUniqueCutStatement)
    (C : Trial → Level → ℝ)
    (evaluate : ∀ {D : Trial}, 0 < D.ρ → ∀ {k : ℕ} {H : HistoryTree k}
      (A : AddressedSource D H), CanonicalAppendGeometry A →
      ∀ (i j : Fin k), i ≠ j →
      ∀ q : Fin (H.vertices+1), UniqueOriginalCut H q →
      H.skeleton.level q ∈ physicalInterior →
      (freeMeasure D) {H.skeleton.level q} = 0 →
      withinMoveIntegral (D := D) H
        (fun v => taggedSecondFourSpin D (v.apply A) i j (H.skeleton.level q)) =
        if atOriginalTag H (i,j) (H.skeleton.level q) then C D (H.skeleton.level q) else 0) :
    MixedMomentsV3Statement := by
  apply taggedMixedMomentsV3_of_active_current
  intro D K tag hTag hD p hp
  have hρ := ThermalPhaseSchedule.section_five_pos hD
  obtain ⟨chooseSingle,chooseProtected⟩ := cut D K tag hTag hD p hp
  have use {k : ℕ} (A : ConnectedAppends D k) (a b : Fin k) (hab : a ≠ b)
      (r s : Level) (hs : s ∈ physicalInterior) (u : A.FirstChoice)
      (hu : legalWithinMove D A.base u) (hActive : firstTagWeight A r u = 1)
      (q : Fin ((u.apply A.first).after.vertices+1))
      (hq : UniqueOriginalCut (u.apply A.first).after q)
      (hLevel : (u.apply A.first).after.skeleton.level q = s) :
      taggedMixedCurrentValues A a b s u =
        (if s = r then C D s else 0, if atOriginalTag A.base (a,b) s then C D s else 0) := by
    let U := u.apply A.first
    let H := U.after
    let V := A.second u
    have hqLevel : H.skeleton.level q = s := hLevel
    have hI : H.skeleton.level q ∈ physicalInterior := by rwa [hqLevel]
    have hAtom := taggedHardMiddleFreeAtomless hard middle D K tag hTag hD (H.skeleton.level q)
    obtain ⟨hFirst,hOld⟩ := taggedMixed_retainedMasks_of_firstActive A a b r s u hu hActive
    have read (i j : Fin U.arity) (hne : i ≠ j) :
        TaggedEarlierV3.oldAndCurrentIntegral (D := D) H
          (fun v => taggedSecondFourSpin D (v.apply V) i j s) =
        if atOriginalTag H (i,j) s then C D s else 0 := by
      have h := evaluate hρ V (A.secondGeometry u) i j hne q hq hI hAtom
      change withinMoveIntegral (D := D) H
          (fun v => taggedSecondFourSpin D (v.apply V) i j (H.skeleton.level q)) =
        (if atOriginalTag H (i,j) (H.skeleton.level q) then C D (H.skeleton.level q) else 0) at h
      rw [hqLevel] at h
      exact (taggedFourthMoment_withinMove_eq_current V (A.secondGeometry u)
        (Nat.zero_lt_of_lt i.isLt) i j s).symm.trans h
    change (atOriginalTag H (U.first,U.second) s ↔ s = r) at hFirst
    change (atOriginalTag H (U.keep.spin a,U.keep.spin b) s ↔ atOriginalTag A.base (a,b) s) at hOld
    have hRead₁ := read U.first U.second U.distinct
    have hRead₀ := read (U.keep.spin a) (U.keep.spin b) (fun e => hab (U.keep.spin_injective e))
    rw [hFirst] at hRead₁
    rw [hOld] at hRead₀
    change (TaggedEarlierV3.oldAndCurrentIntegral (D := D) H
        (fun v => taggedSecondFourSpin D (v.apply V) U.first U.second s),
      TaggedEarlierV3.oldAndCurrentIntegral (D := D) H
        (fun v => taggedSecondFourSpin D (v.apply V) (U.keep.spin a) (U.keep.spin b) s)) =
      (if s = r then C D s else 0, if atOriginalTag A.base (a,b) s then C D s else 0)
    apply Prod.ext
    · dsimp only
      by_cases hr : s = r
      · rw [ite_eq_left hr] at hRead₁ ⊢
        exact hRead₁
      · rw [ite_eq_right hr] at hRead₁ ⊢
        exact hRead₁
    · dsimp only
      by_cases hbase : atOriginalTag A.base (a,b) s
      · rw [ite_eq_left hbase] at hRead₀ ⊢
        exact hRead₀
      · rw [ite_eq_right hbase] at hRead₀ ⊢
        exact hRead₀
  constructor
  · intro A u v hu hv hwu hwv
    obtain ⟨q,hq,hL⟩ := chooseSingle A u hu hwu
    obtain ⟨q',hq',hL'⟩ := chooseSingle A v hv hwv
    exact (use A.val 0 1 (by decide) p p hp.2 u hu hwu q hq hL).trans
      (use A.val 0 1 (by decide) p p hp.2 v hv hwv q' hq' hL').symm
  · intro q hq hpq A r s hr hs u v hu hv hwu hwv
    obtain ⟨t,ht,hL⟩ := chooseProtected q hq hpq A r s hr hs u hu hwu
    obtain ⟨t',ht',hL'⟩ := chooseProtected q hq hpq A r s hr hs v hv hwv
    have hI : s ∈ physicalInterior := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact hp.2
      · exact hq.2
    exact (use A.val 0 1 (by decide) r s hI u hu hwu t ht hL).trans
      (use A.val 0 1 (by decide) r s hI v hv hwv t' ht' hL').symm

end SKUpper.Route
