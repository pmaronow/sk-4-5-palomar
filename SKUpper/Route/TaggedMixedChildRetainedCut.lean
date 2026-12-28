module
public import SKUpper.Route.TaggedMixedChildPairSymmetry
import all SKUpper.Route.TaggedMixedChildCuts
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SKUpper.Route
open private keepOriginalTag from SKUpper.Assemblies.III.TaggedEarlierV3
open private children child_unique from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

theorem taggedRetainedPair_atCut_iff {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (hne : i ≠ j) (q : Fin (H.vertices+1))
    (hq : UniqueOriginalCut H q) (hs : H.skeleton.level q ∈ physicalInterior) :
    atOriginalTag H (i,j) (H.skeleton.level q) ↔
      ∃ c ∈ taggedVertexChildren H.skeleton q, ∃ d ∈ taggedVertexChildren H.skeleton q,
        c ≠ d ∧ onAncestry H.skeleton c (H.skeleton.terminal i) ∧
          onAncestry H.skeleton d (H.skeleton.terminal j) := by
  let T := H.skeleton
  let B := A.oldPair i j hne
  obtain ⟨hF,hS,_,hM⟩ := hGeom.1 i j hne
  have hKeep := keepOriginalTag B hM (by simp) i j (T.level q)
  have hCut := taggedCurrentMoveAtCut_iff A hGeom q hq hs (.oldPair i j hne) trivial
  have hF' : B.first = B.keep.spin i := hF
  have hS' : B.second = B.keep.spin j := hS
  change atOriginalTag B.after (B.first,B.second) (T.level q) ↔
    taggedAddressCut T q (T.terminal i,1) (T.terminal j,1) at hCut
  rw [hF',hS'] at hCut
  have h := hKeep.symm.trans hCut
  have hi : legalAddress T (T.terminal i,1) := Or.inl (T.ends i).symm
  have hj : legalAddress T (T.terminal j,1) := Or.inl (T.ends j).symm
  have hs₁ : T.level q < (1 : Level) := hs.2
  have noOld (a : Fin k) : (T.terminal a,(1 : Level)) ≠ (q,T.level q) :=
    fun e => hs₁.ne (congrArg Prod.snd e).symm
  exact h.trans ((taggedAddressCut_iff_child_placements T q _ _ hi hj).trans (by
    simp [noOld]
    rfl))

theorem taggedFourthMoment_eq_zero_of_inactiveRetainedPair {D : Trial} (hρ : 0 < D.ρ)
    {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (hne : i ≠ j) (q : Fin (H.vertices+1))
    (hq : UniqueOriginalCut H q) (hs : H.skeleton.level q ∈ physicalInterior)
    (hAtom : (freeMeasure D) {H.skeleton.level q} = 0)
    (hInactive : ¬atOriginalTag H (i,j) (H.skeleton.level q)) :
    withinMoveIntegral (D := D) H
      (fun v => taggedSecondFourSpin D (v.apply A) i j (H.skeleton.level q)) = 0 := by
  let T := H.skeleton
  let C := taggedVertexChildren T q
  have hNo : ¬∃ c ∈ C, ∃ d ∈ C,
      c ≠ d ∧ onAncestry T c (T.terminal i) ∧ onAncestry T d (T.terminal j) :=
    fun h => hInactive ((taggedRetainedPair_atCut_iff A hGeom i j hne q hq hs).2 h)
  by_cases hExists : ∃ a ∈ C,
      onAncestry T a (T.terminal i) ∨ onAncestry T a (T.terminal j)
  · obtain ⟨a,ha,hTest⟩ := hExists
    apply taggedFourthMoment_eq_zero_of_atMostOneOccupied hρ A hGeom i j q hq hs hAtom a
    intro b hb hab
    have ha' : a ∈ children T q := ha
    have hb' : b ∈ children T q := hb
    rcases hTest with hi | hj
    · refine ⟨fun h => hab (child_unique T hb' ha' h hi),?_⟩
      exact fun h => hNo ⟨a,ha,b,hb,hab.symm,hi,h⟩
    · refine ⟨?_,fun h => hab (child_unique T hb' ha' h hj)⟩
      exact fun h => hNo ⟨b,hb,a,ha,hab,h,hj⟩
  · apply taggedFourthMoment_eq_zero_of_atMostOneOccupied hρ A hGeom i j q hq hs hAtom 0
    intro b hb _
    exact ⟨fun hi => hExists ⟨b,hb,Or.inl hi⟩,fun hj => hExists ⟨b,hb,Or.inr hj⟩⟩

end SKUpper.Route
