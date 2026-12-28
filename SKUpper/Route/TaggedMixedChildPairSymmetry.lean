module
public import SKUpper.Route.TaggedMixedChildEmptyPair
public import SKUpper.Route.TaggedMixedChildSymmetry
import all SKUpper.Route.TaggedMixedChildChildRows
import all SKUpper.Route.TaggedMixedChildGrouping
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace SKUpper.Route
open private rank_ae_legal from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

theorem taggedChildPairFour_swap {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q c d : Fin (H.vertices+1)) :
    taggedChildPairFour A i j q c d = taggedChildPairFour A i j q d c := by
  let T := H.skeleton
  let ω := addressRankMeasure D T
  let _ := Marked.finite_addressRankMeasure D T
  let L := taggedCurrentCutComponent A i j q (some c,some d)
  let R := taggedCurrentCutComponent A i j q (some d,some c)
  have hOld :
      (∑ l : Fin k, ∑ m : Fin k, if h : l ≠ m then L (.oldPair l m h) else 0) =
      (∑ l : Fin k, ∑ m : Fin k, if h : l ≠ m then R (.oldPair l m h) else 0) := by
    calc
      _ = ∑ l : Fin k, ∑ m : Fin k, if h : m ≠ l then R (.oldPair m l h) else 0 := by
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro m _
        by_cases he : l = m
        · simp [he]
        · simp only [dite_eq_left he,dite_eq_left (Ne.symm he),L,R,taggedCurrentCutComponent,
            taggedInCutPart,WithinMove.apply]
          by_cases hc : onAncestry H.skeleton c (H.skeleton.terminal l) <;>
            by_cases hd : onAncestry H.skeleton d (H.skeleton.terminal m) <;>
            simp [hc,hd,taggedRawFour_oldPair_swap hρ A hGeom i j l m he]
      _ = _ := Finset.sum_comm
  let M (p : Option (Fin (H.vertices+1))) : Set (AddressChoice H.vertices) :=
    {a | taggedInCutPart H.skeleton q p (choiceAddress D H.skeleton a)}
  have hM (p : Option (Fin (H.vertices+1))) : MeasurableSet (M p) :=
    measurableSet_taggedRankCutPart H.skeleton q p
  have hProd : Integrable (fun z : AddressChoice H.vertices × AddressChoice H.vertices =>
      L (.separate z.1 z.2)) (ω.prod ω) := by
    apply ((taggedRawFour_separate_integrable hρ A hGeom i j).indicator
      ((measurable_fst (hM (some c))).inter (measurable_snd (hM (some d))))).congr
    refine .of_forall fun z => ?_
    rw [Set.indicator_apply]
    simp only [Set.mem_inter_iff,Set.mem_preimage,M,L,taggedCurrentCutComponent]
    by_cases h : taggedInCutPart H.skeleton q (some c) (choiceAddress D H.skeleton z.1) ∧
        taggedInCutPart H.skeleton q (some d) (choiceAddress D H.skeleton z.2) <;>
      simp [WithinMove.apply,h]
  have hSep : (∫ a, ∫ b, L (.separate a b) ∂ω ∂ω) =
      ∫ a, ∫ b, R (.separate a b) ∂ω ∂ω := by
    calc
      _ = ∫ a, ∫ b, L (.separate b a) ∂ω ∂ω := integral_integral_swap hProd
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [rank_ae_legal D T] with a ha
        apply integral_congr_ae
        filter_upwards [rank_ae_legal D T] with b hb
        simp only [L,R,taggedCurrentCutComponent,taggedInCutPart,WithinMove.apply]
        by_cases hc : onAncestry H.skeleton c (choiceAddress D H.skeleton b).1 <;>
          by_cases hd : onAncestry H.skeleton d (choiceAddress D H.skeleton a).1 <;>
          simp [hc,hd,taggedRawFour_separate_swap hρ A hGeom i j b a hb ha]
  change (∑ l : Fin k, ∑ m : Fin k, if h : l ≠ m then L (.oldPair l m h) else 0) -
      (∑ l : Fin k, ∫ a, L (.oldFresh l a) ∂ω) - (∑ m : Fin k, ∫ a, R (.oldFresh m a) ∂ω) +
        (∫ a, ∫ b, L (.separate a b) ∂ω ∂ω) =
    (∑ l : Fin k, ∑ m : Fin k, if h : l ≠ m then R (.oldPair l m h) else 0) -
      (∑ l : Fin k, ∫ a, R (.oldFresh l a) ∂ω) - (∑ m : Fin k, ∫ a, L (.oldFresh m a) ∂ω) +
        (∫ a, ∫ b, R (.separate a b) ∂ω ∂ω)
  rw [hOld,hSep]
  ring

theorem taggedFourthMoment_eq_zero_of_atMostOneOccupied {D : Trial} (hρ : 0 < D.ρ)
    {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q : Fin (H.vertices+1)) (hq : UniqueOriginalCut H q)
    (hs : H.skeleton.level q ∈ physicalInterior)
    (hAtom : (freeMeasure D) {H.skeleton.level q} = 0)
    (occupied : Fin (H.vertices+1))
    (hEmpty : ∀ c ∈ taggedVertexChildren H.skeleton q, c ≠ occupied →
      ¬onAncestry H.skeleton c (H.skeleton.terminal i) ∧
      ¬onAncestry H.skeleton c (H.skeleton.terminal j)) :
    withinMoveIntegral (D := D) H
      (fun v => taggedSecondFourSpin D (v.apply A) i j (H.skeleton.level q)) = 0 := by
  rw [taggedFourthMoment_eq_nativeChildScores hρ A hGeom i j q hq hs hAtom]
  apply taggedCurrentChildren_cancel_with_atMostOneOccupied D H.skeleton q hs.2 hAtom
    (taggedChildPairFour A i j q) (taggedChildVertexFour A i j q) (taggedVertexPairFour A i j q) occupied
  intro c hc hne
  obtain ⟨hi,hj⟩ := hEmpty c hc hne
  refine ⟨taggedChildVertexFour_eq_of_empty hρ A hGeom i j q c hc hi hj,?_⟩
  intro d hd hcd
  have h := taggedChildPairFour_eq_of_empty_second hρ A hGeom i j q d c hd hc hcd.symm hi hj
  exact ⟨(taggedChildPairFour_swap hρ A hGeom i j q c d).trans h,h⟩

end SKUpper.Route
