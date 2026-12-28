module
public import SKUpper.Route.TaggedMixedChildVertexRows
public import SKUpper.Route.TaggedMixedChildCutSums
import all SKUpper.Route.TaggedMixedChildVertexRows
import all SKUpper.Route.TaggedMixedChildGrouping
import all SKUpper.Route.TaggedMixedChildElimination
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SKUpper.Route

open private cutComponent_eq_current from SKUpper.Route.TaggedMixedChildVertexRows
open private distinctChildSum_swap from SKUpper.Route.TaggedMixedChildElimination

def taggedChildPairFour {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (i j : Fin k) (q c d : Fin (H.vertices+1)) : ℝ :=
  let ω := addressRankMeasure D H.skeleton
  let L := taggedCurrentCutComponent A i j q (some c,some d)
  let R := taggedCurrentCutComponent A i j q (some d,some c)
  (∑ l : Fin k, ∑ m : Fin k, if h : l ≠ m then L (.oldPair l m h) else 0) -
    (∑ l : Fin k, ∫ a, L (.oldFresh l a) ∂ω) -
    (∑ m : Fin k, ∫ a, R (.oldFresh m a) ∂ω) +
    (∫ a, ∫ b, L (.separate a b) ∂ω ∂ω)

private theorem taggedChildPairs_sum {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (i j : Fin k) (q : Fin (H.vertices+1)) :
    taggedDistinctChildSum (taggedVertexChildren H.skeleton q)
      (fun c d => withinMoveIntegral (D := D) H (taggedCurrentCutComponent A i j q (some c,some d))) =
    taggedDistinctChildSum (taggedVertexChildren H.skeleton q)
      (fun c d => taggedChildPairFour A i j q c d) := by
  let C := taggedVertexChildren H.skeleton q
  let ω := addressRankMeasure D H.skeleton
  let F := fun c d => taggedCurrentCutComponent A i j q (some c,some d)
  let B := fun c d => ∑ l : Fin k, ∫ a, F c d (.oldFresh l a) ∂ω
  have h (c d : Fin (H.vertices+1)) :
      withinMoveIntegral (D := D) H (F c d) =
        (taggedChildPairFour A i j q c d) - B c d + B d c := by
    rw [cutComponent_eq_current A i j q (some c,some d)]
    have hSame (a : AddressChoice H.vertices) : F c d (.same a) = 0 := by
      simp [F,taggedCurrentCutComponent]
    unfold TaggedEarlierV3.oldAndCurrentIntegral taggedChildPairFour
    simp [hSame,B,F,ω]
    ring
  change taggedDistinctChildSum C (fun c d => withinMoveIntegral (D := D) H (F c d)) =
    taggedDistinctChildSum C (fun c d => taggedChildPairFour A i j q c d)
  have hSwap := distinctChildSum_swap C B
  simp only [taggedDistinctChildSum] at hSwap ⊢
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hSwap,sub_add_cancel]

theorem taggedFourthMoment_eq_nativeChildScores {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q : Fin (H.vertices+1)) (hq : UniqueOriginalCut H q)
    (hs : H.skeleton.level q ∈ physicalInterior)
    (hAtom : (freeMeasure D) {H.skeleton.level q} = 0) :
    withinMoveIntegral (D := D) H
      (fun v => taggedSecondFourSpin D (v.apply A) i j (H.skeleton.level q)) =
      taggedDistinctChildSum (taggedVertexChildren H.skeleton q) (fun c d =>
        taggedChildPairFour A i j q c d) -
        2 * vertexCharge D H.skeleton q * (∑ c ∈ taggedVertexChildren H.skeleton q,
          taggedChildVertexFour A i j q c) +
        ((vertexCharge D H.skeleton q)^2 + cdf D (H.skeleton.level q) *
          vertexCharge D H.skeleton q) * taggedVertexPairFour A i j q := by
  rw [taggedFourthMoment_withinMove_eq_cutComponent_sum hρ A hGeom i j q hq hs,
    taggedCutPairs_sum, taggedCurrentCutComponent_vertexVertex hρ A hGeom i j q hs.2 hAtom,
    taggedChildPairs_sum]
  have hVertex := fun c => taggedCurrentCutComponent_vertexChild hρ A hGeom i j q c hs.2 hAtom
  simp_rw [hVertex, ← Finset.mul_sum]
  ring

end SKUpper.Route
