module
public import SKUpper.Route.TaggedMixedChildOccupied
public import SKUpper.Route.TaggedMixedChildChildRows
public import SKUpper.Route.TaggedMixedChildJointPrefix
import all SKUpper.Route.TaggedMixedChildElimination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SKUpper.Route

def TaggedTwoOccupiedChildScoreStatement : Prop :=
  ∀ {D : Trial}, 0 < D.ρ → ∀ {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H), CanonicalAppendGeometry A →
    ∀ (i j : Fin k) (q c d : Fin (H.vertices+1)),
      H.skeleton.level q < 1 →
      c ∈ taggedVertexChildren H.skeleton q →
      d ∈ taggedVertexChildren H.skeleton q → c ≠ d →
      onAncestry H.skeleton c (H.skeleton.terminal i) →
      onAncestry H.skeleton d (H.skeleton.terminal j) →
      let T := H.skeleton
      let R := responseScalarRow D
      taggedChildPairFour A i j q c d =
        ∫ g, ∫ x, taggedNativeRetainedChildFactor D T c i g x *
            taggedNativeRetainedChildFactor D T d j g x
          ∂edgeEndpoint R g 0 (varianceMap D (T.level q)) 0 ∂rowRoot R

private theorem selectedChildPair_add_remaining {ι : Type} [DecidableEq ι]
    (C : Finset ι) (f : ι → ι → ℝ) (a b : ι)
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    taggedDistinctChildSum C f =
      f a b + (∑ y ∈ (C.erase a).erase b, f a y) +
        (∑ x ∈ C.erase a, ∑ y ∈ C.erase x, f x y) := by
  have hb' : b ∈ C.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have haSum : (∑ x ∈ C.erase a, ∑ y ∈ C.erase x, f x y) +
      (∑ y ∈ C.erase a, f a y) = ∑ x ∈ C, ∑ y ∈ C.erase x, f x y :=
    Finset.sum_erase_add _ _ ha
  have hbSum : (∑ y ∈ (C.erase a).erase b, f a y) + f a b =
      ∑ y ∈ C.erase a, f a y := Finset.sum_erase_add _ _ hb'
  unfold taggedDistinctChildSum
  rw [← haSum, ← hbSum]
  ring

theorem taggedFourthMoment_eq_with_occupied_child_score
    (hPair : TaggedTwoOccupiedChildScoreStatement)
    {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q c d : Fin (H.vertices+1))
    (hq : UniqueOriginalCut H q) (hs : H.skeleton.level q ∈ physicalInterior)
    (hAtom : (freeMeasure D) {H.skeleton.level q} = 0)
    (hc : c ∈ taggedVertexChildren H.skeleton q) (hd : d ∈ taggedVertexChildren H.skeleton q)
    (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j)) :
    let T := H.skeleton
    let C := taggedVertexChildren T q
    let R := responseScalarRow D
    let a := vertexCharge D T q
    withinMoveIntegral (D := D) H (fun v => taggedSecondFourSpin D (v.apply A) i j (T.level q)) =
      (∫ g, ∫ x, taggedNativeRetainedChildFactor D T c i g x *
          taggedNativeRetainedChildFactor D T d j g x
        ∂edgeEndpoint R g 0 (varianceMap D (T.level q)) 0 ∂rowRoot R) +
      (∑ y ∈ (C.erase c).erase d, taggedChildPairFour A i j q c y) +
      (∑ x ∈ C.erase c, ∑ y ∈ C.erase x, taggedChildPairFour A i j q x y) -
      (2 * a * ∑ x ∈ C, taggedChildVertexFour A i j q x) +
      (a^2 + cdf D (T.level q) * a) * taggedVertexPairFour A i j q := by
  dsimp only
  rw [taggedFourthMoment_eq_nativeChildScores hρ A hGeom i j q hq hs hAtom,
    selectedChildPair_add_remaining _ _ c d hc hd hne]
  have h := hPair hρ A hGeom i j q c d hs.2 hc hd hne hi hj
  dsimp only at h
  rw [h]

end SKUpper.Route
