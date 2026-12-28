module
public import SKUpper.Route.TaggedMixedChildVertexRows
import all SKUpper.Route.TaggedMixedChildVertexRows
import all SKUpper.Route.TaggedMixedChildEmptyFresh
import all SKUpper.Route.TaggedMixedChildRankSections
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace SKUpper.Route
open private anc_levels rank_ae_legal from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

private def OutsideChildLabels {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1)) :=
  {l : Fin k // ¬onAncestry T c (T.terminal l)}

private instance {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1)) :
    Fintype (OutsideChildLabels T c) := by unfold OutsideChildLabels; infer_instance

private def outsideChildEmbedding {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1)) :
    Fin (Fintype.card (OutsideChildLabels T c)) ↪ Fin k :=
  (Fintype.equivFin (OutsideChildLabels T c)).symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩

private theorem outsideChildEmbedding_spec {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1))
    (l : Fin (Fintype.card (OutsideChildLabels T c))) :
    ¬onAncestry T c (T.terminal (outsideChildEmbedding T c l)) :=
  ((Fintype.equivFin (OutsideChildLabels T c)).symm l).property

private theorem outsideChildEmbedding_index {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1))
    (l : Fin k) (h : ¬onAncestry T c (T.terminal l)) :
    outsideChildEmbedding T c ((Fintype.equivFin (OutsideChildLabels T c)) ⟨l,h⟩) = l := by
  simp [outsideChildEmbedding]

theorem taggedChildVertexFour_eq_of_empty {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q c : Fin (H.vertices+1)) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (hi : ¬onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : ¬onAncestry H.skeleton c (H.skeleton.terminal j)) :
    taggedChildVertexFour A i j q c =
      cdf D (H.skeleton.level q) * taggedVertexPairFour A i j q := by
  let T := H.skeleton
  let E := OutsideChildLabels T c
  let n := Fintype.card E
  let e := outsideChildEmbedding T c
  let α : Fin n := (Fintype.equivFin E) ⟨i,hi⟩
  let β : Fin n := (Fintype.equivFin E) ⟨j,hj⟩
  have hi' : e α = i := outsideChildEmbedding_index T c i hi
  have hj' : e β = j := outsideChildEmbedding_index T c j hj
  let F (σ : Fin (n+2) → Configuration 1) :=
    (Paper.spinSign (σ α.succ.succ 0) * Paper.spinSign (σ β.succ.succ 0)) *
    (Paper.spinSign (σ 0 0) * Paper.spinSign (σ (Fin.succ 0) 0))
  have hParent : c ≠ 0 ∧ T.parent c = q := by simpa [T,taggedVertexChildren] using hc
  have hEarlier : T.level q < T.level c := by
    simpa only [hParent.2] using (T.parentEarlier c hParent.1).2
  have hOuter : ¬onAncestry T c q := fun h => hEarlier.not_ge (anc_levels T h)
  have h := taggedFixedFresh_emptyChildRanking hρ A hGeom q c hc
    (Sum.inl q) trivial hOuter e (outsideChildEmbedding_spec T c) F
  have hRead (B : AddressedAppend H) (a b : Fin B.arity) :
      taggedTwoEndpointMoment D B a b e F =
      taggedScalarSpinMoment D B.after.original (fun σ =>
        (Paper.spinSign (σ (B.keep.spin i) 0) * Paper.spinSign (σ (B.keep.spin j) 0)) *
        (Paper.spinSign (σ a 0) * Paper.spinSign (σ b 0))) := by
    unfold taggedTwoEndpointMoment
    congr 1
    funext σ
    change (Paper.spinSign (σ (B.keep.spin (e α)) 0) * Paper.spinSign (σ (B.keep.spin (e β)) 0)) *
      (Paper.spinSign (σ a 0) * Paper.spinSign (σ b 0)) = _
    rw [hi',hj']
  have hFirst (B : AddressedAppend H) :
      taggedTwoEndpointMoment D B B.first B.second e F = taggedRawFour D B i j := hRead _ _ _
  have hFlip (B : AddressedAppend H) :
      taggedTwoEndpointMoment D B B.second B.first e F = taggedRawFour D B i j := by
    rw [hRead]
    unfold taggedRawFour
    congr 1
    funext σ
    rw [mul_comm (Paper.spinSign (σ B.second 0)) (Paper.spinSign (σ B.first 0))]
  dsimp only at h
  simp only [hFirst,hFlip] at h
  have hRank : (∫ b, if onAncestry H.skeleton c (choiceAddress D H.skeleton b).1 then
      taggedRawFour D (A.separate (Sum.inl q) b) i j else 0 ∂addressRankMeasure D H.skeleton) =
    (∫ b, if onAncestry H.skeleton c (choiceAddress D H.skeleton b).1 then
      taggedRawFour D (A.separate b (Sum.inl q)) i j else 0 ∂addressRankMeasure D H.skeleton) := by
    apply integral_congr_ae
    filter_upwards [rank_ae_legal D T] with b hb
    by_cases h : onAncestry H.skeleton c (choiceAddress D H.skeleton b).1
    · simp only [h,ite_true]
      exact taggedRawFour_separate_swap hρ A hGeom i j (Sum.inl q) b trivial hb
    · simp [h]
  unfold taggedChildVertexFour taggedVertexPairFour
  dsimp only
  rw [← hRank]
  exact h

end SKUpper.Route
