module
public import SKUpper.Route.TaggedMixedChildChildRows
public import SKUpper.Route.TaggedMixedChildEmptyVertex
public import SKUpper.Route.TaggedMixedChildEmptyOld
import all SKUpper.Route.TaggedMixedChildChildRows
import all SKUpper.Route.TaggedMixedChildEmptyVertex
import all SKUpper.Route.TaggedMixedChildEmptyOld
import all SKUpper.Route.TaggedMixedChildEmptyFresh
import all SKUpper.Route.TaggedMixedChildGrouping
import all SKUpper.Route.TaggedMixedChildRankSections
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.LinearCombination

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace SKUpper.Route
open private children child_unique rank_ae_legal from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private OutsideChildLabels outsideChildEmbedding outsideChildEmbedding_spec outsideChildEmbedding_index
  from SKUpper.Route.TaggedMixedChildEmptyVertex
open private rawCutComponent_integrable from SKUpper.Route.TaggedMixedChildGrouping

private theorem rawEmptySecond_fixedOld {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j l : Fin k) (q c : Fin (H.vertices+1)) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (hi : ¬onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : ¬onAncestry H.skeleton c (H.skeleton.terminal j))
    (hl : ¬onAncestry H.skeleton c (H.skeleton.terminal l)) :
    let T := H.skeleton
    (∑ m : Fin k, if h : l ≠ m then
      if onAncestry T c (T.terminal m) then taggedRawFour D (A.oldPair l m h) i j else 0 else 0) -
      (∫ b, if onAncestry T c (choiceAddress D T b).1 then
        taggedRawFour D (A.oldFresh l b) i j else 0 ∂addressRankMeasure D T) =
      cdf D (T.level q) * taggedRawFour D (A.oldFresh l (.inl q)) i j := by
  let T := H.skeleton
  let E := OutsideChildLabels T c
  let n := Fintype.card E
  let e := outsideChildEmbedding T c
  let α : Fin n := (Fintype.equivFin E) ⟨i,hi⟩
  let β : Fin n := (Fintype.equivFin E) ⟨j,hj⟩
  let γ : Fin n := (Fintype.equivFin E) ⟨l,hl⟩
  have hi' : e α = i := outsideChildEmbedding_index T c i hi
  have hj' : e β = j := outsideChildEmbedding_index T c j hj
  have hl' : e γ = l := outsideChildEmbedding_index T c l hl
  let F (σ : Fin (n+1) → Configuration 1) :=
    (Paper.spinSign (σ α.succ 0) * Paper.spinSign (σ β.succ 0)) *
    (Paper.spinSign (σ γ.succ 0) * Paper.spinSign (σ 0 0))
  have hRead (B : AddressedAppend H) (h : B.first = B.keep.spin l) :
      taggedSecondSelectedMoment D B e F = taggedRawFour D B i j := by
    unfold taggedSecondSelectedMoment taggedRawFour
    congr 1
    funext σ
    change (Paper.spinSign (σ (B.keep.spin (e α)) 0) * Paper.spinSign (σ (B.keep.spin (e β)) 0)) *
      (Paper.spinSign (σ (B.keep.spin (e γ)) 0) * Paper.spinSign (σ B.second 0)) = _
    rw [hi',hj',hl',h]
  have oldPair (m : Fin k) (hm : l ≠ m) :
      taggedSecondSelectedMoment D (A.oldPair l m hm) e F = taggedRawFour D (A.oldPair l m hm) i j :=
    hRead _ (hGeom.1 l m hm).1
  have oldFresh (b : AddressChoice H.vertices) (hb : legalChoice D T b) :
      taggedSecondSelectedMoment D (A.oldFresh l b) e F = taggedRawFour D (A.oldFresh l b) i j := by
    obtain ⟨_,_,hFirst,_,_,_⟩ := hGeom.2.1 l b hb
    exact hRead _ hFirst
  have h := taggedFixedOld_emptyChildRanking hρ A hGeom l q c hc hl e
    (outsideChildEmbedding_spec T c) F
  dsimp only at h ⊢
  simp only [oldPair, oldFresh (.inl q) trivial] at h
  have hRank : (∫ b, if onAncestry H.skeleton c (choiceAddress D H.skeleton b).1 then
      taggedSecondSelectedMoment D (A.oldFresh l b) e F else 0 ∂addressRankMeasure D H.skeleton) =
    (∫ b, if onAncestry H.skeleton c (choiceAddress D H.skeleton b).1 then
      taggedRawFour D (A.oldFresh l b) i j else 0 ∂addressRankMeasure D H.skeleton) := by
    apply integral_congr_ae
    filter_upwards [rank_ae_legal D T] with b hb
    by_cases h : onAncestry H.skeleton c (choiceAddress D H.skeleton b).1 <;> simp [h,oldFresh b hb]
  rw [hRank] at h
  exact h

private theorem rawEmptySecond_fixedFresh {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q c : Fin (H.vertices+1)) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (hi : ¬onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : ¬onAncestry H.skeleton c (H.skeleton.terminal j))
    (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a)
    (hA : ¬onAncestry H.skeleton c (choiceAddress D H.skeleton a).1) :
    let T := H.skeleton
    (∑ m : Fin k, if onAncestry T c (T.terminal m) then taggedRawFour D (A.oldFresh m a) i j else 0) -
      (∫ b, if onAncestry T c (choiceAddress D T b).1 then
        taggedRawFour D (A.separate a b) i j else 0 ∂addressRankMeasure D T) =
      cdf D (T.level q) * taggedRawFour D (A.separate a (.inl q)) i j := by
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
  have h := taggedFixedFresh_emptyChildRanking hρ A hGeom q c hc a ha hA e
    (outsideChildEmbedding_spec T c) F
  dsimp only at h ⊢
  simpa only [hFirst,hFlip] using h

theorem taggedChildPairFour_eq_of_empty_second {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q d c : Fin (H.vertices+1))
    (hd : d ∈ taggedVertexChildren H.skeleton q) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (hne : d ≠ c)
    (hi : ¬onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : ¬onAncestry H.skeleton c (H.skeleton.terminal j)) :
    taggedChildPairFour A i j q d c =
      cdf D (H.skeleton.level q) * taggedChildVertexFour A i j q d := by
  let T := H.skeleton
  let ω := addressRankMeasure D T
  let cdfq := cdf D (T.level q)
  let L := taggedCurrentCutComponent A i j q (some d,some c)
  let R := taggedCurrentCutComponent A i j q (some c,some d)
  let M := fun l : Fin k => if onAncestry T d (T.terminal l) then
    taggedRawFour D (A.oldFresh l (.inl q)) i j else 0
  let N := fun a : AddressChoice H.vertices => if onAncestry T d (choiceAddress D T a).1 then
    taggedRawFour D (A.separate a (.inl q)) i j else 0
  have outside {a : Fin (H.vertices+1)} (ha : onAncestry T d a) : ¬onAncestry T c a :=
    fun h => hne (child_unique T (show d ∈ children T q from hd) (show c ∈ children T q from hc) ha h)
  have hOld (l : Fin k) :
      (∑ m : Fin k, if h : l ≠ m then L (.oldPair l m h) else 0) -
        (∫ b, L (.oldFresh l b) ∂ω) = cdfq * M l := by
    by_cases hl : onAncestry H.skeleton d (H.skeleton.terminal l)
    · have h := rawEmptySecond_fixedOld hρ A hGeom i j l q c hc hi hj (outside hl)
      dsimp only at h
      simpa [L,M,T,cdfq,taggedCurrentCutComponent,taggedInCutPart,WithinMove.apply,hl] using h
    · simp [L,M,T,cdfq,taggedCurrentCutComponent,taggedInCutPart,hl]
  have hNew : ∀ᵐ a ∂ω, (∑ m : Fin k, R (.oldFresh m a)) -
      (∫ b, L (.separate a b) ∂ω) = cdfq * N a := by
    filter_upwards [rank_ae_legal D T] with a ha
    by_cases hA : onAncestry H.skeleton d (choiceAddress D H.skeleton a).1
    · have h := rawEmptySecond_fixedFresh hρ A hGeom i j q c hc hi hj a ha (outside hA)
      dsimp only at h
      simpa [L,R,N,T,cdfq,taggedCurrentCutComponent,taggedInCutPart,WithinMove.apply,hA] using h
    · simp [L,R,N,T,cdfq,taggedCurrentCutComponent,taggedInCutPart,hA]
  have hSum := Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hOld l)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hSum
  have hI := integral_congr_ae hNew
  have hL := rawCutComponent_integrable hρ A hGeom i j q (some d,some c)
  have hR := rawCutComponent_integrable hρ A hGeom i j q (some c,some d)
  have hs : Integrable (fun a => ∑ m : Fin k, R (.oldFresh m a)) ω :=
    integrable_finsetSum _ (fun m _ => hR.1 m)
  have hv : Integrable (fun a => ∫ b, L (.separate a b) ∂ω) ω := hL.2.1.2
  rw [integral_sub hs hv,integral_finsetSum _ (fun m _ => hR.1 m),integral_const_mul] at hI
  change (∑ l : Fin k, ∑ m : Fin k, if h : l ≠ m then L (.oldPair l m h) else 0) -
    (∑ l : Fin k, ∫ a, L (.oldFresh l a) ∂ω) -
    (∑ m : Fin k, ∫ a, R (.oldFresh m a) ∂ω) +
    (∫ a, ∫ b, L (.separate a b) ∂ω ∂ω) =
    cdfq * ((∑ l : Fin k, M l) - ∫ a, N a ∂ω)
  linear_combination hSum - hI

end SKUpper.Route
