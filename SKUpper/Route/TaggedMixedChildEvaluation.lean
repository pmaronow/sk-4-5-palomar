module
public import SKUpper.Route.TaggedMixedChildOccupiedReceiver
public import SKUpper.Route.TaggedMixedChildRetainedCut
public import SKUpper.Route.TaggedMixedChildOccupiedVertex
public import SKUpper.Route.TaggedMixedChildCutValue
public import SKUpper.Route.TaggedMixedChildActiveMasks
import all SKUpper.Route.TaggedMixedChildRankSections
import all SKUpper.Route.TaggedMixedChildVertexRows
import all SKUpper.Route.TaggedMixedChildElimination
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

namespace SKUpper.Route
open private children child_unique from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

private theorem rawFour_retained_swap {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) (i j : Fin k) :
    taggedRawFour D A i j = taggedRawFour D A j i := by
  unfold taggedRawFour
  congr 1
  funext σ
  rw [mul_comm (Paper.spinSign (σ (A.keep.spin i) 0)) (Paper.spinSign (σ (A.keep.spin j) 0))]

private theorem childVertexFour_retained_swap {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (i j : Fin k) (q c : Fin (H.vertices+1)) :
    taggedChildVertexFour A i j q c = taggedChildVertexFour A j i q c := by
  unfold taggedChildVertexFour
  dsimp only
  simp_rw [rawFour_retained_swap (D := D) _ i j]

private theorem distinctChildSum_only_two {ι : Type} [DecidableEq ι]
    (C : Finset ι) (F : ι → ι → ℝ) (a b : ι)
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    (hZero : ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
      (i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b) → F i j = 0) :
    taggedDistinctChildSum C F = F a b + F b a := by
  let row := fun i => ∑ j ∈ C.erase i, F i j
  have hb' : b ∈ C.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have ha' : a ∈ C.erase b := Finset.mem_erase.mpr ⟨hab,ha⟩
  have hra : row a = F a b := by
    unfold row
    apply Finset.sum_eq_single_of_mem b hb'
    intro j hj hne
    exact hZero a ha j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm
      (Or.inr ⟨(Finset.mem_erase.mp hj).1,hne⟩)
  have hrb : row b = F b a := by
    unfold row
    apply Finset.sum_eq_single_of_mem a ha'
    intro j hj hne
    exact hZero b hb j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm
      (Or.inr ⟨hne,(Finset.mem_erase.mp hj).1⟩)
  have hRest : (∑ i ∈ (C.erase a).erase b, row i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hib,hi₁⟩ := Finset.mem_erase.mp hi
    obtain ⟨hia,hiC⟩ := Finset.mem_erase.mp hi₁
    unfold row
    apply Finset.sum_eq_zero
    intro j hj
    exact hZero i hiC j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm
      (Or.inl ⟨hia,hib⟩)
  change (∑ i ∈ C, row i) = _
  have h₁ : (∑ i ∈ C.erase a, row i) + row a = ∑ i ∈ C, row i :=
    Finset.sum_erase_add _ _ ha
  have h₂ : (∑ i ∈ (C.erase a).erase b, row i) + row b = ∑ i ∈ C.erase a, row i :=
    Finset.sum_erase_add _ _ hb'
  rw [← h₁,← h₂,hRest,hra,hrb]
  ring

theorem taggedFourthMoment_eq_mixedCutValue
    (pairScore : TaggedTwoOccupiedChildScoreStatement)
    {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (hij : i ≠ j)
    (q : Fin (H.vertices+1)) (hq : UniqueOriginalCut H q)
    (hs : H.skeleton.level q ∈ physicalInterior)
    (hAtom : (freeMeasure D) {H.skeleton.level q} = 0) :
    withinMoveIntegral (D := D) H (fun v => taggedSecondFourSpin D (v.apply A) i j (H.skeleton.level q)) =
      if atOriginalTag H (i,j) (H.skeleton.level q) then taggedMixedCutValue D (H.skeleton.level q) else 0 := by
  let T := H.skeleton
  let s := T.level q
  let C := taggedVertexChildren T q
  let c := cdf D s
  let μ := taggedCutPrefixLaw hρ s
  let L := taggedRetainedCutScore D s
  let M := taggedCutTerminalSquare D s
  let F := fun a b => taggedChildPairFour A i j q a b
  let G := fun a => taggedChildVertexFour A i j q a
  let B := taggedVertexPairFour A i j q
  by_cases hActive : atOriginalTag H (i,j) (H.skeleton.level q)
  · obtain ⟨a,ha,b,hb,hab,hI,hJ⟩ :=
      (taggedRetainedPair_atCut_iff A hGeom i j hij q hq hs).1 hActive
    have hCut : withinMoveIntegral (D := D) H
        (fun v => taggedSecondFourSpin D (v.apply A) i j s) =
      taggedDistinctChildSum C F - 2 * vertexCharge D T q * (∑ d ∈ C, G d) +
        (vertexCharge D T q ^ 2 + c * vertexCharge D T q) * B :=
      taggedFourthMoment_eq_nativeChildScores hρ A hGeom i j q hq hs hAtom
    rw [ite_eq_left hActive,hCut]
    rw [taggedCurrentChildren_centered D T q hs.2 hAtom F G B]
    let f := fun x y => F x y - c * G x - c * G y + c^2 * B
    change taggedDistinctChildSum C f = _
    have hZero (x : Fin (H.vertices+1)) (hx : x ∈ C) (hxa : x ≠ a) (hxb : x ≠ b) :
        G x = c * B ∧ ∀ y ∈ C, x ≠ y →
          F x y = c * G y ∧ F y x = c * G y := by
      have hx' : x ∈ children T q := hx
      have ha' : a ∈ children T q := ha
      have hb' : b ∈ children T q := hb
      have hix : ¬onAncestry T x (T.terminal i) := fun e => hxa (child_unique T hx' ha' e hI)
      have hjx : ¬onAncestry T x (T.terminal j) := fun e => hxb (child_unique T hx' hb' e hJ)
      refine ⟨taggedChildVertexFour_eq_of_empty hρ A hGeom i j q x hx hix hjx, ?_⟩
      intro y hy hxy
      have h := taggedChildPairFour_eq_of_empty_second hρ A hGeom i j q y x hy hx hxy.symm hix hjx
      exact ⟨(taggedChildPairFour_swap hρ A hGeom i j q x y).trans h,h⟩
    have hsupport (x : Fin (H.vertices+1)) (hx : x ∈ C) (y : Fin (H.vertices+1)) (hy : y ∈ C)
        (hxy : x ≠ y) (ho : (x ≠ a ∧ x ≠ b) ∨ (y ≠ a ∧ y ≠ b)) : f x y = 0 := by
      rcases ho with ⟨hxa,hxb⟩ | ⟨hya,hyb⟩
      · obtain ⟨hG,hF⟩ := hZero x hx hxa hxb
        dsimp only [f]
        rw [hG,(hF y hy hxy).1]
        ring
      · obtain ⟨hG,hF⟩ := hZero y hy hya hyb
        dsimp only [f]
        rw [hG,(hF x hx hxy.symm).2]
        ring
    rw [distinctChildSum_only_two C f a b ha hb hab hsupport]
    have hSym : f b a = f a b := by
      dsimp only [f,F]
      rw [taggedChildPairFour_swap hρ A hGeom i j q b a]
      ring
    rw [hSym]
    have hv : B = ∫ z, M z ^ 2 ∂μ :=
      taggedVertexPairFour_eq_occupied hρ A hGeom i j q a b hs.2 ha hb hab hI hJ
    have hGa : G a = ∫ z, L z * M z ∂μ := by
      change taggedChildVertexFour A i j q a = _
      rw [taggedChildVertexFour_eq_occupied hρ A hGeom i j q a b hs.2 ha hb hab hI hJ]
      apply integral_congr_ae
      exact .of_forall fun z => congrArg (· * M z)
        (taggedNativeRetainedChildFactor_eq_cutScore hρ T q a ha i hI z)
    have hGb : G b = ∫ z, L z * M z ∂μ := by
      change taggedChildVertexFour A i j q b = _
      rw [childVertexFour_retained_swap A i j q b,
        taggedChildVertexFour_eq_occupied hρ A hGeom j i q b a hs.2 hb ha hab.symm hJ hI]
      apply integral_congr_ae
      exact .of_forall fun z => congrArg (· * M z)
        (taggedNativeRetainedChildFactor_eq_cutScore hρ T q b hb j hJ z)
    have hFa : F a b = ∫ z, L z ^ 2 ∂μ := by
      have h := pairScore hρ A hGeom i j q a b hs.2 ha hb hab hI hJ
      dsimp only at h
      change taggedChildPairFour A i j q a b =
        ∫ z, L z ^ 2 ∂taggedCutPrefixLaw hρ s
      rw [h,taggedCutPrefixLaw_integral hρ s _ (taggedRetainedCutScore_sq_integrable hρ s)]
      apply integral_congr_ae
      refine .of_forall fun g => integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [taggedNativeRetainedChildFactor_eq_cutScore hρ H.skeleton q a ha i hI (g,x),
        taggedNativeRetainedChildFactor_eq_cutScore hρ H.skeleton q b hb j hJ (g,x),pow_two]
    dsimp only [f]
    have hValue := taggedMixedCutValue_eq_center_scores hρ s
    dsimp only at hValue
    rw [hFa,hGa,hGb,hv,hValue]
    ring
  · rw [ite_eq_right hActive]
    exact taggedFourthMoment_eq_zero_of_inactiveRetainedPair hρ A hGeom i j hij q hq hs hAtom hActive

theorem taggedMixedMomentsV3_of_cut_scores
    (hard : HardTrialGeometryStatement) (middle : MiddleTrialConstructionStatement)
    (cut : TaggedFirstActiveUniqueCutStatement) (pairScore : TaggedTwoOccupiedChildScoreStatement) :
    TaggedDisconnectedV3.MixedMomentsV3Statement :=
  taggedMixedMomentsV3_of_evaluatedCut hard middle cut taggedMixedCutValue
    (taggedFourthMoment_eq_mixedCutValue pairScore)

end SKUpper.Route
