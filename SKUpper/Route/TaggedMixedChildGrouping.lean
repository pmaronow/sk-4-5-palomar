module
public import SKUpper.Route.TaggedMixedChildRankSections
public import SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Route.TaggedMixedChildRankSections
import all SKUpper.Route.TaggedMixedChildCuts
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Assemblies.III.PairedSignedPartition
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SKUpper.Route
open TaggedDisconnectedV3
open private withinMoveIntegral_congr_legal from SKUpper.Assemblies.III.TaggedDisconnectedV3
open private ProtectedReuseChoiceV2.withinMoveIntegral_finsetSum from SKUpper.Assemblies.III.PairedSignedPartition
open private taggedCutPairs_mem taggedCutPartSet_none from SKUpper.Route.TaggedMixedChildPlacement

def taggedCurrentCutComponent {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (i j : Fin k) (q : Fin (H.vertices+1))
    (p : Option (Fin (H.vertices+1)) × Option (Fin (H.vertices+1)))
    (v : WithinMove H.vertices k) : ℝ :=
  let T := H.skeleton
  let inside := fun a b => taggedInCutPart T q p.1 a ∧ taggedInCutPart T q p.2 b
  let addr := choiceAddress D T
  let f := taggedRawFour D (v.apply A) i j
  match v with
  | .oldPair l m _ => if inside (T.terminal l,1) (T.terminal m,1) then f else 0
  | .oldFresh l b => if inside (T.terminal l,1) (addr b) then f else 0
  | .separate a b => if inside (addr a) (addr b) then f else 0
  | .same b => if p = (none,none) ∧ addr b = (q,T.level q) then f else 0
  | .branch _ _ => 0

private theorem rawCutComponent_integrable {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q : Fin (H.vertices+1))
    (p : Option (Fin (H.vertices+1)) × Option (Fin (H.vertices+1))) :
    ProtectedReuseChoiceV2.WithinMoveIntegrable (D := D) H (taggedCurrentCutComponent A i j q p) := by
  let T := H.skeleton
  let ω := addressRankMeasure D T
  let _ := Marked.finite_addressRankMeasure D T
  let R (t : Option (Fin (H.vertices+1))) : Set (AddressChoice H.vertices) :=
    {a | taggedInCutPart T q t (choiceAddress D T a)}
  have hR (t : Option (Fin (H.vertices+1))) : MeasurableSet (R t) :=
    measurableSet_taggedRankCutPart T q t
  have hi := taggedRawFour_withinMoveIntegrable hρ A hGeom i j
  have hProd : Integrable
      (fun z : AddressChoice H.vertices × AddressChoice H.vertices =>
        taggedCurrentCutComponent A i j q p (.separate z.1 z.2)) (ω.prod ω) := by
    have h := (taggedRawFour_separate_integrable hρ A hGeom i j).indicator
      ((measurable_fst (hR p.1)).inter (measurable_snd (hR p.2)))
    apply h.congr
    refine .of_forall fun z => ?_
    rw [Set.indicator_apply]
    simp only [Set.mem_inter_iff,Set.mem_preimage,R,taggedCurrentCutComponent]
    by_cases he : taggedInCutPart H.skeleton q p.1 (choiceAddress D H.skeleton z.1) ∧
        taggedInCutPart H.skeleton q p.2 (choiceAddress D H.skeleton z.2) <;>
      simp [T,he,WithinMove.apply]
  refine ⟨?_,⟨hProd.prod_right_ae,hProd.integral_prod_left⟩,?_,⟨?_,?_⟩⟩
  · intro l
    by_cases h : taggedInCutPart H.skeleton q p.1 (H.skeleton.terminal l,1)
    · apply ((hi.1 l).indicator (hR p.2)).congr
      refine .of_forall fun b => ?_
      rw [Set.indicator_apply]
      simp only [taggedCurrentCutComponent,h,true_and,Set.mem_ofPred_eq,R]
      by_cases hb : taggedInCutPart H.skeleton q p.2 (choiceAddress D H.skeleton b) <;>
        simp [T,hb]
    · have hZ (b : AddressChoice H.vertices) : taggedCurrentCutComponent A i j q p
          (.oldFresh l b) = 0 := by simp [taggedCurrentCutComponent,h]
      simp only [hZ]
      exact integrable_zero _ _ _
  · by_cases h : p = (none,none)
    · have this := (hi.2.2.1).indicator (hR none)
      apply this.congr
      exact .of_forall fun b => by
        by_cases he : choiceAddress D H.skeleton b = (q,H.skeleton.level q)
        · have hb : b ∈ R none := he
          simp [Set.indicator_of_mem hb,taggedCurrentCutComponent,h,he]
        · have hb : b ∉ R none := he
          simp [Set.indicator_of_notMem hb,taggedCurrentCutComponent,h,he]
    · simp only [taggedCurrentCutComponent,h,false_and,ite_false,mul_zero]
      exact integrable_zero _ _ _
  · exact Filter.Eventually.of_forall fun a => by simp [taggedCurrentCutComponent]
  · simp [taggedCurrentCutComponent]

private theorem taggedFour_eq_cutComponent_sum {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q : Fin (H.vertices+1)) (hq : UniqueOriginalCut H q)
    (hs : H.skeleton.level q ∈ physicalInterior)
    (v : WithinMove H.vertices k) (hv : legalWithinMove D H v) :
    taggedSecondFourSpin D (v.apply A) i j (H.skeleton.level q) =
      ∑ p ∈ taggedCutPairs H.skeleton q, taggedCurrentCutComponent A i j q p v := by
  let T := H.skeleton
  have hCut : atOriginalTag (v.apply A).after ((v.apply A).first,(v.apply A).second)
      (H.skeleton.level q) ↔ taggedCurrentMoveAtCut (D := D) H q v :=
    taggedCurrentMoveAtCut_iff A hGeom q hq hs v hv
  have hRaw : taggedSecondFourSpin D (v.apply A) i j (H.skeleton.level q) =
      if atOriginalTag (v.apply A).after ((v.apply A).first,(v.apply A).second)
        (H.skeleton.level q) then taggedRawFour D (v.apply A) i j else 0 := by
    by_cases ht : atOriginalTag (v.apply A).after ((v.apply A).first,(v.apply A).second)
        (H.skeleton.level q) <;>
      simp [taggedSecondFourSpin,taggedRawFour,ht]
  rw [hRaw,hCut]
  have hOld (l : Fin k) : legalAddress T (T.terminal l,1) := Or.inl (T.ends l).symm
  have hRank (a : AddressChoice H.vertices) (ha : legalChoice D T a) :
      legalAddress T (choiceAddress D T a) := by cases a with
      | inl _ => exact Or.inl rfl
      | inr _ => exact ha.2
  cases v with
  | oldPair l m h =>
    exact taggedAddressCut_eq_cutPairSum T q _ _ (hOld l) (hOld m)
      (taggedRawFour D (A.oldPair l m h) i j)
  | oldFresh l b =>
    exact taggedAddressCut_eq_cutPairSum T q _ _ (hOld l) (hRank b hv)
      (taggedRawFour D (A.oldFresh l b) i j)
  | separate a b =>
    exact taggedAddressCut_eq_cutPairSum T q _ _ (hRank a hv.1) (hRank b hv.2)
      (taggedRawFour D (A.separate a b) i j)
  | same b =>
    have hp : (none,none) ∈ taggedCutPairs T q :=
      (taggedCutPairs_mem T q _).2
        ⟨taggedCutPartSet_none T q,taggedCutPartSet_none T q,Or.inl rfl⟩
    rw [Finset.sum_eq_single_of_mem (none,none) hp]
    · simp [taggedCurrentCutComponent,taggedCurrentMoveAtCut]
    · intro r _ hr
      simp [taggedCurrentCutComponent,hr]
  | branch b w =>
    simp [taggedCurrentCutComponent,taggedCurrentMoveAtCut]

theorem taggedFourthMoment_withinMove_eq_cutComponent_sum {D : Trial} (hρ : 0 < D.ρ)
    {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q : Fin (H.vertices+1)) (hq : UniqueOriginalCut H q)
    (hs : H.skeleton.level q ∈ physicalInterior) :
    withinMoveIntegral (D := D) H
      (fun v => taggedSecondFourSpin D (v.apply A) i j (H.skeleton.level q)) =
      ∑ p ∈ taggedCutPairs H.skeleton q, withinMoveIntegral (D := D) H
        (taggedCurrentCutComponent A i j q p) := by
  rw [← ProtectedReuseChoiceV2.withinMoveIntegral_finsetSum H _ _
    (fun p _ => rawCutComponent_integrable hρ A hGeom i j q p)]
  exact TaggedDisconnectedV3.withinMoveIntegral_congr_legal D H (Nat.zero_lt_of_lt i.isLt)
    (taggedFour_eq_cutComponent_sum A hGeom i j q hq hs)

end SKUpper.Route
