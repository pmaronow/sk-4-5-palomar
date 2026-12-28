module
public import SKUpper.Route.TaggedMixedChildGrouping
public import SKUpper.Route.TaggedMixedChildStructural
public import SKUpper.Route.TaggedMixedChildSymmetry
import all SKUpper.Route.TaggedMixedChildGrouping
import all SKUpper.Route.TaggedMixedChildEmptyFresh
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Route.TaggedMixedChildRankSections
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SKUpper.Route

open private dropStrictFuture from SKUpper.Assemblies.III.TaggedEarlierV3
open private rank_ae_legal from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

def taggedVertexPairFour {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (i j : Fin k) (q : Fin (H.vertices+1)) : ℝ :=
  taggedRawFour D (A.separate (Sum.inl q) (Sum.inl q)) i j

def taggedChildVertexFour {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (i j : Fin k) (q c : Fin (H.vertices+1)) : ℝ :=
  let T := H.skeleton
  (∑ l : Fin k, if onAncestry T c (T.terminal l) then
    taggedRawFour D (A.oldFresh l (Sum.inl q)) i j else 0) -
    ∫ b, if onAncestry T c (choiceAddress D T b).1 then
      taggedRawFour D (A.separate b (Sum.inl q)) i j else 0 ∂addressRankMeasure D T

private theorem rawFour_common_eq_at_vertex {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q : Fin (H.vertices+1)) :
    taggedRawFour D (A.same (Sum.inl q)) i j = taggedVertexPairFour A i j q := by
  let e := Function.Embedding.refl (Fin k)
  let F (σ : Fin (k+2) → Configuration 1) :=
    (Paper.spinSign (σ i.succ.succ 0) * Paper.spinSign (σ j.succ.succ 0)) *
    (Paper.spinSign (σ 0 0) * Paper.spinSign (σ (Fin.succ 0) 0))
  exact taggedCommon_eq_separate_at_sameAddress hρ A hGeom (.inl q) (.inl q) (.inl q)
    trivial trivial trivial rfl rfl e F

private theorem noOld_at_cut_vertex {k : ℕ} {H : HistoryTree k}
    (q : Fin (H.vertices+1)) (hs : H.skeleton.level q < 1) (l : Fin k) :
    ¬taggedInCutPart H.skeleton q none (H.skeleton.terminal l,1) :=
  fun h => hs.ne (congrArg Prod.snd (show (H.skeleton.terminal l, (1 : Level)) =
    (q,H.skeleton.level q) from h)).symm

private theorem cutComponent_eq_current {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (i j : Fin k) (q : Fin (H.vertices+1))
    (p : Option (Fin (H.vertices+1)) × Option (Fin (H.vertices+1))) :
    withinMoveIntegral (D := D) H (taggedCurrentCutComponent A i j q p) =
      TaggedEarlierV3.oldAndCurrentIntegral (D := D) H (taggedCurrentCutComponent A i j q p) := by
  apply dropStrictFuture H (Nat.zero_lt_of_lt i.isLt)
  intro a ha
  exact Filter.Eventually.of_forall (fun _ _ _ => rfl)

theorem taggedCurrentCutComponent_vertexVertex {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q : Fin (H.vertices+1)) (hs : H.skeleton.level q < 1)
    (hAtom : (freeMeasure D) {H.skeleton.level q} = 0) :
    withinMoveIntegral (D := D) H (taggedCurrentCutComponent A i j q (none,none)) =
      ((vertexCharge D H.skeleton q)^2 +
        cdf D (H.skeleton.level q) * vertexCharge D H.skeleton q) *
      taggedVertexPairFour A i j q := by
  let T := H.skeleton
  let ℓ := vertexCharge D T q
  let v := (q,T.level q)
  let addr := choiceAddress D T
  let ω := addressRankMeasure D T
  let F := taggedCurrentCutComponent A i j q (none,none)
  have hOld (l : Fin k) : ¬taggedInCutPart H.skeleton q none (H.skeleton.terminal l,1) :=
    noOld_at_cut_vertex q hs l
  have hPair (l m : Fin k) (hne : l ≠ m) : F (.oldPair l m hne) = 0 := by
    simp [F,taggedCurrentCutComponent,hOld]
  have hOldFresh (l : Fin k) (b : AddressChoice H.vertices) : F (.oldFresh l b) = 0 := by
    simp [F,taggedCurrentCutComponent,hOld]
  have hInner (a : AddressChoice H.vertices) :
      (∫ b, F (.separate a b) ∂ω) =
        if addr a = v then ℓ * taggedRawFour D (A.separate a (Sum.inl q)) i j else 0 := by
    by_cases ha : choiceAddress D H.skeleton a = (q,H.skeleton.level q)
    · rw [ite_eq_left (show addr a = v from ha)]
      simp only [F,taggedCurrentCutComponent,taggedInCutPart,WithinMove.apply,ha,true_and]
      exact taggedRankIntegral_at_vertex T q hAtom
        (fun b => taggedRawFour D (A.separate a b) i j)
    · rw [ite_eq_right (show addr a ≠ v from ha)]
      simp [F,taggedCurrentCutComponent,taggedInCutPart,WithinMove.apply,ha]
  have hSeparate : (∫ a, ∫ b, F (.separate a b) ∂addressRankMeasure D H.skeleton
      ∂addressRankMeasure D H.skeleton) = ℓ ^ 2 * taggedVertexPairFour A i j q := by
    change (∫ a, ∫ b, F (.separate a b) ∂ω ∂ω) = _
    simp_rw [hInner]
    rw [taggedRankIntegral_at_vertex T q hAtom]
    change ℓ * (ℓ * taggedVertexPairFour A i j q) = _
    ring
  have hSame : (∫ b, cdf D (choiceAddress D H.skeleton b).2 * F (.same b)
      ∂addressRankMeasure D H.skeleton) = (cdf D (T.level q) * ℓ) * taggedVertexPairFour A i j q := by
    change (∫ b, cdf D (addr b).2 * F (.same b) ∂ω) = _
    calc
      _ = ∫ b, if addr b = v then
          cdf D (addr b).2 * taggedRawFour D (A.same b) i j else 0 ∂ω := by
        apply integral_congr_ae
        refine .of_forall fun b => ?_
        by_cases he : choiceAddress D H.skeleton b = (q,H.skeleton.level q)
        · simp [F,taggedCurrentCutComponent,WithinMove.apply,he,addr,v,T]
        · simp [F,taggedCurrentCutComponent,WithinMove.apply,he,addr,v,T]
      _ = _ := by
        rw [taggedRankIntegral_at_vertex T q hAtom]
        change ℓ * (cdf D (T.level q) * taggedRawFour D (A.same (.inl q)) i j) = _
        rw [rawFour_common_eq_at_vertex hρ A hGeom i j q]
        ring
  rw [cutComponent_eq_current A i j q]
  change TaggedEarlierV3.oldAndCurrentIntegral (D := D) H F = _
  simp [TaggedEarlierV3.oldAndCurrentIntegral,hPair,hOldFresh,hSeparate,hSame,ℓ,T,add_mul]

theorem taggedCurrentCutComponent_vertexChild {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q c : Fin (H.vertices+1)) (hs : H.skeleton.level q < 1)
    (hAtom : (freeMeasure D) {H.skeleton.level q} = 0) :
    withinMoveIntegral (D := D) H (taggedCurrentCutComponent A i j q (some c,none)) +
    withinMoveIntegral (D := D) H (taggedCurrentCutComponent A i j q (none,some c)) =
      -2 * vertexCharge D H.skeleton q * taggedChildVertexFour A i j q c := by
  let T := H.skeleton
  let ω := addressRankMeasure D T
  let ℓ := vertexCharge D T q
  let addr := choiceAddress D T
  let v := (q,T.level q)
  let L := taggedCurrentCutComponent A i j q (some c,none)
  let R := taggedCurrentCutComponent A i j q (none,some c)
  let leftOld := fun l : Fin k => if onAncestry T c (T.terminal l) then
    taggedRawFour D (A.oldFresh l (.inl q)) i j else 0
  let leftNew := fun a : AddressChoice H.vertices => if onAncestry T c (addr a).1 then
    taggedRawFour D (A.separate a (.inl q)) i j else 0
  have hOld (l : Fin k) : ¬taggedInCutPart H.skeleton q none (H.skeleton.terminal l,1) :=
    noOld_at_cut_vertex q hs l
  have hPairL (l m : Fin k) (h : l ≠ m) : L (.oldPair l m h) = 0 := by
    simp [L,taggedCurrentCutComponent,hOld]
  have hPairR (l m : Fin k) (h : l ≠ m) : R (.oldPair l m h) = 0 := by
    simp [R,taggedCurrentCutComponent,hOld]
  have hOldR (l : Fin k) (b : AddressChoice H.vertices) : R (.oldFresh l b) = 0 := by
    simp [R,taggedCurrentCutComponent,hOld]
  have hSameL (b : AddressChoice H.vertices) : L (.same b) = 0 := by
    simp [L,taggedCurrentCutComponent]
  have hSameR (b : AddressChoice H.vertices) : R (.same b) = 0 := by
    simp [R,taggedCurrentCutComponent]
  have hOldL (l : Fin k) : (∫ b, L (.oldFresh l b) ∂addressRankMeasure D H.skeleton) =
      ℓ * leftOld l := by
    by_cases h : onAncestry H.skeleton c (H.skeleton.terminal l)
    · simp only [L,taggedCurrentCutComponent,taggedInCutPart,WithinMove.apply,
        leftOld,T,h,ite_true,true_and]
      exact taggedRankIntegral_at_vertex T q hAtom (fun b => taggedRawFour D (A.oldFresh l b) i j)
    · simp [L,taggedCurrentCutComponent,taggedInCutPart,leftOld,T,h]
  have hSepL (a : AddressChoice H.vertices) :
      (∫ b, L (.separate a b) ∂addressRankMeasure D H.skeleton) = ℓ * leftNew a := by
    by_cases h : onAncestry H.skeleton c (choiceAddress D H.skeleton a).1
    · simp only [L,taggedCurrentCutComponent,taggedInCutPart,WithinMove.apply,
        leftNew,addr,T,h,ite_true,true_and]
      exact taggedRankIntegral_at_vertex T q hAtom (fun b => taggedRawFour D (A.separate a b) i j)
    · simp [L,taggedCurrentCutComponent,taggedInCutPart,leftNew,addr,T,h]
  have hSepR (a : AddressChoice H.vertices) :
      (∫ b, R (.separate a b) ∂ω) =
        if addr a = v then ∫ b,
          (if onAncestry T c (addr b).1 then taggedRawFour D (A.separate a b) i j else 0) ∂ω
        else 0 := by
    by_cases ha : choiceAddress D H.skeleton a = (q,H.skeleton.level q) <;>
      simp [R,taggedCurrentCutComponent,taggedInCutPart,WithinMove.apply,addr,T,v,ha]
  have hSepRtotal : (∫ a, ∫ b, R (.separate a b) ∂addressRankMeasure D H.skeleton
      ∂addressRankMeasure D H.skeleton) = ℓ * ∫ a, leftNew a ∂ω := by
    change (∫ a, ∫ b, R (.separate a b) ∂ω ∂ω) = _
    simp_rw [hSepR]
    rw [taggedRankIntegral_at_vertex T q hAtom]
    congr 1
    apply integral_congr_ae
    filter_upwards [rank_ae_legal D T] with a ha
    by_cases h : onAncestry T c (addr a).1
    · simp only [leftNew,h,ite_true]
      exact taggedRawFour_separate_swap hρ A hGeom i j (Sum.inl q) a trivial ha
    · simp [leftNew,h]
  rw [cutComponent_eq_current A i j q (some c,none), cutComponent_eq_current A i j q (none,some c)]
  change TaggedEarlierV3.oldAndCurrentIntegral (D := D) H L +
      TaggedEarlierV3.oldAndCurrentIntegral (D := D) H R =
    -2 * ℓ * ((∑ l : Fin k, leftOld l) - ∫ a, leftNew a ∂ω)
  simp [TaggedEarlierV3.oldAndCurrentIntegral,hPairL,hPairR,hOldR,hOldL,hSameL,hSameR,
    hSepL,hSepRtotal,← Finset.mul_sum,integral_const_mul]
  ring

end SKUpper.Route
