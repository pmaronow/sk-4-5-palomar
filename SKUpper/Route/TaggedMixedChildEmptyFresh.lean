module
public import SKUpper.Route.TaggedMixedChildTransport
public import SKUpper.Route.TaggedMixedChildAddressTransport
import all SKUpper.Route.TaggedMixedChildCommon
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SKUpper.Route

open private addressMeet_comm from SKUpper.Route.TaggedMixedChildCommon
open private rank_ae_legal from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private freshExit_old_pairMeet freshExit_pairMeet located_meet pairMeet_keep nativeMeet_comm
    from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

def taggedTwoEndpointMoment {k n : ℕ} (D : Trial) {H : HistoryTree k}
    (B : AddressedAppend H) (a b : Fin B.arity) (e : Fin n ↪ Fin k)
    (F : (Fin (n+2) → Configuration 1) → ℝ) : ℝ :=
  taggedScalarSpinMoment D B.after.original
    (fun σ => F (Fin.cases (σ a) (Fin.cases (σ b) (σ ∘ B.keep.spin ∘ e))))

private def twoEndpointSelection {k n : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (a b : Fin B.arity) (e : Fin n ↪ Fin k)
    (hab : a ≠ b) (ha : ∀ j, B.keep.spin (e j) ≠ a) (hb : ∀ j, B.keep.spin (e j) ≠ b) :
    Fin (n+2) ↪ Fin B.arity := by
  refine ⟨Fin.cases a (Fin.cases b (B.keep.spin ∘ e)),?_⟩
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (hab hij).elim
      | succ j => exact (ha j hij.symm).elim
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero => exact (hab hij.symm).elim
      | succ i => exact (ha i hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact (hb j hij.symm).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (hb i hij).elim
        | succ j =>
          exact congrArg (fun i : Fin n => i.succ.succ) (e.injective (B.keep.spin_injective hij))

private theorem twoEndpointMoment_meets {D : Trial} {k n : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (B C : AddressedAppend H)
    (a b : Fin B.arity) (c d : Fin C.arity) (e : Fin n ↪ Fin k)
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : ∀ j, B.keep.spin (e j) ≠ a) (hb : ∀ j, B.keep.spin (e j) ≠ b)
    (hc : ∀ j, C.keep.spin (e j) ≠ c) (hd : ∀ j, C.keep.spin (e j) ≠ d)
    (hAB : pairMeet B.after.original (a,b) = pairMeet C.after.original (c,d))
    (hA : ∀ j, pairMeet B.after.original (B.keep.spin (e j),a) =
      pairMeet C.after.original (C.keep.spin (e j),c))
    (hB : ∀ j, pairMeet B.after.original (B.keep.spin (e j),b) =
      pairMeet C.after.original (C.keep.spin (e j),d))
    (F : (Fin (n+2) → Configuration 1) → ℝ) :
    taggedTwoEndpointMoment D B a b e F = taggedTwoEndpointMoment D C c d e F := by
  let f := twoEndpointSelection B a b e hab ha hb
  let g := twoEndpointSelection C c d e hcd hc hd
  let same := sameOriginalTerminal_of_contraction
  have diag {r : ℕ} (G : OriginalTree r) (i : Fin r) : pairMeet G (i,i) = 1 := by
    simp [pairMeet, meetLevel, observationCommonLevel_self, G.schedule.2.1]
  have flip {i j : Fin B.arity} {p q : Fin C.arity}
      (h : pairMeet B.after.original (i,j) = pairMeet C.after.original (p,q)) :
      pairMeet B.after.original (j,i) = pairMeet C.after.original (q,p) :=
    (nativeMeet_comm same B.after _ _).trans (h.trans (nativeMeet_comm same C.after _ _))
  have hMeet (i j : Fin (n+2)) :
      pairMeet B.after.original (f i,f j) = pairMeet C.after.original (g i,g j) := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (diag _ a).trans (diag _ c).symm
      | succ j =>
        cases j using Fin.cases with
        | zero => exact hAB
        | succ j => exact flip (hA j)
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact flip hAB
        | succ j =>
          cases j using Fin.cases with
          | zero => exact (diag _ b).trans (diag _ d).symm
          | succ j => exact flip (hB j)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact hA i
        | succ j =>
          cases j using Fin.cases with
          | zero => exact hB i
          | succ j => exact (pairMeet_keep same B _ _).trans (pairMeet_keep same C _ _).symm
  have h := taggedScalarSelectedMoment_congr_of_meets D hρ B.after.original C.after.original
    f g (Nat.succ_pos (n+1)) hMeet F
  have hRead (V : AddressedAppend H) {a b : Fin V.arity} (hab : a ≠ b)
      (ha : ∀ j, V.keep.spin (e j) ≠ a) (hb : ∀ j, V.keep.spin (e j) ≠ b)
      (σ : Fin V.arity → Configuration 1) :
      σ ∘ twoEndpointSelection V a b e hab ha hb =
        Fin.cases (σ a) (Fin.cases (σ b) (σ ∘ V.keep.spin ∘ e)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases <;> rfl
  simpa only [taggedTwoEndpointMoment, f, g, hRead] using h

private theorem rankedAddress_legal {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    {b : AddressChoice v} (hb : legalChoice D T b) : legalAddress T (choiceAddress D T b) := by
  cases b with
  | inl _ => exact Or.inl rfl
  | inr _ => exact hb.2

theorem taggedSeparate_replaceEmptyChild {D : Trial} {k n : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (q c : Fin (H.vertices+1)) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (a b : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a)
    (hb : legalChoice D H.skeleton b)
    (hA : ¬onAncestry H.skeleton c (choiceAddress D H.skeleton a).1)
    (hB : onAncestry H.skeleton c (choiceAddress D H.skeleton b).1)
    (e : Fin n ↪ Fin k) (hOutside : ∀ j, ¬onAncestry H.skeleton c (H.skeleton.terminal (e j)))
    (F : (Fin (n+2) → Configuration 1) → ℝ) :
    let B := A.separate a b
    let C := A.separate a (Sum.inl q)
    taggedTwoEndpointMoment D B B.first B.second e F =
      taggedTwoEndpointMoment D C C.first C.second e F := by
  let T := H.skeleton
  let B := A.separate a b
  let C := A.separate a (Sum.inl q)
  let x := choiceAddress D T a
  let y := choiceAddress D T b
  let z : TreeAddress H.vertices := (q,T.level q)
  let same := sameOriginalTerminal_of_contraction
  have hx : legalAddress T x := rankedAddress_legal ha
  have hy : legalAddress T y := rankedAddress_legal hb
  have hz : legalAddress T z := Or.inl rfl
  obtain ⟨r,s,hr,hs,hBX,hBY,hBD,_,_⟩ := hGeom.2.2.1 a b ha hb
  obtain ⟨p,t,hp,ht,hCX,hCZ,hCD,_,_⟩ := hGeom.2.2.1 a (Sum.inl q) ha trivial
  have outer : addressMeet T x y = addressMeet T x z := by
    rw [addressMeet_comm T x y, taggedAddressMeet_outsideChild T q c hc x y hx hA hB,
      addressMeet_comm T]
  have hTested B₀ u v (hu : Located B₀ x u) {w : TreeAddress H.vertices}
      (hw : legalAddress T w) (hv : Located B₀ w v)
      (hF : FreshExit B₀ u B₀.first) (hS : FreshExit B₀ v B₀.second)
      (hD : DistinctExitFields B₀ u v) :
      pairMeet B₀.after.original (B₀.first,B₀.second) = addressMeet T x w :=
    (freshExit_pairMeet same B₀ u v hF hS hD).trans (located_meet B₀ _ _ hx hw u v hu hv)
  have hPair : pairMeet B.after.original (B.first,B.second) =
      pairMeet C.after.original (C.first,C.second) :=
    (hTested B r s hr hy hs hBX hBY hBD).trans
      (outer.trans (hTested C p t hp hz ht hCX hCZ hCD).symm)
  have hKeep j : pairMeet B.after.original (B.keep.spin (e j),B.first) =
      pairMeet C.after.original (C.keep.spin (e j),C.first) :=
    (freshExit_old_pairMeet same B _ hx r hr B.first hBX (e j)).trans
      (freshExit_old_pairMeet same C _ hx p hp C.first hCX (e j)).symm
  have hMove j : pairMeet B.after.original (B.keep.spin (e j),B.second) =
      pairMeet C.after.original (C.keep.spin (e j),C.second) := by
    have hJ : legalAddress T (T.terminal (e j),1) := Or.inl (T.ends (e j)).symm
    calc
      _ = addressMeet T (T.terminal (e j),1) y :=
        freshExit_old_pairMeet same B _ hy s hs B.second hBY (e j)
      _ = addressMeet T (T.terminal (e j),1) z := by
        rw [addressMeet_comm T (T.terminal (e j),1) y,
          taggedAddressMeet_outsideChild T q c hc _ y hJ (hOutside j) hB, addressMeet_comm T]
      _ = _ := (freshExit_old_pairMeet same C _ hz t ht C.second hCZ (e j)).symm
  exact twoEndpointMoment_meets hρ B C B.first B.second C.first C.second e B.distinct C.distinct
    (fun j => hBX.1 (e j)) (fun j => hBY.1 (e j)) (fun j => hCX.1 (e j)) (fun j => hCZ.1 (e j))
    hPair hKeep hMove F

theorem taggedOldFresh_replaceOldInEmptyChild {D : Trial} {k n : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (q c : Fin (H.vertices+1)) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a)
    (hA : ¬onAncestry H.skeleton c (choiceAddress D H.skeleton a).1)
    (j : Fin k) (hJ : onAncestry H.skeleton c (H.skeleton.terminal j))
    (e : Fin n ↪ Fin k) (hOutside : ∀ i, ¬onAncestry H.skeleton c (H.skeleton.terminal (e i)))
    (F : (Fin (n+2) → Configuration 1) → ℝ) :
    let B := A.oldFresh j a
    let C := A.separate a (Sum.inl q)
    taggedTwoEndpointMoment D B B.second B.first e F =
      taggedTwoEndpointMoment D C C.first C.second e F := by
  let T := H.skeleton
  let B := A.oldFresh j a
  let C := A.separate a (Sum.inl q)
  let x := choiceAddress D T a
  let y : TreeAddress H.vertices := (T.terminal j,1)
  let z : TreeAddress H.vertices := (q,T.level q)
  let same := sameOriginalTerminal_of_contraction
  have hx : legalAddress T x := rankedAddress_legal ha
  have hz : legalAddress T z := Or.inl rfl
  obtain ⟨r,hr,hJ₀,hBX,_,_⟩ := hGeom.2.1 j a ha
  obtain ⟨p,t,hp,ht,hCX,hCZ,hCD,_,_⟩ := hGeom.2.2.1 a (Sum.inl q) ha trivial
  have hPair : pairMeet B.after.original (B.second,B.first) =
      pairMeet C.after.original (C.first,C.second) := by
    calc
      _ = pairMeet B.after.original (B.first,B.second) := nativeMeet_comm same B.after _ _
      _ = pairMeet B.after.original (B.keep.spin j,B.second) :=
        congrArg (fun l => pairMeet B.after.original (l,B.second)) hJ₀
      _ = addressMeet T y x := freshExit_old_pairMeet same B _ hx r hr B.second hBX j
      _ = addressMeet T z x := taggedAddressMeet_outsideChild T q c hc x y hx hA hJ
      _ = addressMeet T x z := addressMeet_comm T _ _
      _ = _ := ((freshExit_pairMeet same C p t hCX hCZ hCD).trans
        (located_meet C _ _ hx hz p t hp ht)).symm
  have hKeep i : pairMeet B.after.original (B.keep.spin (e i),B.second) =
      pairMeet C.after.original (C.keep.spin (e i),C.first) :=
    (freshExit_old_pairMeet same B _ hx r hr B.second hBX (e i)).trans
      (freshExit_old_pairMeet same C _ hx p hp C.first hCX (e i)).symm
  have hMove i : pairMeet B.after.original (B.keep.spin (e i),B.first) =
      pairMeet C.after.original (C.keep.spin (e i),C.second) := by
    have hI : legalAddress T (T.terminal (e i),1) := Or.inl (T.ends (e i)).symm
    calc
      _ = pairMeet B.after.original (B.keep.spin (e i),B.keep.spin j) :=
        congrArg (fun l => pairMeet B.after.original (B.keep.spin (e i),l)) hJ₀
      _ = pairMeet H.original (e i,j) := pairMeet_keep same B (e i) j
      _ = addressMeet T (T.terminal (e i),1) y :=
        same H.vertices k T H.original ⟨H.contraction⟩ (e i) j
      _ = addressMeet T (T.terminal (e i),1) z := by
        rw [addressMeet_comm T (T.terminal (e i),1) y,
          taggedAddressMeet_outsideChild T q c hc _ y hI (hOutside i) hJ, addressMeet_comm T]
      _ = _ := (freshExit_old_pairMeet same C _ hz t ht C.second hCZ (e i)).symm
  have hOld (i : Fin n) : B.keep.spin (e i) ≠ B.first := by
    intro eq
    have he := B.keep.spin_injective (eq.trans hJ₀)
    exact hOutside i (he ▸ hJ)
  exact twoEndpointMoment_meets hρ B C B.second B.first C.first C.second e
    (Ne.symm B.distinct) C.distinct (fun i => hBX.1 (e i)) hOld
    (fun i => hCX.1 (e i)) (fun i => hCZ.1 (e i)) hPair hKeep hMove F

theorem taggedFixedFresh_emptyChildRanking {D : Trial} {k n : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (q c : Fin (H.vertices+1)) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a)
    (hA : ¬onAncestry H.skeleton c (choiceAddress D H.skeleton a).1)
    (e : Fin n ↪ Fin k) (hOutside : ∀ i, ¬onAncestry H.skeleton c (H.skeleton.terminal (e i)))
    (F : (Fin (n+2) → Configuration 1) → ℝ) :
    let T := H.skeleton
    let C := A.separate a (Sum.inl q)
    (∑ j : Fin k, if onAncestry T c (T.terminal j) then
      let B := A.oldFresh j a
      taggedTwoEndpointMoment D B B.second B.first e F else 0) -
    (∫ b, if onAncestry T c (choiceAddress D T b).1 then
      let B := A.separate a b
      taggedTwoEndpointMoment D B B.first B.second e F else 0 ∂addressRankMeasure D T) =
    cdf D (T.level q) * taggedTwoEndpointMoment D C C.first C.second e F := by
  let T := H.skeleton
  let oldRead := fun j : Fin k => let B := A.oldFresh j a
    taggedTwoEndpointMoment D B B.second B.first e F
  let newRead := fun b : AddressChoice H.vertices => let B := A.separate a b
    taggedTwoEndpointMoment D B B.first B.second e F
  let S := newRead (Sum.inl q)
  let E := fun z : TreeAddress H.vertices => if onAncestry T c z.1 then (1 : ℝ) else 0
  have hParent : c ≠ 0 ∧ T.parent c = q := by simpa [T,taggedVertexChildren] using hc
  have hOld (j : Fin k) : (if onAncestry T c (T.terminal j) then oldRead j else 0) =
      S * E (T.terminal j,1) := by
    by_cases h : onAncestry T c (T.terminal j)
    · simp only [h,ite_true,E,mul_one]
      exact taggedOldFresh_replaceOldInEmptyChild hρ A hGeom q c hc a ha hA j h e hOutside F
    · simp [E,h]
  have hRank : ∀ᵐ b ∂addressRankMeasure D T,
      (if onAncestry T c (choiceAddress D T b).1 then newRead b else 0) =
        S * E (choiceAddress D T b) := by
    filter_upwards [rank_ae_legal D T] with b hb
    by_cases h : onAncestry T c (choiceAddress D T b).1
    · simp only [h,ite_true,E,mul_one]
      exact taggedSeparate_replaceEmptyChild hρ A hGeom q c hc a b ha hb hA h e hOutside F
    · simp [E,h]
  have hMass := taggedChildAddressDifference D T c hParent.1
  change (∑ j : Fin k, E (T.terminal j,1)) -
      (∫ b, E (choiceAddress D T b) ∂addressRankMeasure D T) =
      cdf D (T.level (T.parent c)) at hMass
  dsimp only
  calc
    _ = (∑ j : Fin k, S * E (T.terminal j,1)) -
        (∫ b, S * E (choiceAddress D T b) ∂addressRankMeasure D T) :=
      congrArg₂ (· - ·) (Finset.sum_congr rfl (fun j _ => hOld j)) (integral_congr_ae hRank)
    _ = S * ((∑ j : Fin k, E (T.terminal j,1)) -
        (∫ b, E (choiceAddress D T b) ∂addressRankMeasure D T)) := by
      rw [← Finset.mul_sum, integral_const_mul, ← mul_sub]
    _ = _ := by
      rw [hMass,hParent.2]
      exact mul_comm _ _

end SKUpper.Route
