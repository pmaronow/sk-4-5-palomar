module
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSubtree
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

public section
noncomputable section

open MeasureTheory Set SKUpper.Marked
open scoped Classical BigOperators

namespace SKUpper.Route.EarlierFirstLaterSignedRows

open EarlierFirstLaterSubtree (KeptLaterSubtree kept_ancestry)
open EarlierFirstLaterRankLaw (laterRanks keepRank measurableSet_laterRanks laterRank_integral_eq_of_keptSubtree)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private def laterNames {v k : ℕ} (T : MarkedSkeleton v k) (late : Fin (v+1)) : Finset (Fin k) :=
  Finset.univ.filter fun i => onAncestry T late (T.terminal i)

def onLaterRows {D : Trial} {k : ℕ} (H : HistoryTree k) (late : Fin (H.vertices+1))
    (F : WithinMove H.vertices k → ℝ) : WithinMove H.vertices k → ℝ
  | u@(.oldPair i j _) => if i ∈ laterNames H.skeleton late ∧ j ∈ laterNames H.skeleton late then F u else 0
  | u@(.oldFresh i a) => if i ∈ laterNames H.skeleton late ∧ a ∈ laterRanks D H.skeleton late then F u else 0
  | u@(.separate a b) => if a ∈ laterRanks D H.skeleton late ∧ b ∈ laterRanks D H.skeleton late then F u else 0
  | u@(.same a) => if a ∈ laterRanks D H.skeleton late then F u else 0
  | .branch _ _ => 0

private def pairValue {v k : ℕ} (F : WithinMove v k → ℝ) (i j : Fin k) : ℝ :=
  if h : i ≠ j then F (.oldPair i j h) else 0

def laterCurrentIntegral {D : Trial} {k : ℕ} (H : HistoryTree k) (late : Fin (H.vertices+1))
    (F : WithinMove H.vertices k → ℝ) : ℝ :=
  let T := H.skeleton
  let names := laterNames T late
  let ν := (addressRankMeasure D T).restrict (laterRanks D T late)
  (∑ i ∈ names, ∑ j ∈ names, pairValue F i j) -
    2 * (∑ i ∈ names, ∫ a, F (.oldFresh i a) ∂ν) +
    (∫ a, ∫ b, F (.separate a b) ∂ν ∂ν) +
    (∫ a, cdf D (choiceAddress D T a).2 * F (.same a) ∂ν)

private theorem withinMoveIntegral_laterOnly {D : Trial} {k : ℕ}
    (H : HistoryTree k) (hk : 0 < k) (late : Fin (H.vertices+1))
    (F : WithinMove H.vertices k → ℝ) :
    withinMoveIntegral (D := D) H (onLaterRows (D := D) H late F) =
      laterCurrentIntegral (D := D) H late F := by
  let T := H.skeleton
  let names := laterNames T late
  let S := laterRanks D T late
  let μ := addressRankMeasure D T
  let ν := μ.restrict S
  let G := onLaterRows (D := D) H late F
  have hS : MeasurableSet S := measurableSet_laterRanks D T hk late
  have pair (i j : Fin k) : (if i = j then 0 else pairValue G i j) =
      if i ∈ names then (if j ∈ names then pairValue F i j else 0) else 0 := by
    by_cases hij : i = j <;> by_cases hi : i ∈ names <;> by_cases hj : j ∈ names <;>
      simp [G,onLaterRows,pairValue,hij,hi,hj,names,T]
  have hpairs : (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else pairValue G i j) =
      ∑ i ∈ names, ∑ j ∈ names, pairValue F i j := by
    simp_rw [pair]
    have hsum (i : Fin k) : (∑ j : Fin k, if i ∈ names then
        (if j ∈ names then pairValue F i j else 0) else 0) =
      if i ∈ names then ∑ j ∈ names, pairValue F i j else 0 := by
      by_cases hi : i ∈ names
      · simp only [ite_eq_left hi]
        unfold names laterNames
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun j _ => by simp)
      · simp [hi]
    simp_rw [hsum]
    unfold names laterNames
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by simp)
  have hfresh : (∑ i : Fin k, ∫ a, G (.oldFresh i a) ∂μ) =
      ∑ i ∈ names, ∫ a, F (.oldFresh i a) ∂ν := by
    change _ = ∑ i ∈ Finset.univ.filter (fun i => onAncestry T late (T.terminal i)), ∫ a, F (.oldFresh i a) ∂ν
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    change (∫ a, (if i ∈ names ∧ a ∈ S then F (.oldFresh i a) else 0) ∂μ) =
      if onAncestry T late (T.terminal i) then (∫ a, F (.oldFresh i a) ∂ν) else 0
    have hm : i ∈ names ↔ onAncestry T late (T.terminal i) := by simp [names,laterNames]
    simp only [hm]
    split_ifs with hi
    · simp only [hi,true_and]
      exact integral_indicator hS
    · simp [hi]
  have hsep (a : AddressChoice H.vertices) :
      (∫ b, G (.separate a b) ∂μ) = S.indicator (fun a => ∫ b, F (.separate a b) ∂ν) a := by
    change (∫ b, (if a ∈ S ∧ b ∈ S then F (.separate a b) else 0) ∂μ) = _
    by_cases ha : a ∈ S
    · simp only [ha,true_and,indicator_of_mem ha]
      exact integral_indicator hS
    · simp [ha]
  have hseparate : (∫ a, ∫ b, G (.separate a b) ∂μ ∂μ) = ∫ a, ∫ b, F (.separate a b) ∂ν ∂ν := by
    simp_rw [hsep]
    exact integral_indicator hS
  have hshared : (∫ a, cdf D (choiceAddress D T a).2 * G (.same a) ∂μ) =
      ∫ a, cdf D (choiceAddress D T a).2 * F (.same a) ∂ν := by
    have heq (a : AddressChoice H.vertices) : cdf D (choiceAddress D T a).2 * G (.same a) =
        S.indicator (fun a => cdf D (choiceAddress D T a).2 * F (.same a)) a := by
      by_cases ha : a ∈ S <;> simp [G,onLaterRows,ha,S,T]
    simp_rw [heq]
    exact integral_indicator hS
  change (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else pairValue G i j) -
    2 * (∑ i : Fin k, ∫ a, G (.oldFresh i a) ∂μ) +
    (∫ a, ∫ b, G (.separate a b) ∂μ ∂μ) +
    (∫ a, cdf D (choiceAddress D T a).2 * G (.same a) ∂μ) +
    (∫ a, ∫ _ in {w | (choiceAddress D T a).2 < freeQuantile D w}, (0 : ℝ) ∂freeRanks D.s ∂μ) +
    D.s * (∫ _, (0 : ℝ) ∂freeRanks D.s) = _
  rw [hpairs,hfresh,hseparate,hshared]
  simp only [integral_zero,mul_zero,add_zero]
  rfl

def keptMove {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) :
    WithinMove H.vertices k → WithinMove B.after.vertices B.arity
  | .oldPair i j ne => .oldPair (B.keep.spin i) (B.keep.spin j) (fun h => ne (B.keep.spin_injective h))
  | .oldFresh i a => .oldFresh (B.keep.spin i) (keepRank B a)
  | .separate a b => .separate (keepRank B a) (keepRank B b)
  | .same a => .same (keepRank B a)
  | .branch a w => .branch (keepRank B a) w

private theorem laterNames_eq_map {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {late : Fin (H.vertices+1)} (h : KeptLaterSubtree B late) :
    laterNames B.after.skeleton (B.keep.vertex late) =
      (laterNames H.skeleton late).map ⟨B.keep.spin,B.keep.spin_injective⟩ := by
  let e : Fin k ↪ Fin B.arity := ⟨B.keep.spin,B.keep.spin_injective⟩
  ext j
  simp only [laterNames,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
  constructor
  · intro hj
    obtain ⟨i,hi⟩ := h.terminals j hj
    refine ⟨i,(kept_ancestry B late (H.skeleton.terminal i)).1 ?_,hi⟩
    rw [B.keep.terminals,hi]
    exact hj
  · rintro ⟨i,hi,rfl⟩
    change onAncestry B.after.skeleton (B.keep.vertex late) (B.after.skeleton.terminal (B.keep.spin i))
    rw [← B.keep.terminals]
    exact (kept_ancestry B late (H.skeleton.terminal i)).2 hi

private theorem currentIntegral_eq_pulled {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {late : Fin (H.vertices+1)} (h : KeptLaterSubtree B late) (hk : 0 < k)
    (F : WithinMove B.after.vertices B.arity → ℝ) :
    laterCurrentIntegral (D := D) B.after (B.keep.vertex late) F =
      laterCurrentIntegral (D := D) H late (F ∘ keptMove B) := by
  let e : Fin k ↪ Fin B.arity := ⟨B.keep.spin,B.keep.spin_injective⟩
  let μ₀ := (addressRankMeasure D H.skeleton).restrict (laterRanks D H.skeleton late)
  let μ₁ := (addressRankMeasure D B.after.skeleton).restrict (laterRanks D B.after.skeleton (B.keep.vertex late))
  let f := keepRank B
  let G := F ∘ keptMove B
  have rankLaw (test : AddressChoice B.after.vertices → ℝ) :
      (∫ a, test (f a) ∂μ₀) = ∫ b, test b ∂μ₁ := laterRank_integral_eq_of_keptSubtree h hk test
  have hp (i j : Fin k) : pairValue F (e i) (e j) = pairValue G i j := by
    by_cases he : i = j
    · subst j
      simp [pairValue]
    · have hn : e i ≠ e j := fun h => he (e.injective h)
      rw [pairValue,pairValue,dite_eq_left he,dite_eq_left hn]
      rfl
  have hFresh (i : Fin k) :
      (∫ a, F (.oldFresh (e i) a) ∂μ₁) = ∫ b, G (.oldFresh i b) ∂μ₀ :=
    (rankLaw (fun a => F (.oldFresh (e i) a))).symm
  have hSep :
      (∫ a, ∫ b, F (.separate a b) ∂μ₁ ∂μ₁) = ∫ a, ∫ b, G (.separate a b) ∂μ₀ ∂μ₀ := by
    calc
      _ = ∫ a, ∫ b, F (.separate (f a) b) ∂μ₁ ∂μ₀ :=
        (rankLaw (fun a => ∫ b, F (.separate a b) ∂μ₁)).symm
      _ = _ := integral_congr_ae (.of_forall fun a => (rankLaw (fun b => F (.separate (f a) b))).symm)
  have hLevel (a : AddressChoice H.vertices) :
      (choiceAddress D B.after.skeleton (f a)).2 = (choiceAddress D H.skeleton a).2 := by
    cases a with
    | inl i => exact keep_level B.keep i
    | inr x => rfl
  have hShared :
      (∫ a, cdf D (choiceAddress D B.after.skeleton a).2 * F (.same a) ∂μ₁) =
        ∫ a, cdf D (choiceAddress D H.skeleton a).2 * G (.same a) ∂μ₀ := by
    calc
      _ = ∫ a, cdf D (choiceAddress D B.after.skeleton (f a)).2 * F (.same (f a)) ∂μ₀ :=
        (rankLaw (fun a => cdf D (choiceAddress D B.after.skeleton a).2 * F (.same a))).symm
      _ = _ := by
        apply integral_congr_ae
        exact .of_forall fun a => congrArg (fun z : Level => cdf D z * F (.same (f a))) (hLevel a)
  unfold laterCurrentIntegral
  dsimp only
  rw [laterNames_eq_map h]
  simp only [Finset.sum_map]
  change (∑ i ∈ laterNames H.skeleton late, ∑ j ∈ laterNames H.skeleton late, pairValue F (e i) (e j)) -
      2 * (∑ i ∈ laterNames H.skeleton late, ∫ a, F (.oldFresh (e i) a) ∂μ₁) +
      (∫ a, ∫ b, F (.separate a b) ∂μ₁ ∂μ₁) +
      (∫ a, cdf D (choiceAddress D B.after.skeleton a).2 * F (.same a) ∂μ₁) = _
  simp only [hp,hFresh,hSep,hShared]
  rfl

theorem withinMoveIntegral_kept_laterRows {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {late : Fin (H.vertices+1)} (h : KeptLaterSubtree B late) (hk : 0 < k)
    (F : WithinMove B.after.vertices B.arity → ℝ) :
    withinMoveIntegral (D := D) B.after (onLaterRows (D := D) B.after (B.keep.vertex late) F) =
      withinMoveIntegral (D := D) H (onLaterRows (D := D) H late (F ∘ keptMove B)) := by
  rw [withinMoveIntegral_laterOnly B.after (Nat.zero_lt_of_lt B.first.isLt),
    withinMoveIntegral_laterOnly H hk]
  exact currentIntegral_eq_pulled h hk F

theorem oldFresh_oldPair_signedLaterRows_eq {D : Trial} {source : SourceChoices D}
    (realized : RealizedSourceChoices D source) {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (i j : Fin 4) (hne : i ≠ j) :
    let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    let A := C.strict.val
    let H := A.base
    let late := C.collapse.late
    ∀ a : AddressChoice H.vertices, legalChoice D H.skeleton a →
      outsideRankWeightV6 D H.skeleton C.collapse.early late a ≠ 0 →
    let U := A.first.oldFresh i a
    let V := A.first.oldPair i j hne
    ∀ (F : WithinMove U.after.vertices U.arity → ℝ) (G : WithinMove V.after.vertices V.arity → ℝ),
      onLaterRows (D := D) H late (F ∘ keptMove U) = onLaterRows (D := D) H late (G ∘ keptMove V) →
      withinMoveIntegral (D := D) U.after (onLaterRows (D := D) U.after (U.keep.vertex late) F) =
        withinMoveIntegral (D := D) V.after (onLaterRows (D := D) V.after (V.keep.vertex late) G) := by
  intro C A H late a ha hPaid U V F G eq
  have hu : KeptLaterSubtree U late := EarlierFirstLaterSubtree.oldFresh_keeps_laterSubtree A.firstGeometry late
    (C.collapse.lateLevel.symm ▸ hp) i a ha
    (EarlierFirstLaterRankLaw.outsideRank_not_in_laterRanks realized hq hqp hp a hPaid)
  have hv : KeptLaterSubtree V late :=
    EarlierFirstLaterSubtree.oldPair_keeps_laterSubtree A.firstGeometry late i j hne
  rw [withinMoveIntegral_kept_laterRows hu (by decide) F,
    withinMoveIntegral_kept_laterRows hv (by decide) G, eq]

end SKUpper.Route.EarlierFirstLaterSignedRows
