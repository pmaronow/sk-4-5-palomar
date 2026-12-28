module
public import SX.Short.Statements.TwigOrdered
import KSitesScalarMask
import UQSmallScalar
import KScalarPairMarginal
import KCompactIntegrate
import KChoiceFrameMeas
import HeatCubicTrialFamily
import SitesLinear
import KCompactRunIntegrate
import HeatCompactBound
import UPairBaseRank
import UNativeNearCut
import UEarlyCutAssembly
import UEarlyLongRows
import UOrderedBandReceipt
import HeatTrialExpansion
import SitesScalar
import SitesRestore
import HeatCompactRow

namespace SKSharp.Short.Proofs

open MeasureTheory Set SKSharp.Heat SKSharp.Heat.MarkedNames
open scoped Classical

variable {X : Type}

private theorem jointName_cases (o : JointName 1) :
    o = (some 0, false) ∨ o = (some 0, true) ∨ o = (none, false) ∨ o = (none, true) := by
  obtain ⟨a, b⟩ := o
  rcases a with _ | ⟨k⟩
  · rcases b with _ | _ <;> simp
  · have : k = 0 := Fin.ext (by have := k.isLt; omega)
    subst this
    rcases b with _ | _ <;> simp

mutual
  private theorem shareLeaf_mem (x y : X) : (T : CompactTree X) → T.shareLeaf x y → x ∈ T.labels ∧ y ∈ T.labels
    | .leaf A, h => by
      simp only [CompactTree.shareLeaf, CompactTree.labels] at h ⊢
      exact h
    | .fork q cs, h => by
      simp only [CompactTree.shareLeaf, CompactTree.labels] at h ⊢
      exact shareLeafForest_mem x y cs h
  private theorem shareLeafForest_mem (x y : X) : (cs : CompactForest X) → CompactTree.shareLeafForest x y cs →
      x ∈ CompactTree.forestLabels cs ∧ y ∈ CompactTree.forestLabels cs
    | .nil, h => by
      simp only [CompactTree.shareLeafForest] at h
    | .cons t ts, h => by
      simp only [CompactTree.shareLeafForest, CompactTree.forestLabels, Multiset.mem_add] at h ⊢
      rcases h with h | h
      · have := shareLeaf_mem x y t h
        exact ⟨Or.inl this.1, Or.inl this.2⟩
      · have := shareLeafForest_mem x y ts h
        exact ⟨Or.inr this.1, Or.inr this.2⟩
end

private theorem not_shareLeaf_of_labels (x y : X) (t : CompactTree X)
    (h : ¬(x ∈ t.labels ∧ y ∈ t.labels)) : ¬ t.shareLeaf x y :=
  fun hs => h (shareLeaf_mem x y t hs)

mutual
  private theorem labels_retime (g : ClockLevel → ClockLevel) : (T : CompactTree X) →
      (T.retimeClocks g).labels = T.labels
    | .leaf A => rfl
    | .fork q cs => by
      simp only [CompactTree.retimeClocks, CompactTree.labels]
      exact forestLabels_retime g cs
  private theorem forestLabels_retime (g : ClockLevel → ClockLevel) : (cs : CompactForest X) →
      CompactTree.forestLabels (cs.retimeClocks g) = CompactTree.forestLabels cs
    | .nil => rfl
    | .cons t ts => by
      simp only [CompactForest.retimeClocks, CompactTree.forestLabels]
      rw [labels_retime g t, forestLabels_retime g ts]
end

@[simp] private theorem mark_eq (i : ℕ) (b : Bool) : (mark i b : Name (JointName 1)) = Sum.inr (i, b) := rfl
@[simp] private theorem twig_labels_eq (x : Name (JointName 1)) :
    (CompactTree.twig x).labels = x ::ₘ 0 := rfl
@[simp] private theorem labels_retime_eq (g : ClockLevel → ClockLevel) (T : CompactTree (Name (JointName 1))) :
    (T.retimeClocks g).labels = T.labels := labels_retime g T

mutual
  private theorem retime_ordered (g : ClockLevel → ClockLevel) (hg : StrictMono g) :
      (T : CompactTree X) → T.orderedForks → (T.retimeClocks g).orderedForks
    | .leaf A, _ => trivial
    | .fork q cs, h => by
      simp only [CompactTree.retimeClocks, CompactTree.orderedForks]
      exact retime_ordered_forest g hg q cs h
  private theorem retime_ordered_forest (g : ClockLevel → ClockLevel) (hg : StrictMono g)
      (lower : ClockLevel) : (cs : CompactForest X) → CompactTree.orderedForest lower cs →
      CompactTree.orderedForest (g lower) (cs.retimeClocks g)
    | .nil, _ => trivial
    | .cons t ts, h => by
      obtain ⟨h1, h2, h3⟩ := h
      simp only [CompactForest.retimeClocks, CompactTree.orderedForest]
      refine ⟨?_, retime_ordered g hg t h2, retime_ordered_forest g hg lower ts h3⟩
      intro q' cs' e
      cases t with
      | leaf A => cases e
      | fork q1 cs1 =>
        simp only [CompactTree.retimeClocks, CompactTree.fork.injEq] at e
        obtain ⟨he, _⟩ := e
        rw [← he]
        exact hg (h1 q1 cs1 rfl)
end

private theorem pair_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (T : CompactTree X)
    (x y : X) (hO : T.orderedForks) (hd : T.labels.Nodup) (hxy : x ≠ y)
    (hx : x ∈ T.labels) (hy : y ∈ T.labels) (hS : ¬T.shareLeaf x y) :
    |SKSharp.Scalar.scalarSelected β μ (SKSharp.Scalar.keepPair x y) T| ≤
      β ^ 2 * ((T.sharedLevel x y : ClockLevel) : ℝ) := by
  unfold SKSharp.Scalar.scalarSelected
  rw [SKSharp.Scalar.maskedScalarTree_pair_gamma β hβ μ T hO hd hxy hx hy hS]
  obtain ⟨h0, h1⟩ := SKSharp.UpperFlank.gamma_small_level β hβ μ (T.sharedLevel x y)
  rw [abs_of_nonneg h0]
  exact h1

private theorem pair_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (T : CompactTree X) (x y : X)
    (hO : T.orderedForks) (hd : T.labels.Nodup) (hxy : x ≠ y) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hS : ¬T.shareLeaf x y) (e : ℝ) (L : ClockLevel)
    (hL : T.sharedLevel x y = L) (hLe : (L : ℝ) ≤ e) :
    |SKSharp.Scalar.scalarSelected β μ (SKSharp.Scalar.keepPair x y) T| ≤ β ^ 2 * e := by
  have h1 := pair_bound β hβ μ T x y hO hd hxy hx hy hS
  rw [hL] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hLe (sq_nonneg _))

private theorem three_diff {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (A B C : X → Bool)
    (T : SKSharp.Heat.CompactTree X) (b : ℝ)
    (hA : |SKSharp.Scalar.scalarSelected β μ A T| ≤ b)
    (hB : |SKSharp.Scalar.scalarSelected β μ B T| ≤ b)
    (hC : |SKSharp.Scalar.scalarSelected β μ C T| ≤ b) :
    |SKSharp.Scalar.scalarThreeConnected β μ A B C T -
      SKSharp.Scalar.scalarSelected β μ (fun z => (A z || B z) || C z) T| ≤ 5 * b := by
  have one (K : X → Bool) : |SKSharp.Scalar.scalarSelected β μ K T| ≤ 1 := by
    have h := SKSharp.Scalar.scalarSelected_bound β μ K T
    rwa [Real.norm_eq_abs] at h
  have hBC := one (fun z => B z || C z)
  have hAC := one (fun z => A z || C z)
  have hAB := one (fun z => A z || B z)
  have hB1 := one B
  have hC1 := one C
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hA
  have e : SKSharp.Scalar.scalarThreeConnected β μ A B C T -
      SKSharp.Scalar.scalarSelected β μ (fun z => (A z || B z) || C z) T =
      -(SKSharp.Scalar.scalarSelected β μ A T * SKSharp.Scalar.scalarSelected β μ (fun z => B z || C z) T)
      - SKSharp.Scalar.scalarSelected β μ B T * SKSharp.Scalar.scalarSelected β μ (fun z => A z || C z) T
      - SKSharp.Scalar.scalarSelected β μ (fun z => A z || B z) T * SKSharp.Scalar.scalarSelected β μ C T
      + 2 * (SKSharp.Scalar.scalarSelected β μ A T * SKSharp.Scalar.scalarSelected β μ B T *
          SKSharp.Scalar.scalarSelected β μ C T) := by
    unfold SKSharp.Scalar.scalarThreeConnected
    ring
  have p1 : |SKSharp.Scalar.scalarSelected β μ A T * SKSharp.Scalar.scalarSelected β μ (fun z => B z || C z) T| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hBC).trans hA
  have p2 : |SKSharp.Scalar.scalarSelected β μ B T * SKSharp.Scalar.scalarSelected β μ (fun z => A z || C z) T| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hAC).trans hB
  have p3 : |SKSharp.Scalar.scalarSelected β μ (fun z => A z || B z) T * SKSharp.Scalar.scalarSelected β μ C T| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hAB).trans hC
  have p4 : |2 * (SKSharp.Scalar.scalarSelected β μ A T * SKSharp.Scalar.scalarSelected β μ B T *
          SKSharp.Scalar.scalarSelected β μ C T)| ≤ 2 * b := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_mul]
    have hab : |SKSharp.Scalar.scalarSelected β μ A T * SKSharp.Scalar.scalarSelected β μ B T| ≤ b := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hB1).trans hA
    have := mul_le_mul hab hC1 (abs_nonneg _) hb0
    linarith [this]
  rw [e]
  have h1 := abs_le.1 p1
  have h2 := abs_le.1 p2
  have h3 := abs_le.1 p3
  have h4 := abs_le.1 p4
  apply abs_le.2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

private theorem sharedLevel_inner (x y : X) (g : ClockLevel → ClockLevel) (q' p' : ClockLevel)
    (C D A B : CompactTree X)
    (hC : ¬(x ∈ C.labels ∧ y ∈ C.labels)) (hD : ¬(x ∈ D.labels ∧ y ∈ D.labels))
    (hA : ¬(x ∈ A.labels ∧ y ∈ A.labels)) (hB : ¬(x ∈ B.labels ∧ y ∈ B.labels))
    (hxP : x ∈ A.labels ∨ x ∈ B.labels) (hyP : y ∈ A.labels ∨ y ∈ B.labels) :
    (CompactTree.fork (g q') (CompactForest.cons (C.retimeClocks g) (CompactForest.cons (D.retimeClocks g)
      (CompactForest.cons (CompactTree.fork (g p') (CompactForest.cons (A.retimeClocks g)
        (CompactForest.cons (B.retimeClocks g) CompactForest.nil))) CompactForest.nil)))).sharedLevel x y
      = g p' := by
  have hA' : ¬(x ∈ (A.retimeClocks g).labels ∧ y ∈ (A.retimeClocks g).labels) := by
    rw [labels_retime]; exact hA
  have hB' : ¬(x ∈ (B.retimeClocks g).labels ∧ y ∈ (B.retimeClocks g).labels) := by
    rw [labels_retime]; exact hB
  have hC' : ¬(x ∈ (C.retimeClocks g).labels ∧ y ∈ (C.retimeClocks g).labels) := by
    rw [labels_retime]; exact hC
  have hD' : ¬(x ∈ (D.retimeClocks g).labels ∧ y ∈ (D.retimeClocks g).labels) := by
    rw [labels_retime]; exact hD
  have hxP' : x ∈ (A.retimeClocks g).labels ∨ x ∈ (B.retimeClocks g).labels := by
    rw [labels_retime, labels_retime]; exact hxP
  have hyP' : y ∈ (A.retimeClocks g).labels ∨ y ∈ (B.retimeClocks g).labels := by
    rw [labels_retime, labels_retime]; exact hyP
  have hP : x ∈ (CompactTree.fork (g p') (CompactForest.cons (A.retimeClocks g)
      (CompactForest.cons (B.retimeClocks g) CompactForest.nil))).labels ∧
      y ∈ (CompactTree.fork (g p') (CompactForest.cons (A.retimeClocks g)
      (CompactForest.cons (B.retimeClocks g) CompactForest.nil))).labels := by
    simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.mem_add, Multiset.add_zero]
    exact ⟨hxP', hyP'⟩
  simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, eq_false hC', eq_false hD',
    eq_true hP, eq_false hA', eq_false hB', ite_true, ite_false]

private theorem sharedLevel_outer (x y : X) (g : ClockLevel → ClockLevel) (q' : ClockLevel)
    (C D P : CompactTree X)
    (hC : ¬(x ∈ C.labels ∧ y ∈ C.labels)) (hD : ¬(x ∈ D.labels ∧ y ∈ D.labels))
    (hP : ¬(x ∈ P.labels ∧ y ∈ P.labels)) :
    (CompactTree.fork (g q') (CompactForest.cons (C.retimeClocks g) (CompactForest.cons (D.retimeClocks g)
      (CompactForest.cons (P.retimeClocks g) CompactForest.nil)))).sharedLevel x y = g q' := by
  have hC' : ¬(x ∈ (C.retimeClocks g).labels ∧ y ∈ (C.retimeClocks g).labels) := by
    rw [labels_retime]; exact hC
  have hD' : ¬(x ∈ (D.retimeClocks g).labels ∧ y ∈ (D.retimeClocks g).labels) := by
    rw [labels_retime]; exact hD
  have hP' : ¬(x ∈ (P.retimeClocks g).labels ∧ y ∈ (P.retimeClocks g).labels) := by
    rw [labels_retime]; exact hP
  simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, eq_false hC', eq_false hD',
    eq_false hP', ite_false]

private theorem not_shareLeaf_three (x y : X) (q' : ClockLevel) (C D P : CompactTree X)
    (hC : ¬ C.shareLeaf x y) (hD : ¬ D.shareLeaf x y) (hP : ¬ P.shareLeaf x y) :
    ¬ (CompactTree.fork q' (CompactForest.cons C (CompactForest.cons D
      (CompactForest.cons P CompactForest.nil)))).shareLeaf x y := by
  simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest]
  tauto

private theorem not_shareLeaf_two (x y : X) (p' : ClockLevel) (A B : CompactTree X)
    (hA : ¬ A.shareLeaf x y) (hB : ¬ B.shareLeaf x y) :
    ¬ (CompactTree.fork p' (CompactForest.cons A (CompactForest.cons B CompactForest.nil))).shareLeaf x y := by
  simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest]
  tauto

private def twTree (side : Bool) (q p : ClockLevel) (U L R : CompactTree (Name (JointName 1))) :
    CompactTree (Name (JointName 1)) :=
  CompactTree.fork q (CompactForest.cons
    (if side then CompactTree.twig (Sum.inl ((some 0, false) : JointName 1)) else U)
    (CompactForest.cons (if side then U else CompactTree.twig (Sum.inl ((some 0, true) : JointName 1)))
      (CompactForest.cons (CompactTree.fork p (CompactForest.cons L (CompactForest.cons R CompactForest.nil)))
        CompactForest.nil)))

private theorem shortTwigTree_eq (slot : Fin 1) (side : Bool) (q p : SKUpper.Level)
    (U L R : CompactTree (Name (JointName 1))) :
    SKSharp.shortTwigTree (fun _ => q) slot side U p L R = twTree side q p U L R := by
  have hs : slot = 0 := Subsingleton.elim _ _
  subst hs
  cases side <;> rfl

private abbrev nA : Name (JointName 1) := Sum.inl ((none, false) : JointName 1)
private abbrev nC : Name (JointName 1) := Sum.inl ((none, true) : JointName 1)
private abbrev lftN (i j : ℕ) (swap ex ey : Bool) : Name (JointName 1) :=
  if swap then mark j (!ey) else mark i (!ex)
private abbrev rgtN (i j : ℕ) (swap ex ey : Bool) : Name (JointName 1) :=
  if swap then mark i (!ex) else mark j (!ey)

private theorem tw_retime_false (g : ClockLevel → ClockLevel) (q p : ClockLevel) (U L R : CompactTree (Name (JointName 1))) :
    (twTree false q p U L R).retimeClocks g =
    CompactTree.fork (g q) (CompactForest.cons (U.retimeClocks g)
      (CompactForest.cons ((CompactTree.twig (Sum.inl ((some 0, true) : JointName 1))).retimeClocks g)
      (CompactForest.cons ((CompactTree.fork p (CompactForest.cons L (CompactForest.cons R CompactForest.nil))).retimeClocks g)
        CompactForest.nil))) := rfl

private theorem tw_retime_true (g : ClockLevel → ClockLevel) (q p : ClockLevel) (U L R : CompactTree (Name (JointName 1))) :
    (twTree true q p U L R).retimeClocks g =
    CompactTree.fork (g q) (CompactForest.cons ((CompactTree.twig (Sum.inl ((some 0, false) : JointName 1))).retimeClocks g)
      (CompactForest.cons (U.retimeClocks g)
      (CompactForest.cons ((CompactTree.fork p (CompactForest.cons L (CompactForest.cons R CompactForest.nil))).retimeClocks g)
        CompactForest.nil))) := rfl

private theorem tw_retime_false' (g : ClockLevel → ClockLevel) (q p : ClockLevel) (U L R : CompactTree (Name (JointName 1))) :
    (twTree false q p U L R).retimeClocks g =
    CompactTree.fork (g q) (CompactForest.cons (U.retimeClocks g)
      (CompactForest.cons ((CompactTree.twig (Sum.inl ((some 0, true) : JointName 1))).retimeClocks g)
      (CompactForest.cons (CompactTree.fork (g p) (CompactForest.cons (L.retimeClocks g)
        (CompactForest.cons (R.retimeClocks g) CompactForest.nil))) CompactForest.nil))) := rfl

private theorem tw_retime_true' (g : ClockLevel → ClockLevel) (q p : ClockLevel) (U L R : CompactTree (Name (JointName 1))) :
    (twTree true q p U L R).retimeClocks g =
    CompactTree.fork (g q) (CompactForest.cons ((CompactTree.twig (Sum.inl ((some 0, false) : JointName 1))).retimeClocks g)
      (CompactForest.cons (U.retimeClocks g)
      (CompactForest.cons (CompactTree.fork (g p) (CompactForest.cons (L.retimeClocks g)
        (CompactForest.cons (R.retimeClocks g) CompactForest.nil))) CompactForest.nil))) := rfl

set_option maxHeartbeats 1000000 in
private theorem tw_pairs (i j : ℕ) (hij : i ≠ j) (side swap ex ey : Bool) (q p : ClockLevel)
    (g : ClockLevel → ClockLevel) (U L R : CompactTree (Name (JointName 1)))
    (hU : U.labels = (Sum.inl ((some 0, side) : JointName 1) : Name (JointName 1)) ::ₘ mark i ex ::ₘ mark j ey ::ₘ 0)
    (hL : L.labels = nA ::ₘ lftN i j swap ex ey ::ₘ 0)
    (hR : R.labels = nC ::ₘ rgtN i j swap ex ey ::ₘ 0) :
    ¬ ((twTree side q p U L R).retimeClocks g).shareLeaf nA nC ∧
    ((twTree side q p U L R).retimeClocks g).sharedLevel nA nC = g p ∧
    ¬ ((twTree side q p U L R).retimeClocks g).shareLeaf (mark i false) (mark i true) ∧
    ((twTree side q p U L R).retimeClocks g).sharedLevel (mark i false) (mark i true) = g q ∧
    ¬ ((twTree side q p U L R).retimeClocks g).shareLeaf (mark j false) (mark j true) ∧
    ((twTree side q p U L R).retimeClocks g).sharedLevel (mark j false) (mark j true) = g q := by
  have hji : j ≠ i := Ne.symm hij
  simp only [nA, nC, lftN, rgtN] at hL hR ⊢
  cases side
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tw_retime_false]
      apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hU]; simp
      · apply not_shareLeaf_of_labels; simp
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hL]; cases swap <;> simp
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hR]; cases swap <;> simp
    · rw [tw_retime_false']
      apply sharedLevel_inner
      · rw [hU]; simp
      · simp
      · rw [hL]; cases swap <;> simp
      · rw [hR]; cases swap <;> simp
      · left; rw [hL]; simp
      · right; rw [hR]; simp
    · rw [tw_retime_false]
      apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hU]; cases ex <;> cases ey <;> simp [*]
      · apply not_shareLeaf_of_labels; simp
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hL]; cases swap <;> cases ex <;> cases ey <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hR]; cases swap <;> cases ex <;> cases ey <;> simp [*]
    · rw [tw_retime_false]
      apply sharedLevel_outer
      · rw [hU]; cases ex <;> cases ey <;> simp [*]
      · simp
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hL, hR]
        cases swap <;> cases ex <;> cases ey <;> simp [*]
    · rw [tw_retime_false]
      apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hU]; cases ex <;> cases ey <;> simp [*]
      · apply not_shareLeaf_of_labels; simp
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hL]; cases swap <;> cases ex <;> cases ey <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hR]; cases swap <;> cases ex <;> cases ey <;> simp [*]
    · rw [tw_retime_false]
      apply sharedLevel_outer
      · rw [hU]; cases ex <;> cases ey <;> simp [*]
      · simp
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hL, hR]
        cases swap <;> cases ex <;> cases ey <;> simp [*]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tw_retime_true]
      apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; simp
      · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hU]; simp
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hL]; cases swap <;> simp
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hR]; cases swap <;> simp
    · rw [tw_retime_true']
      apply sharedLevel_inner
      · simp
      · rw [hU]; simp
      · rw [hL]; cases swap <;> simp
      · rw [hR]; cases swap <;> simp
      · left; rw [hL]; simp
      · right; rw [hR]; simp
    · rw [tw_retime_true]
      apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; simp
      · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hU]; cases ex <;> cases ey <;> simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hL]; cases swap <;> cases ex <;> cases ey <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hR]; cases swap <;> cases ex <;> cases ey <;> simp [*]
    · rw [tw_retime_true]
      apply sharedLevel_outer
      · simp
      · rw [hU]; cases ex <;> cases ey <;> simp [*]
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hL, hR]
        cases swap <;> cases ex <;> cases ey <;> simp [*]
    · rw [tw_retime_true]
      apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; simp
      · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hU]; cases ex <;> cases ey <;> simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hL]; cases swap <;> cases ex <;> cases ey <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime_eq, hR]; cases swap <;> cases ex <;> cases ey <;> simp [*]
    · rw [tw_retime_true]
      apply sharedLevel_outer
      · simp
      · rw [hU]; cases ex <;> cases ey <;> simp [*]
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hL, hR]
        cases swap <;> cases ex <;> cases ey <;> simp [*]

set_option maxHeartbeats 1000000 in
private theorem tw_labels (i j : ℕ) (hij : i ≠ j) (side swap ex ey : Bool) (q p : ClockLevel)
    (U L R : CompactTree (Name (JointName 1)))
    (hU : U.labels = (Sum.inl ((some 0, side) : JointName 1) : Name (JointName 1)) ::ₘ mark i ex ::ₘ mark j ey ::ₘ 0)
    (hL : L.labels = nA ::ₘ lftN i j swap ex ey ::ₘ 0)
    (hR : R.labels = nC ::ₘ rgtN i j swap ex ey ::ₘ 0) :
    (twTree side q p U L R).labels = (active ({i,j} : Finset ℕ)).val := by
  have hji : j ≠ i := Ne.symm hij
  simp only [nA, nC, lftN, rgtN] at hL hR
  have key : ∀ a, a ∈ (twTree side q p U L R).labels ↔ a ∈ (active ({i,j} : Finset ℕ)).val := by
    intro a
    rcases a with o | ⟨l, b⟩
    · rcases jointName_cases o with rfl | rfl | rfl | rfl <;> cases side <;> cases swap <;>
        simp [twTree, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig,
          hU, hL, hR, mark, Finset.mem_val]
    · show _ ↔ mark l b ∈ (active ({i,j} : Finset ℕ)).val
      rw [Finset.mem_val, active_mark]
      cases side <;> cases swap <;>
        simp [twTree, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig,
          hU, hL, hR, mark, Finset.mem_insert, Finset.mem_singleton] <;>
        cases b <;> cases ex <;> cases ey <;> by_cases hli : l = i <;> by_cases hlj : l = j <;>
        simp_all
  have nd : (twTree side q p U L R).labels.Nodup := by
    cases side <;> cases swap <;> cases ex <;> cases ey <;>
      simp [twTree, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig,
        hU, hL, hR, mark, Multiset.nodup_cons, hij, hji]
  exact (Multiset.Nodup.ext nd (active ({i,j} : Finset ℕ)).nodup).2 key

mutual
  private theorem clockOrd_tree (q : ClockLevel) : (T : CompactTree X) → T.orderedForks →
      (∀ r cs, T = .fork r cs → q ≤ r) →
      CompactShape.clockOrdered q (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2
    | .leaf A, _, _ => by
      simp [CompactShape.shapeOf, CompactShape.clockOrdered]
    | .fork r cs, h, hr => by
      simp only [CompactShape.shapeOf, CompactShape.clockOrdered]
      exact ⟨hr r cs rfl, clockOrd_forest r cs h⟩
  private theorem clockOrd_forest (q : ClockLevel) : (cs : CompactForest X) → CompactTree.orderedForest q cs →
      CompactShape.forestClockOrdered q (CompactShape.forestShapeOf cs).1 (CompactShape.forestShapeOf cs).2
    | .nil, _ => by
      simp [CompactShape.forestShapeOf, CompactShape.forestClockOrdered]
    | .cons t ts, h => by
      obtain ⟨h1, h2, h3⟩ := h
      simp only [CompactShape.forestShapeOf, CompactShape.forestClockOrdered]
      exact ⟨clockOrd_tree q t h2 (fun r cs e => (h1 r cs e).le), clockOrd_forest q ts h3⟩
end

private theorem ordered_forward_zero (T : CompactTree X) (h : T.orderedForks) : T.forward 0 :=
  clockOrd_tree 0 T h (fun r _ _ => by simp)

private theorem twig_not_fork (x : X) (r : ClockLevel) (cs : CompactForest X) :
    CompactTree.twig x ≠ CompactTree.fork r cs := fun h => by
  simp [CompactTree.twig] at h

private theorem tw_ordered (side : Bool) (q p : ClockLevel) (U L R : CompactTree (Name (JointName 1)))
    (hU : U.orderedForks) (hUq : ∀ r cs, U = .fork r cs → q < r) (hqp : q < p)
    (hL : L.orderedForks) (hLp : ∀ r cs, L = .fork r cs → p < r)
    (hR : R.orderedForks) (hRp : ∀ r cs, R = .fork r cs → p < r) :
    (twTree side q p U L R).orderedForks := by
  have hP : CompactTree.orderedForest p (CompactForest.cons L (CompactForest.cons R CompactForest.nil)) :=
    ⟨fun r cs hr => hLp r cs hr, hL, fun r cs hr => hRp r cs hr, hR, trivial⟩
  have hPq : ∀ r cs, CompactTree.fork p (CompactForest.cons L (CompactForest.cons R CompactForest.nil)) =
      CompactTree.fork r cs → q < r := fun r cs hr => by
    have := (CompactTree.fork.inj hr).1
    rw [← this]; exact hqp
  cases side
  · show CompactTree.orderedForest q _
    exact ⟨fun r cs hr => hUq r cs hr, hU, fun r cs hr => (twig_not_fork _ r cs hr).elim,
      trivial, hPq, hP, trivial⟩
  · show CompactTree.orderedForest q _
    exact ⟨fun r cs hr => (twig_not_fork _ r cs hr).elim, trivial,
      fun r cs hr => hUq r cs hr, hU, hPq, hP, trivial⟩

private def IsArm (p : ClockLevel) (x y : X) (V : CompactTree X) : Prop :=
  V = CompactTree.leaf (y ::ₘ x ::ₘ 0) ∨
    ∃ r : ClockLevel, p < r ∧ V = CompactTree.branchAt r y (CompactTree.twig x)

private theorem arm_facts (p : ClockLevel) (x y : X) (V : CompactTree X) (hV : IsArm p x y V) :
    V.labels = x ::ₘ y ::ₘ 0 ∧ V.orderedForks ∧ ∀ r cs, V = .fork r cs → p < r := by
  rcases hV with rfl | ⟨r, hr, rfl⟩
  · refine ⟨?_, trivial, ?_⟩
    · simp only [CompactTree.labels]
      exact Multiset.cons_swap _ _ _
    · intro r cs h
      cases h
  · refine ⟨?_, ?_, ?_⟩
    · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.labels, CompactTree.forestLabels]
    · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.orderedForks,
        CompactTree.orderedForest]
    · intro r' cs h
      cases h
      exact hr

set_option maxHeartbeats 1000000 in
private theorem point_bound {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (i j : ℕ) (hij : i ≠ j) (side swap ex ey : Bool) (q p : ClockLevel) (hqp : q < p)
    (U L R : CompactTree (Name (JointName 1)))
    (hUo : U.orderedForks) (hUq : ∀ r cs, U = .fork r cs → q < r)
    (hU : U.labels = (Sum.inl ((some 0, side) : JointName 1) : Name (JointName 1)) ::ₘ mark i ex ::ₘ mark j ey ::ₘ 0)
    (hL : IsArm p nA (lftN i j swap ex ey) L) (hR : IsArm p nC (rgtN i j swap ex ey) R)
    (hmono : StrictMono Q.levelClock) (V : ℝ)
    (hq : ((Q.levelClock q : ClockLevel) : ℝ) ≤ V) (hp : ((Q.levelClock p : ClockLevel) : ℝ) ≤ V) :
    |SKSharp.Heat.Sites.scalarFactor Q μ
        (SKSharp.Heat.Sites.pair ((none, false) : JointName 1) ((none, true) : JointName 1)) {i, j}
        (twTree side q p U L R) -
      Q.m μ (SKSharp.Heat.Sites.pair ((none, false) : JointName 1) ((none, true) : JointName 1)) true {i, j}
        (twTree side q p U L R)| ≤ 5 * (Q.scalarRate * V) := by
  obtain ⟨hLl, hLo, hLp⟩ := arm_facts p _ _ L hL
  obtain ⟨hRl, hRo, hRp⟩ := arm_facts p _ _ R hR
  have hT := tw_ordered side q p U L R hUo hUq hqp hLo hLp hRo hRp
  have hfwd := ordered_forward_zero _ hT
  have hlab := tw_labels i j hij side swap ex ey q p U L R hU hLl hRl
  have hβ : Real.sqrt Q.scalarRate ≠ 0 := (Real.sqrt_pos.mpr Q.scalarRate_pos).ne'
  have hβsq : Real.sqrt Q.scalarRate ^ 2 = Q.scalarRate := Real.sq_sqrt Q.scalarRate_pos.le
  have hO' := retime_ordered Q.levelClock hmono _ hT
  have hlab' : ((twTree side q p U L R).retimeClocks Q.levelClock).labels =
      (active ({i, j} : Finset ℕ)).val := by
    rw [labels_retime_eq, hlab]
  have hd' : ((twTree side q p U L R).retimeClocks Q.levelClock).labels.Nodup := by
    rw [hlab']; exact (active ({i, j} : Finset ℕ)).nodup
  have hmem : ∀ x, x ∈ (active ({i, j} : Finset ℕ)).val →
      x ∈ ((twTree side q p U L R).retimeClocks Q.levelClock).labels :=
    fun x hx => by rw [hlab']; exact hx
  have hmi (o : JointName 1) : (Sum.inl o : Name (JointName 1)) ∈ (active ({i, j} : Finset ℕ)).val := by
    rw [Finset.mem_val]; exact active_original _ o
  have hmm (l : ℕ) (b : Bool) (h : l ∈ ({i, j} : Finset ℕ)) :
      (mark l b : Name (JointName 1)) ∈ (active ({i, j} : Finset ℕ)).val := by
    rw [Finset.mem_val, active_mark]; exact h
  obtain ⟨hS1, hL1, hS2, hL2, hS3, hL3⟩ := tw_pairs i j hij side swap ex ey q p Q.levelClock U L R hU hLl hRl
  have hK1 := pair_le (Real.sqrt Q.scalarRate) hβ (μ.map Q.levelClock)
    ((twTree side q p U L R).retimeClocks Q.levelClock) nA nC hO' hd'
    (by decide) (hmem _ (hmi _)) (hmem _ (hmi _)) hS1 V _ hL1 hp
  have hK2 := pair_le (Real.sqrt Q.scalarRate) hβ (μ.map Q.levelClock)
    ((twTree side q p U L R).retimeClocks Q.levelClock) (mark i false) (mark i true) hO' hd'
    (mark_distinct i) (hmem _ (hmm _ _ (by simp))) (hmem _ (hmm _ _ (by simp))) hS2 V _ hL2 hq
  have hK3 := pair_le (Real.sqrt Q.scalarRate) hβ (μ.map Q.levelClock)
    ((twTree side q p U L R).retimeClocks Q.levelClock) (mark j false) (mark j true) hO' hd'
    (mark_distinct j) (hmem _ (hmm _ _ (by simp))) (hmem _ (hmm _ _ (by simp))) hS3 V _ hL3 hq
  rw [hβsq] at hK1 hK2 hK3
  have hab : ((none, false) : JointName 1) ≠ (none, true) := by decide
  have hmask : SKSharp.Heat.Sites.siteMask ((none, false) : JointName 1) (none, true) true
      ({i, j} : Finset ℕ) =
      fun z => ((SKSharp.Scalar.keepPair nA nC z ||
        SKSharp.Scalar.keepPair (mark i false) (mark i true) z) ||
        SKSharp.Scalar.keepPair (mark j false) (mark j true) z) := by
    funext z
    simp [SKSharp.Heat.Sites.siteMask, SKSharp.Heat.Sites.siteMarkMask_pair, Bool.or_assoc]
  rw [SKSharp.Heat.Sites.m_pair_selected Q μ _ _ hab true (Finset.Subset.refl _) _ hfwd hlab,
    SKSharp.Heat.Sites.scalarFactor_two_selected Q μ _ _ hab i j hij _ hfwd hlab, hmask]
  exact three_diff _ _ _ _ _ _ _ hK1 hK2 hK3

private theorem tw_cm {E : Type} [MeasurableSpace E] (side : Bool) (q p : ClockLevel)
    {Uf Lf Rf : E → CompactTree (Name (JointName 1))} (hU : CompactTree.ClockMeasurable Uf)
    (hL : CompactTree.ClockMeasurable Lf) (hR : CompactTree.ClockMeasurable Rf) :
    CompactTree.ClockMeasurable (fun e => twTree side q p (Uf e) (Lf e) (Rf e)) := by
  have hP := CompactTree.ClockMeasurable.fork (q := fun _ : E => p) measurable_const
    (CompactForest.ClockMeasurable.cons hL (CompactForest.ClockMeasurable.cons hR
      (CompactForest.ClockMeasurable.const CompactForest.nil)))
  cases side
  · exact CompactTree.ClockMeasurable.fork measurable_const
      (CompactForest.ClockMeasurable.cons hU (CompactForest.ClockMeasurable.cons
        (CompactTree.ClockMeasurable.const _) (CompactForest.ClockMeasurable.cons hP
          (CompactForest.ClockMeasurable.const CompactForest.nil))))
  · exact CompactTree.ClockMeasurable.fork measurable_const
      (CompactForest.ClockMeasurable.cons (CompactTree.ClockMeasurable.const _)
        (CompactForest.ClockMeasurable.cons hU (CompactForest.ClockMeasurable.cons hP
          (CompactForest.ClockMeasurable.const CompactForest.nil))))

private theorem cm_realize {E : Type} [MeasurableSpace E] (t : CompactShape X) {g : E → CompactShape.clocks t}
    (hg : Measurable g) : CompactTree.ClockMeasurable (fun e => CompactShape.realize t (g e)) :=
  ⟨t, g, hg, fun _ => rfl⟩

private theorem tt_static {Φ : CompactTree X → ℝ} (hΦ : SKSharp.Heat.Sites.Admissible Φ) :
    TreeTestMeasurable (fun _ : Unit => Φ) :=
  fun t => (hΦ.meas t).comp measurable_snd

private theorem m_admissible {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (L : (JointName 1 → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (b : Bool) (A : Finset ℕ) :
    SKSharp.Heat.Sites.Admissible (Q.m μ L b A) :=
  SKSharp.Heat.Sites.Admissible.endpoint (μ.map Q.levelClock) Q.scalarModel Q.floor Q.levelClock
    Q.levelClock_mono Q.levelClock_zero Q.levelClock_continuous
    (SKSharp.Heat.scalarObservable L b A)
    (SKSharp.Heat.continuous_scalarObservable L b A) zero_le_one
    (fun _ _ σ => SKSharp.Heat.SKRow.Schedule.abs_lastPart L b A
      (fun x => SKSharp.Heat.CompactShape.readName _ σ x 0) le_rfl hL)

private theorem choose_twig_bound (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hm : ν.real univ ≤ 1) (x h : X) (lower : ClockLevel) (f : CompactTree X → ℝ) (K : ℝ)
    (hf : ∀ V, IsArm lower h x V → |f V| ≤ K) :
    |(CompactTree.twig h).choose (.ofFree s ν) x lower f| ≤ 2 * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hf _ (Or.inl rfl))
  change |f (CompactTree.leaf (x ::ₘ h ::ₘ 0)) -
    ∫ r in Ioc lower 1, f (CompactTree.branchAt r x (CompactTree.twig h)) ∂ν| ≤ 2 * K
  have h1 := hf _ (Or.inl rfl)
  have h2 : ‖∫ r in Ioc lower 1, f (CompactTree.branchAt r x (CompactTree.twig h)) ∂ν‖ ≤ K := by
    have hae : ∀ᵐ r ∂(ν.restrict (Ioc lower 1)), ‖f (CompactTree.branchAt r x (CompactTree.twig h))‖ ≤ K :=
      (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => by
        rw [Real.norm_eq_abs]; exact hf _ (Or.inr ⟨r, hr.1, rfl⟩))
    have := norm_integral_le_of_norm_le_const hae
    refine this.trans ?_
    rw [measureReal_restrict_apply_univ]
    have : ν.real (Ioc lower 1) ≤ 1 := (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans hm
    nlinarith
  rw [Real.norm_eq_abs] at h2
  have := abs_sub (f (CompactTree.leaf (x ::ₘ h ::ₘ 0)))
    (∫ r in Ioc lower 1, f (CompactTree.branchAt r x (CompactTree.twig h)) ∂ν)
  linarith

private theorem choose_twig_abs (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hm : ν.real univ ≤ 1) (x h : X) (lower : ClockLevel) (f : CompactTree X → ℝ) (K : ℝ)
    (hf : ∀ V, ‖f V‖ ≤ K) :
    ‖(CompactTree.twig h).choose (.ofFree s ν) x lower f‖ ≤ 2 * K := by
  rw [Real.norm_eq_abs]
  exact choose_twig_bound s ν hm x h lower f K (fun V _ => by rw [← Real.norm_eq_abs]; exact hf V)

private theorem adm_R {Φ : CompactTree (Name (JointName 1)) → ℝ} (hΦ : SKSharp.Heat.Sites.Admissible Φ)
    (side : Bool) (q p : ClockLevel) (U L : CompactTree (Name (JointName 1))) :
    SKSharp.Heat.Sites.Admissible (fun R => Φ (twTree side q p U L R)) := by
  refine ⟨fun t => ?_, ?_⟩
  · exact (tw_cm side q p (CompactTree.ClockMeasurable.const U) (CompactTree.ClockMeasurable.const L)
      (cm_realize t measurable_id)).test (tt_static hΦ)
  · obtain ⟨C, hC, hB⟩ := hΦ.bdd
    exact ⟨C, hC, fun t => hB _⟩

private theorem adm_L {Φ : CompactTree (Name (JointName 1)) → ℝ} (hΦ : SKSharp.Heat.Sites.Admissible Φ)
    (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hm : ν.real univ ≤ 1)
    (side : Bool) (q p : ClockLevel) (U : CompactTree (Name (JointName 1))) (r h : Name (JointName 1)) :
    SKSharp.Heat.Sites.Admissible (fun L =>
      (CompactTree.twig h).choose (.ofFree s ν) r p (fun R => Φ (twTree side q p U L R))) := by
  have : SFinite (CompactWeights.ofFree s ν).free := (inferInstance : SFinite ν)
  refine ⟨fun t => ?_, ?_⟩
  · have hF : TreeTestMeasurable (fun (c : CompactShape.clocks t) R => Φ (twTree side q p U (CompactShape.realize t c) R)) := by
      intro tR
      exact (tw_cm side q p (CompactTree.ClockMeasurable.const U)
        (cm_realize t measurable_fst) (cm_realize tR measurable_snd)).test (tt_static hΦ)
    exact TreeTestMeasurable.choose_moving hF _ (CompactWeights.ofFree_left_measurable s ν)
      (CompactWeights.ofFree_right_measurable s ν) r measurable_const _
  · obtain ⟨C, hC, hB⟩ := hΦ.bdd
    exact ⟨2 * C, by linarith, fun L => choose_twig_abs s ν hm r h p _ C (fun V => hB _)⟩

private theorem adm_U {Φ : CompactTree (Name (JointName 1)) → ℝ} (hΦ : SKSharp.Heat.Sites.Admissible Φ)
    (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hm : ν.real univ ≤ 1)
    (side : Bool) (q p : ClockLevel) (l r ha hc : Name (JointName 1)) :
    SKSharp.Heat.Sites.Admissible (fun U =>
      (CompactTree.twig ha).choose (.ofFree s ν) l p (fun L =>
        (CompactTree.twig hc).choose (.ofFree s ν) r p (fun R => Φ (twTree side q p U L R)))) := by
  have : SFinite (CompactWeights.ofFree s ν).free := (inferInstance : SFinite ν)
  have hwL := CompactWeights.ofFree_left_measurable s ν
  have hwR := CompactWeights.ofFree_right_measurable s ν
  refine ⟨fun t => ?_, ?_⟩
  · have hF : TreeTestMeasurable (fun (c : CompactShape.clocks t) L =>
        (CompactTree.twig hc).choose (.ofFree s ν) r p
          (fun R => Φ (twTree side q p (CompactShape.realize t c) L R))) := by
      intro tL
      have hF' : TreeTestMeasurable (fun (c : CompactShape.clocks t × CompactShape.clocks tL) R =>
          Φ (twTree side q p (CompactShape.realize t c.1) (CompactShape.realize tL c.2) R)) := by
        intro tR
        exact (tw_cm side q p (cm_realize t (measurable_fst.comp measurable_fst))
          (cm_realize tL (measurable_snd.comp measurable_fst)) (cm_realize tR measurable_snd)).test (tt_static hΦ)
      exact TreeTestMeasurable.choose_moving hF' _ hwL hwR r measurable_const _
    exact TreeTestMeasurable.choose_moving hF _ hwL hwR l measurable_const _
  · obtain ⟨C, hC, hB⟩ := hΦ.bdd
    refine ⟨2 * (2 * C), by linarith, fun U => choose_twig_abs s ν hm l ha p _ _ (fun V => ?_)⟩
    exact choose_twig_abs s ν hm r hc p _ C (fun W => hB _)

mutual
  private def sT (q : ClockLevel) : CompactTree X → Prop
    | .leaf _ => True
    | .fork r cs => q < r ∧ sF r cs
  private def sF (q : ClockLevel) : CompactForest X → Prop
    | .nil => True
    | .cons t ts => sT q t ∧ sF q ts
end

private theorem sT_fork_iff (q r : ClockLevel) (cs : CompactForest X) :
    sT q (CompactTree.fork r cs) ↔ q < r ∧ sF r cs := Iff.rfl

private theorem sF_cons_iff (q : ClockLevel) (t : CompactTree X) (ts : CompactForest X) :
    sF q (CompactForest.cons t ts) ↔ sT q t ∧ sF q ts := Iff.rfl

private theorem sT_leaf (q : ClockLevel) (A : Multiset X) : sT q (CompactTree.leaf A) := trivial

private theorem sF_nil (q : ClockLevel) : sF q (CompactForest.nil : CompactForest X) := trivial

private theorem sT_branchAt {lower r : ClockLevel} (x : X) {T : CompactTree X}
    (h : lower < r) (hT : sT r T) : sT lower (CompactTree.branchAt r x T) :=
  (sT_fork_iff _ _ _).2 ⟨h, (sF_cons_iff _ _ _).2 ⟨hT, (sF_cons_iff _ _ _).2
    ⟨sT_leaf _ _, sF_nil _⟩⟩⟩

mutual
  private theorem choose_congr_s (w : CompactWeights) (x : X) :
      (T : CompactTree X) → (lower : ClockLevel) → (f g : CompactTree X → ℝ) →
      sT lower T → (∀ U, sT lower U → f U = g U) → T.choose w x lower f = T.choose w x lower g
    | .leaf A, lower, f, g, _, h => by
      simp only [CompactTree.choose]
      rw [h _ (sT_leaf _ _)]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc (fun r hr => h _ (sT_branchAt x hr.1 (sT_leaf _ _)))
    | .fork q cs, lower, f, g, hT, h => by
      have hq : lower < q := ((sT_fork_iff _ _ _).1 hT).1
      have hcs : sF q cs := ((sT_fork_iff _ _ _).1 hT).2
      simp only [CompactTree.choose]
      have e0 : CompactTree.chooseChildren w x q cs (fun ds => f (.fork q ds)) =
          CompactTree.chooseChildren w x q cs (fun ds => g (.fork q ds)) :=
        chooseForest_congr_s w x cs q (fun ds => f (.fork q ds)) (fun ds => g (.fork q ds)) hcs
          (fun ds hds => h _ ((sT_fork_iff _ _ _).2 ⟨hq, hds⟩))
      have e1 : f (CompactTree.fork q (CompactForest.cons (CompactTree.twig x) cs)) =
          g (CompactTree.fork q (CompactForest.cons (CompactTree.twig x) cs)) :=
        h _ ((sT_fork_iff _ _ _).2 ⟨hq, (sF_cons_iff _ _ _).2 ⟨sT_leaf _ _, hcs⟩⟩)
      have e2 : (∫ r in Ioo lower q, f (CompactTree.branchAt r x (CompactTree.fork q cs)) ∂w.free) =
          ∫ r in Ioo lower q, g (CompactTree.branchAt r x (CompactTree.fork q cs)) ∂w.free :=
        setIntegral_congr_fun measurableSet_Ioo
          (fun r hr => h _ (sT_branchAt x hr.1 ((sT_fork_iff _ _ _).2 ⟨hr.2, hcs⟩)))
      rw [e0, e1, e2]
  private theorem chooseForest_congr_s (w : CompactWeights) (x : X) :
      (cs : CompactForest X) → (q : ClockLevel) → (f g : CompactForest X → ℝ) →
      sF q cs → (∀ ds, sF q ds → f ds = g ds) →
        CompactTree.chooseChildren w x q cs f = CompactTree.chooseChildren w x q cs g
    | .nil, q, f, g, _, _ => by simp [CompactTree.chooseChildren]
    | .cons t ts, q, f, g, hF, h => by
      have h1 := (sF_cons_iff _ _ _).1 hF
      simp only [CompactTree.chooseChildren]
      rw [choose_congr_s w x t q (fun u => f (.cons u ts)) (fun u => g (.cons u ts)) h1.1
          (fun U hU => h _ ((sF_cons_iff _ _ _).2 ⟨hU, h1.2⟩)),
        chooseForest_congr_s w x ts q (fun us => f (.cons t us)) (fun us => g (.cons t us)) h1.2
          (fun ds hds => h _ ((sF_cons_iff _ _ _).2 ⟨h1.1, hds⟩))]
end

private theorem run_congr_s (w : CompactWeights) (lower : ClockLevel) :
    (xs : List X) → (T : CompactTree X) → (f g : CompactTree X → ℝ) →
    sT lower T → (∀ U, sT lower U → f U = g U) → CompactTree.run w lower xs T f = CompactTree.run w lower xs T g
  | [], T, f, g, hT, h => h T hT
  | x :: xs, T, f, g, hT, h => by
    simp only [CompactTree.run]
    exact choose_congr_s w x T lower _ _ hT (fun U hU => run_congr_s w lower xs U f g hU h)

mutual
  private theorem sT_facts (q : ClockLevel) : (U : CompactTree X) → sT q U →
      U.orderedForks ∧ ∀ r cs, U = .fork r cs → q < r
    | .leaf _, _ => ⟨trivial, fun r cs h => by cases h⟩
    | .fork r cs, h => by
      obtain ⟨hr, hcs⟩ := (sT_fork_iff _ _ _).1 h
      refine ⟨sF_facts r cs hcs, fun r' cs' e => ?_⟩
      cases e
      exact hr
  private theorem sF_facts (q : ClockLevel) : (cs : CompactForest X) → sF q cs →
      CompactTree.orderedForest q cs
    | .nil, _ => trivial
    | .cons t ts, h => by
      obtain ⟨ht, hts⟩ := (sF_cons_iff _ _ _).1 h
      obtain ⟨h1, h2⟩ := sT_facts q t ht
      exact ⟨h2, h1, sF_facts q ts hts⟩
end

private theorem ext_bound (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hs : 0 ≤ s)
    (hm : s + ν.real univ ≤ 1) (q : ClockLevel) (old x y : X) (G : CompactTree X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ U, U.orderedForks → (∀ r cs, U = .fork r cs → q < r) →
      U.labels = x ::ₘ y ::ₘ old ::ₘ 0 → |G U| ≤ B) :
    |(CompactTree.twig old).run (.ofFree s ν) q [x, y] G| ≤ 81 * B := by
  let w := CompactWeights.ofFree s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  have hb0 := CompactWeights.ofFree_bounded s ν
  have hsn : ‖s‖ + ν.real univ ≤ 1 := by rw [Real.norm_of_nonneg hs]; exact hm
  have hw : w.Bounded 1 1 :=
    ⟨zero_le_one, zero_le_one, fun p => (hb0.left p).trans hsn, fun p => (hb0.right p).trans hsn,
      hb0.free.trans (by linarith)⟩
  let G1 : CompactTree X → ℝ := fun U =>
    if U.labels = ↑([x, y] : List X) + (CompactTree.twig old).labels then G U else 0
  have e1 : (CompactTree.twig old).run w q [x, y] G = (CompactTree.twig old).run w q [x, y] G1 :=
    SKSharp.Heat.Sites.run_congr (keep := fun _ => False) w (by simp) q (CompactTree.twig old) trivial G G1
      (fun U _ _ hl => by simp [G1, hl])
  let G2 : CompactTree X → ℝ := fun U => if sT q U then G1 U else 0
  have e2 : (CompactTree.twig old).run w q [x, y] G1 = (CompactTree.twig old).run w q [x, y] G2 :=
    run_congr_s w q [x, y] _ G1 G2 (sT_leaf _ _) (fun U hU => by simp [G2, hU])
  have hb : ∀ U, ‖G2 U‖ ≤ B := by
    intro U
    simp only [G2, G1]
    split_ifs with h1 h2
    · obtain ⟨ho, hq⟩ := sT_facts q U h1
      rw [Real.norm_eq_abs]
      refine hG U ho hq ?_
      rw [h2]; rfl
    · simpa using hB
    · simpa using hB
  have := CompactTree.run_bound w hw hB q [x, y] (CompactTree.twig old) G2 hb 1
    (by simp [CompactTree.twig, CompactTree.size])
  rw [Real.norm_eq_abs, ← e2, ← e1] at this
  refine this.trans (le_of_eq ?_)
  norm_num [compactRunEnvelope]
  ring

private theorem inner_diff {ΦS ΦM : CompactTree (Name (JointName 1)) → ℝ}
    (hS : SKSharp.Heat.Sites.Admissible ΦS) (hM : SKSharp.Heat.Sites.Admissible ΦM)
    (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hm : ν.real univ ≤ 1)
    (side : Bool) (q p : ClockLevel) (U : CompactTree (Name (JointName 1))) (l r : Name (JointName 1))
    (B : ℝ) (hpt : ∀ L R, IsArm p nA l L → IsArm p nC r R →
      |ΦS (twTree side q p U L R) - ΦM (twTree side q p U L R)| ≤ B) :
    |(CompactTree.twig nA).choose (.ofFree s ν) l p (fun L =>
        (CompactTree.twig nC).choose (.ofFree s ν) r p (fun R => ΦS (twTree side q p U L R))) -
      (CompactTree.twig nA).choose (.ofFree s ν) l p (fun L =>
        (CompactTree.twig nC).choose (.ofFree s ν) r p (fun R => ΦM (twTree side q p U L R)))| ≤ 2 * (2 * B) := by
  have eo := (adm_L hS s ν hm side q p U r nC).run_sub (adm_L hM s ν hm side q p U r nC) s ν p [l]
    (CompactTree.twig nA)
  simp only [CompactTree.run] at eo
  rw [← eo]
  refine choose_twig_bound s ν hm l nA p _ _ (fun L hL => ?_)
  have ei := (adm_R hS side q p U L).run_sub (adm_R hM side q p U L) s ν p [r] (CompactTree.twig nC)
  simp only [CompactTree.run] at ei
  rw [← ei]
  exact choose_twig_bound s ν hm r nC p _ _ (fun R hR => hpt L R hL hR)

private theorem free_finite (D : SKUpper.Trial) : IsFiniteMeasure (SKUpper.freeMeasure D) := by
  unfold SKUpper.freeMeasure; infer_instance

private theorem free_mass (D : SKUpper.Trial) :
    (SKUpper.freeMeasure D).real univ = 1 - D.s := by
  rw [measureReal_def]
  unfold SKUpper.freeMeasure
  rw [QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]

private theorem speed_le (D : SKUpper.Trial) (hN : (1:ℝ) ≤ (D.N : ℝ))
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) : SKUpper.scalarSpeed D ≤ D.β ^ 2 := by
  unfold SKUpper.scalarSpeed SKUpper.fieldSpeed SKUpper.incidentVariance SKUpper.oldTime
  have ht : ((D.N : ℝ) - 1) / (D.N : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have e1 : D.β ^ 2 * (1 - D.ρ) * ((D.N : ℝ) - 1) / (D.N : ℝ) =
      D.β ^ 2 * (1 - D.ρ) * (((D.N : ℝ) - 1) / (D.N : ℝ)) := by ring
  have hb : 0 ≤ D.β ^ 2 * (1 - D.ρ) := mul_nonneg (sq_nonneg _) (by linarith [hρ.2])
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left ht hb]

private theorem allCoeff_eq {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) (e : SKSharp.Twig.Arm 1)
    (z : SKSharp.Twig.PairZ) (U : CompactTree (Name (JointName 1))) :
    SKSharp.Twig.allCoeff b e z U =
      (CompactTree.twig nA).choose (.ofFree b.D.s (SKUpper.freeMeasure b.D)) (lftN e.i e.j e.swap e.ex e.ey) z.1
        (fun L => (CompactTree.twig nC).choose (.ofFree b.D.s (SKUpper.freeMeasure b.D))
          (rgtN e.i e.j e.swap e.ex e.ey) z.1 (fun R =>
            SKSharp.Heat.Sites.scalarFactor b.site b.D.profile.val
              (SKSharp.Heat.Sites.pair ((none, false) : JointName 1) ((none, true) : JointName 1)) {e.i, e.j}
              (twTree e.side z.2 z.1 U L R))) := by
  simp only [SKSharp.Twig.allCoeff, SKSharp.Twig.coeff, shortTwigTree_eq]

private theorem full_eq {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) (e : SKSharp.Twig.Arm 1)
    (z : SKSharp.Twig.PairZ) (U : CompactTree (Name (JointName 1))) :
    SKSharp.Twig.full b e z U =
      (CompactTree.twig nA).choose (.ofFree b.D.s (SKUpper.freeMeasure b.D)) (lftN e.i e.j e.swap e.ex e.ey) z.1
        (fun L => (CompactTree.twig nC).choose (.ofFree b.D.s (SKUpper.freeMeasure b.D))
          (rgtN e.i e.j e.swap e.ex e.ey) z.1 (fun R =>
            b.site.m b.D.profile.val
              (SKSharp.Heat.Sites.pair ((none, false) : JointName 1) ((none, true) : JointName 1)) true {e.i, e.j}
              (twTree e.side z.2 z.1 U L R))) := by
  simp only [SKSharp.Twig.full, shortTwigTree_eq]

set_option maxHeartbeats 1000000 in
private theorem diff_bound {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) (e : SKSharp.Twig.Arm 1)
    (z : SKSharp.Twig.PairZ) (hlt : z.2 < z.1) (V : ℝ)
    (hV1 : ((SKUpper.varianceMap b.D z.1 : SKUpper.Level) : ℝ) ≤ V)
    (hV2 : ((SKUpper.varianceMap b.D z.2 : SKUpper.Level) : ℝ) ≤ V) :
    |SKSharp.Twig.exterior b.D z.2 e (SKSharp.Twig.allCoeff b e z) -
      SKSharp.Twig.exterior b.D z.2 e (SKSharp.Twig.full b e z)| ≤
      81 * (2 * (2 * (5 * (b.site.scalarRate * V)))) := by
  have _ := free_finite b.D
  have hmass := free_mass b.D
  have hs := b.D.floorRange
  have hm : (SKUpper.freeMeasure b.D).real univ ≤ 1 := by rw [hmass]; linarith [hs.1]
  have hsm : b.D.s + (SKUpper.freeMeasure b.D).real univ ≤ 1 := by rw [hmass]; linarith
  have hlev : b.site.levelClock = SKUpper.varianceMap b.D :=
    SKSharp.Heat.CompactRow.ofTrial_levelClock b.D b.hr b.ht b.hc
  have hmono : StrictMono b.site.levelClock := by
    rw [hlev]; exact (SKSharp.Heat.CompactRow.trialVarianceClock_properties b.D b.hc).2.1
  have hV0 : 0 ≤ V := le_trans (SKUpper.varianceMap b.D z.2).property.1 hV2
  have hB0 : 0 ≤ 2 * (2 * (5 * (b.site.scalarRate * V))) := by
    have := b.site.scalarRate_pos
    positivity
  have hS := SKSharp.Heat.Sites.scalar_admissible b.site b.D.profile.val
    (SKSharp.Heat.Sites.pair ((none, false) : JointName 1) ((none, true) : JointName 1))
    (fun w => by simp [SKSharp.Heat.Sites.pair, Paper.abs_spinSign]) {e.i, e.j}
  have hM := m_admissible b.site b.D.profile.val
    (SKSharp.Heat.Sites.pair ((none, false) : JointName 1) ((none, true) : JointName 1))
    (fun w => by simp [SKSharp.Heat.Sites.pair, Paper.abs_spinSign]) true {e.i, e.j}
  have hAS := adm_U hS b.D.s (SKUpper.freeMeasure b.D) hm e.side z.2 z.1
    (lftN e.i e.j e.swap e.ex e.ey) (rgtN e.i e.j e.swap e.ex e.ey) nA nC
  have hAM := adm_U hM b.D.s (SKUpper.freeMeasure b.D) hm e.side z.2 z.1
    (lftN e.i e.j e.swap e.ex e.ey) (rgtN e.i e.j e.swap e.ex e.ey) nA nC
  have hrun := hAS.run_sub hAM b.D.s (SKUpper.freeMeasure b.D) z.2 [e.x, e.y] (CompactTree.twig e.old)
  have eA : SKSharp.Twig.allCoeff b e z = fun U => _ := funext (allCoeff_eq b e z)
  have eF : SKSharp.Twig.full b e z = fun U => _ := funext (full_eq b e z)
  unfold SKSharp.Twig.exterior
  rw [eA, eF, ← hrun]
  have hslot : e.slot = 0 := Subsingleton.elim _ _
  have hold : e.old = (Sum.inl ((some 0, e.side) : JointName 1) : Name (JointName 1)) := by
    simp only [SKSharp.Twig.Arm.old, hslot]
  refine ext_bound b.D.s (SKUpper.freeMeasure b.D) hs.1.le hsm z.2 e.old e.x e.y _ _ hB0 ?_
  intro U ho hq hl
  have hU : U.labels = (Sum.inl ((some 0, e.side) : JointName 1) : Name (JointName 1)) ::ₘ
      mark e.i e.ex ::ₘ mark e.j e.ey ::ₘ 0 := by
    rw [hl, ← hold, Multiset.cons_swap e.y e.old, Multiset.cons_swap e.x e.old]
  refine inner_diff hS hM b.D.s (SKUpper.freeMeasure b.D) hm e.side z.2 z.1 U _ _ _ (fun L R hL hR => ?_)
  refine point_bound b.site b.D.profile.val e.i e.j e.distinct e.side e.swap e.ex e.ey z.2 z.1 hlt
    U L R ho hq hU hL hR hmono V ?_ ?_
  · rw [hlev]; exact hV2
  · rw [hlev]; exact hV1

private theorem pointwise_signed {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) (hF : SKSharp.Twig.Full b)
    (e : SKSharp.Twig.Arm 1) (z : SKSharp.Twig.PairZ) (hlt : z.2 < z.1)
    (h1 : z.1 ∈ SKUpper.hardNear b.D b.h f.K.far) (h2 : z.2 ∈ SKUpper.hardNear b.D b.h f.K.far) :
    |SKSharp.Twig.exterior b.D z.2 e (SKSharp.Twig.allCoeff b e z)| ≤
      (9 + 1620 * f.β ^ 2 * |f.K.far|) * b.v := by
  have hv : 0 < b.v := mul_pos (pow_pos (by norm_num) _) b.D.floorRange.1
  have hcdf : SKUpper.cdf b.D z.2 ≤ 2 * b.v := by
    rcases h2.1.2.2 with h | ⟨h, h'⟩
    · exact h.le
    · rw [h']; exact h.le
  have hfv : 0 ≤ f.K.far * b.v := le_trans (SKUpper.varianceMap b.D z.2).property.1 h2.2
  have hd := diff_bound b e z hlt (f.K.far * b.v) h1.2 h2.2
  have hfull := hF e z hlt
  have hrate : b.site.scalarRate ≤ f.β ^ 2 := by
    rw [SKSharp.Heat.CompactRow.ofTrial_scalarRate b.D b.hr b.hN b.ht b.hc]
    have hN1 : (1:ℝ) ≤ (b.D.N : ℝ) := by
      rw [b.hN]; push_cast; linarith [(Nat.cast_nonneg b.row : (0:ℝ) ≤ b.row)]
    have := speed_le b.D hN1 b.ht
    have hβ : b.D.β = f.β := b.node.2.1
    rwa [hβ] at this
  have hr0 : 0 ≤ b.site.scalarRate := b.site.scalarRate_pos.le
  have hfar : f.K.far * b.v ≤ |f.K.far| * b.v := mul_le_mul_of_nonneg_right (le_abs_self _) hv.le
  have hkey : b.site.scalarRate * (f.K.far * b.v) ≤ f.β ^ 2 * (|f.K.far| * b.v) :=
    mul_le_mul hrate hfar hfv (sq_nonneg _)
  have htri := abs_sub_abs_le_abs_sub (SKSharp.Twig.exterior b.D z.2 e (SKSharp.Twig.allCoeff b e z))
    (SKSharp.Twig.exterior b.D z.2 e (SKSharp.Twig.full b e z))
  nlinarith [abs_nonneg (f.K.far), sq_nonneg f.β]

public theorem TwigDisconnected : SKSharp.Twig.DisconnectedStatement := by
  intro f
  refine ⟨9 + 1620 * f.β ^ 2 * |f.K.far|, ?_, ?_⟩
  · have : 0 ≤ 1620 * f.β ^ 2 * |f.K.far| := by positivity
    linarith
  intro b hF π hπ e
  have hle := SKSharp.UpperFlank.selectedPairList_le (χ := π)
    (SKSharp.UpperFlank.pairRank (SKSharp.UpperFlank.earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U))
    (SKSharp.UpperFlank.earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U) b.r b.A b.d 0
  filter_upwards [ae_mono hle hπ.pair] with z hz
  obtain ⟨hlt, hz1, hz2, -⟩ := hz
  exact pointwise_signed b hF e z hlt hz1.1.1.1.1 hz2.1.1.1.1

end SKSharp.Short.Proofs
