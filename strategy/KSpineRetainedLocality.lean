module
public import KSpineRetainedSupport
public import SpineLevel

@[expose] public section

open MeasureTheory Set Multiset SKSharp.Heat
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  theorem CompactTree.sharedLevel_ne_noClock (q : ClockLevel) (hq : q < 1) (x y : X)
      (T : CompactTree X) (hT : q ∉ T.forkNodes) : T.sharedLevel x y ≠ q := by
    cases T with
    | leaf A => exact (ne_of_gt hq)
    | fork p cs =>
      have h : q ≠ p ∧ q ∉ CompactTree.forestForkNodes cs := by
        simpa only [CompactTree.forkNodes,Finset.mem_insert,not_or] using hT
      exact CompactForest.sharedLevel_ne_noClock q hq x y p h.1.symm cs h.2
  termination_by structural T

  theorem CompactForest.sharedLevel_ne_noClock (q : ClockLevel) (hq : q < 1) (x y : X) (p : ClockLevel)
      (hp : p ≠ q) (cs : CompactForest X) (hcs : q ∉ CompactTree.forestForkNodes cs) :
      CompactTree.sharedLevelForest x y p cs ≠ q := by
    cases cs with
    | nil => exact hp
    | cons T ts =>
      have h : q ∉ T.forkNodes ∧ q ∉ CompactTree.forestForkNodes ts := by
        simpa only [CompactTree.forestForkNodes,Finset.mem_union,not_or] using hcs
      rw [CompactTree.sharedLevelForest]
      split_ifs
      · exact CompactTree.sharedLevel_ne_noClock q hq x y T h.1
      · exact CompactForest.sharedLevel_ne_noClock q hq x y p hp ts h.2
  termination_by structural cs
end

namespace Spine

theorem mem_plug (S : Spine X) (T : CompactTree X) {z : X} (hz : z ∈ T.labels) : z ∈ (S.plug T).labels := by
  induction S with
  | hole => exact hz
  | fork q L S R ih =>
    simp only [Spine.plug,CompactTree.labels,Spine.append_labels,CompactTree.forestLabels,Multiset.mem_add]
    exact Or.inr (Or.inl ih)

def omitsOutside (z : X) : Spine X → Prop
  | .hole => True
  | .fork _ L S R => z ∉ CompactTree.forestLabels L ∧ S.omitsOutside z ∧ z ∉ CompactTree.forestLabels R

theorem omitsOutside_of_notMem (S : Spine X) (T : CompactTree X) (z : X) (hz : z ∉ (S.plug T).labels) :
    S.omitsOutside z := by
  induction S with
  | hole => trivial
  | fork p L S R ih =>
    simp only [Spine.plug,CompactTree.labels,Spine.append_labels,CompactTree.forestLabels,Multiset.mem_add,not_or] at hz
    exact ⟨hz.1,ih hz.2.1,hz.2.2⟩

theorem sharedLevel_plug (S : Spine X) (T : CompactTree X) (x y : X)
    (hx : x ∈ T.labels) (hy : y ∈ T.labels) (hS : S.omitsOutside y) :
    (S.plug T).sharedLevel x y = T.sharedLevel x y := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    have hl : ¬(x ∈ CompactTree.forestLabels L ∧ y ∈ CompactTree.forestLabels L) := fun h => hS.1 h.2
    simp only [plug,CompactTree.sharedLevel]
    rw [Rearranged.append_level,Rearranged.skip _ hl,CompactTree.sharedLevelForest,
      ite_eq_left ⟨S.mem_plug T hx,S.mem_plug T hy⟩,ih hS.2.1]

private theorem shareLeafForest_false_of_notMem (x y : X) (L : CompactForest X)
    (hy : y ∉ CompactTree.forestLabels L) : ¬CompactTree.shareLeafForest x y L := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact not_false
  | cons T ts _ ih =>
    simp only [CompactTree.forestLabels,Multiset.mem_add,not_or] at hy
    simp only [CompactTree.shareLeafForest,not_or]
    exact ⟨fun h => hy.1 (SKSharp.Scalar.shareLeaf_mem_labels x y T h).2,ih hy.2⟩

theorem shareLeaf_plug (S : Spine X) (T : CompactTree X) (x y : X)
    (hS : S.omitsOutside y) :
    (S.plug T).shareLeaf x y ↔ T.shareLeaf x y := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    simp only [plug,CompactTree.shareLeaf,Rearranged.append_share,CompactTree.shareLeafForest,
      shareLeafForest_false_of_notMem x y L hS.1,shareLeafForest_false_of_notMem x y R hS.2.2,
      false_or,or_false,ih hS.2.1]

theorem sharedLevel_ne_plug_of_absent (q : ClockLevel) (hq : q < 1) (S : Spine X) (T : CompactTree X)
    (x y : X) (hS : S.excludesClock q) (hT : ¬(x ∈ T.labels ∧ y ∈ T.labels)) (hRoot : S ≠ .hole) :
    (S.plug T).sharedLevel x y ≠ q := by
  induction S with
  | hole => exact False.elim (hRoot rfl)
  | fork p L S R ih =>
    change q ≠ p ∧ q ∉ CompactTree.forestForkNodes L ∧ S.excludesClock q ∧
      q ∉ CompactTree.forestForkNodes R at hS
    have hR := CompactForest.sharedLevel_ne_noClock q hq x y p hS.1.symm R hS.2.2.2
    have h : CompactTree.sharedLevelForest x y p (.cons (S.plug T) R) ≠ q := by
      rw [CompactTree.sharedLevelForest]
      by_cases hs : S = .hole
      · subst S
        change (if x ∈ T.labels ∧ y ∈ T.labels then T.sharedLevel x y else _) ≠ q
        rw [ite_eq_right hT]
        exact hR
      · split_ifs
        · exact ih hS.2.2.1 hs
        · exact hR
    rw [plug,CompactTree.sharedLevel,Rearranged.append_level]
    exact CompactForest.sharedLevel_ne_noClock q hq x y _ h L hS.2.1

theorem retainedSplit_plug (q : ClockLevel) (S : Spine X) (T : CompactTree X) (x y : X)
    (hx : x ∈ T.labels) (hy : y ∈ T.labels) (hS : S.omitsOutside y) (f : CompactTree X → ℝ) :
    SKSharp.Scalar.retainedSplitTest q x y f (S.plug T) =
      SKSharp.Scalar.retainedSplitTest q x y (fun U => f (S.plug U)) T := by
  simp only [SKSharp.Scalar.retainedSplitTest,S.sharedLevel_plug T x y hx hy hS,S.shareLeaf_plug T x y hS]

private theorem outside_retained_zero (w : CompactWeights) (q : ClockLevel) (hq1 : q < 1)
    (hq : w.free {q} = 0) (z : X) (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (x y : X) (hS : S.excludesClock q) (hT : ¬(x ∈ T.labels ∧ y ∈ T.labels)) (f : CompactTree X → ℝ) :
    S.outside w z a (fun P => SKSharp.Scalar.retainedSplitTest q x y f (P.plug T)) = 0 := by
  cases S with
  | hole => rfl
  | fork p L S R =>
    let P₀ := Spine.fork p L S R
    have hpop : P₀.excludesClock q := hS
    let H (P : Spine X) :=
      if P = .hole then SKSharp.Scalar.retainedSplitTest q x y f (P.plug T) else 0
    have he₁ : P₀.outside w z a (fun P => SKSharp.Scalar.retainedSplitTest q x y f (P.plug T)) =
        P₀.outside w z a H := by
      apply outside_congr_noClock w q hq z a P₀ hpop
      intro P hP
      by_cases h : P = .hole
      · exact (ite_eq_left h).symm
      · rw [show H P = 0 from ite_eq_right h]
        exact SKSharp.Scalar.retainedSplitTest_zero_of_level q x y f _
          (P.sharedLevel_ne_plug_of_absent q hq1 T x y hP hT h)
    have he₂ : P₀.outside w z a H = 0 := by
      unfold P₀
      simp only [outside,H]
      have hnod (U : Spine X) (ls rs : CompactForest X) (r : ClockLevel) :
          (Spine.fork r ls U rs) ≠ .hole := by intro h; cases h
      simp only [hnod,ite_false,outside_zero,
        show (fun _ : CompactForest X => (0:ℝ)) = fun _ => (0:ℝ)*1 by simp,
        CompactTree.chooseForest_mulConst,zero_mul,mul_zero,add_zero,integral_zero,sub_zero,lb]
    exact he₁.trans he₂

private theorem choose_retained_inside (w : CompactWeights) (q : ClockLevel) (hq1 : q < 1)
    (hq : w.free {q} = 0) (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (x y : X) (hS : S.excludesClock q) (hYs : S.omitsOutside y)
    (hx : x ∈ T.labels) (hy : y ∉ T.labels) (f : CompactTree X → ℝ) :
    (S.plug T).choose w y a (SKSharp.Scalar.retainedSplitTest q x y f) =
      T.choose w y (S.cut a) (SKSharp.Scalar.retainedSplitTest q x y (fun U => f (S.plug U))) := by
  rw [S.split w y a T, outside_retained_zero w q hq1 hq y a S T x y hS (fun h => hy h.2),add_zero]
  apply CompactTree.choose_congr_on_labels
  intro U hU
  have hxU : x ∈ U.labels := by rw [hU]; exact Multiset.mem_cons_of_mem hx
  have hyU : y ∈ U.labels := by rw [hU]; exact Multiset.mem_cons_self _ _
  exact S.retainedSplit_plug q U x y hxU hyU hYs f

private theorem choose_retained_after_outside (w : CompactWeights) (q : ClockLevel) (hq1 : q < 1)
    (hq : w.free {q} = 0) (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (x y : X) (hxy : x ≠ y) (hS : S.excludesClock q) (hNonempty : S ≠ .hole) (hx : x ∉ T.labels) (f : CompactTree X → ℝ) :
    (S.plug T).choose w y a (SKSharp.Scalar.retainedSplitTest q x y f) = 0 := by
  cases S with
  | hole => exact False.elim (hNonempty rfl)
  | fork p L S R =>
    let P := Spine.fork p L S R
    have hpop : P.excludesClock q := hS
    have hNon : P ≠ .hole := by
      change Spine.fork p L S R ≠ .hole
      intro h
      cases h
    change (P.plug T).choose w y a (SKSharp.Scalar.retainedSplitTest q x y f) = 0
    rw [P.split w y a T, outside_retained_zero w q hq1 hq y a P T x y hpop (fun h => hx h.1),add_zero]
    apply (CompactTree.choose_congr_on_labels w y (P.cut a) T _ (fun _ => 0) _).trans
      (by simpa only [zero_mul] using CompactTree.choose_mulConst w y (P.cut a) T 0 (fun _ => 1))
    intro U hU
    have hxU : x ∉ U.labels := by rw [hU]; exact fun h => (Multiset.mem_cons.mp h).elim hxy hx
    exact SKSharp.Scalar.retainedSplitTest_zero_of_level q x y f _
      (P.sharedLevel_ne_plug_of_absent q hq1 U x y hpop (fun h => hxU h.1) hNon)

set_option maxHeartbeats 1050000 in

theorem run_retained_inside (w : CompactWeights) (q : ClockLevel) (hq1 : q < 1)
    (hq : w.free {q} = 0) (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (x y : X) (hxy : x ≠ y) (hS : S.excludesClock q)
    (hx : x ∉ T.labels) (hy : y ∉ T.labels) (hYs : S.omitsOutside y) (f : CompactTree X → ℝ) :
    (S.plug T).run w a [x,y] (SKSharp.Scalar.retainedSplitTest q x y f) =
      T.run w (S.cut a) [x,y] (SKSharp.Scalar.retainedSplitTest q x y (fun U => f (S.plug U))) := by
  let E := SKSharp.Scalar.retainedSplitTest q x y f
  let G (P : Spine X) := (P.plug T).choose w y a E
  have hOut : S.outside w x a G = 0 := by
    cases S with
    | hole => rfl
    | fork p L S R =>
      let P₀ := Spine.fork p L S R
      let H (P : Spine X) := if P = .hole then G P else 0
      have h₁ : P₀.outside w x a G = P₀.outside w x a H := by
        apply outside_congr_noClock w q hq x a P₀ hS
        intro P hP
        by_cases h : P = .hole
        · exact (ite_eq_left h).symm
        · rw [show H P = 0 from ite_eq_right h]
          exact choose_retained_after_outside w q hq1 hq a P T x y hxy hP h hx f
      have h₂ : P₀.outside w x a H = 0 := by
        unfold P₀
        simp only [outside,H]
        have hnod (U : Spine X) (ls rs : CompactForest X) (r : ClockLevel) :
            (Spine.fork r ls U rs) ≠ .hole := by intro h; cases h
        simp only [hnod,ite_false,outside_zero,
          show (fun _ : CompactForest X => (0:ℝ)) = fun _ => (0:ℝ)*1 by simp,
          CompactTree.chooseForest_mulConst,zero_mul,mul_zero,add_zero,integral_zero,sub_zero,lb]
      exact h₁.trans h₂
  simp only [CompactTree.run]
  change (S.plug T).choose w x a (fun U => U.choose w y a E) = _
  rw [S.split w x a T,show S.outside w x a (fun U => (U.plug T).choose w y a E) = 0 from hOut,add_zero]
  apply CompactTree.choose_congr_on_labels
  intro U hU
  have hxU : x ∈ U.labels := by rw [hU]; exact Multiset.mem_cons_self _ _
  have hyU : y ∉ U.labels := by rw [hU]; exact fun h => (Multiset.mem_cons.mp h).elim (Ne.symm hxy) hy
  exact choose_retained_inside w q hq1 hq a S U x y hS hYs hxU hyU f

end Spine
end
end SKSharp.Heat
