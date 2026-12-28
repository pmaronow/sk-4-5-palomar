module
public import SpineLabels
public import KRetainedStrictChoice
public import HeatGridEmbed

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  theorem CompactTree.choose_congr_noClock (w : CompactWeights) (q : ClockLevel) (hq : w.free {q} = 0)
      (z : X) (a : ClockLevel) (T : CompactTree X) (hT : q ∉ T.forkNodes)
      (f g : CompactTree X → ℝ) (he : ∀ U, q ∉ U.forkNodes → f U = g U) :
      T.choose w z a f = T.choose w z a g := by
    have hae : ∀ᵐ r ∂w.free, r ≠ q := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using hq
    cases T with
    | leaf A =>
      rw [CompactTree.choose,CompactTree.choose,he (.leaf (z ::ₘ A)) (by simp [CompactTree.forkNodes])]
      congr 1
      apply integral_congr_ae
      filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self)] with r hr
      apply he
      simp only [CompactTree.branchAt,CompactTree.forkNodes,CompactTree.forestForkNodes,CompactTree.twig,
        Finset.union_empty,Finset.mem_insert,Finset.notMem_empty,or_false]
      exact hr.symm
    | fork r cs =>
      have hn : q ≠ r ∧ q ∉ CompactTree.forestForkNodes cs := by
        simpa only [CompactTree.forkNodes,Finset.mem_insert,not_or] using hT
      have hb : q ∉ (CompactTree.fork r (.cons (.twig z) cs)).forkNodes := by
        simpa only [CompactTree.forkNodes,CompactTree.forestForkNodes,CompactTree.twig,Finset.empty_union] using hT
      rw [CompactTree.choose,CompactTree.choose,he _ hb,
        CompactForest.choose_congr_noClock w q hq z r cs hn.2 _ _
          (fun ds hd => he _ (by simpa only [CompactTree.forkNodes,Finset.mem_insert,not_or] using ⟨hn.1,hd⟩))]
      congr 1
      apply integral_congr_ae
      filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self)] with p hp
      apply he
      simp only [CompactTree.branchAt,CompactTree.forkNodes,CompactTree.forestForkNodes,CompactTree.twig,
        Finset.union_empty,Finset.mem_insert,not_or]
      exact ⟨hp.symm,hn⟩
  termination_by structural T

  theorem CompactForest.choose_congr_noClock (w : CompactWeights) (q : ClockLevel) (hq : w.free {q} = 0)
      (z : X) (a : ClockLevel) (cs : CompactForest X) (hcs : q ∉ CompactTree.forestForkNodes cs)
      (f g : CompactForest X → ℝ) (he : ∀ ds, q ∉ CompactTree.forestForkNodes ds → f ds = g ds) :
      CompactTree.chooseChildren w z a cs f = CompactTree.chooseChildren w z a cs g := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      have hn : q ∉ T.forkNodes ∧ q ∉ CompactTree.forestForkNodes ts := by
        simpa only [CompactTree.forestForkNodes,Finset.mem_union,not_or] using hcs
      have hi (U : CompactTree X) (us : CompactForest X) (hu : q ∉ U.forkNodes)
          (hl : q ∉ CompactTree.forestForkNodes us) : q ∉ CompactTree.forestForkNodes (.cons U us) := by
        simpa only [CompactTree.forestForkNodes,Finset.mem_union,not_or] using ⟨hu,hl⟩
      simp only [CompactTree.chooseChildren]
      rw [CompactTree.choose_congr_noClock w q hq z a T hn.1 _ _ (fun U hu => he _ (hi U ts hu hn.2)),
        CompactForest.choose_congr_noClock w q hq z a ts hn.2 _ _ (fun us hu => he _ (hi T us hn.1 hu))]
  termination_by structural cs
end

namespace Spine

def excludesClock (q : ClockLevel) : Spine X → Prop
  | .hole => True
  | .fork r L S R => q ≠ r ∧ q ∉ CompactTree.forestForkNodes L ∧ S.excludesClock q ∧
      q ∉ CompactTree.forestForkNodes R

theorem outside_congr_noClock (w : CompactWeights) (q : ClockLevel) (hq : w.free {q} = 0)
    (z : X) (a : ClockLevel) (S : Spine X) (hS : S.excludesClock q)
    (f g : Spine X → ℝ) (he : ∀ P, P.excludesClock q → f P = g P) :
    S.outside w z a f = S.outside w z a g := by
  induction S generalizing a f g with
  | hole => rfl
  | fork r L S R ih =>
    have hn : q ≠ r ∧ q ∉ CompactTree.forestForkNodes L ∧ S.excludesClock q ∧
        q ∉ CompactTree.forestForkNodes R := hS
    have hZ : (Spine.fork r (.cons (.twig z) L) S R).excludesClock q := by
      simpa only [excludesClock,CompactTree.forestForkNodes,CompactTree.forkNodes,CompactTree.twig,
        Finset.empty_union] using hn
    simp only [outside]
    rw [ih r hn.2.2.1 _ _ (fun P hP => he (Spine.fork r L P R) ⟨hn.1,hn.2.1,hP,hn.2.2.2⟩),
      CompactForest.choose_congr_noClock w q hq z r L hn.2.1 _ _
        (fun U hU => he (Spine.fork r U S R) ⟨hn.1,hU,hn.2.2.1,hn.2.2.2⟩),
      CompactForest.choose_congr_noClock w q hq z r R hn.2.2.2 _ _
        (fun U hU => he (Spine.fork r L S U) ⟨hn.1,hn.2.1,hn.2.2.1,hU⟩),he (Spine.fork r (.cons (.twig z) L) S R) hZ]
    congr 1
    apply integral_congr_ae
    have hae : ∀ᵐ p ∂w.free, p ≠ q := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using hq
    filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self)] with p hp
    exact he ((Spine.fork r L S R).lb z p) ⟨hp.symm,by simp [CompactTree.forestForkNodes],
      hS,by simp [CompactTree.forestForkNodes,CompactTree.twig,CompactTree.forkNodes]⟩

theorem outside_zero (w : CompactWeights) (z : X) (a : ClockLevel) (S : Spine X) :
    S.outside w z a (fun _ => 0) = 0 := by
  induction S generalizing a with
  | hole => rfl
  | fork q L S R ih =>
    simp only [outside,ih,show (fun _ : CompactForest X => (0:ℝ)) = fun _ => (0:ℝ)*1 by simp,
      CompactTree.chooseForest_mulConst,zero_mul,mul_zero,add_zero,integral_zero,sub_zero]

end Spine
end
end SKSharp.Heat
