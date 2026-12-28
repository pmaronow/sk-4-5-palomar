module
public import KCompactRunLinear
public import HeatCubicAbsWindow

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree

variable {X : Type}

def CompactWeights.omitWindow (w : CompactWeights) (J : Set ClockLevel) : CompactWeights :=
  ⟨w.free.restrict Jᶜ,w.left,w.right⟩

theorem CompactWeights.omitWindow_null (w : CompactWeights) (J : Set ClockLevel) (hJ : MeasurableSet J) :
    (w.omitWindow J).free J=0 := by
  change w.free.restrict Jᶜ J=0
  rw [Measure.restrict_apply hJ, inter_compl_self,measure_empty]

private theorem withoutPocket_edge (ν : Measure ClockLevel) (I J : Set ClockLevel)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (f g : ClockLevel → ℝ)
    (h : ∀ q ∈ I, f q = if q∈J then 0 else g q) :
    (∫ q in I,f q ∂ν)=∫ q in I,g q ∂(ν.restrict Jᶜ) := by
  have H : ∀ᵐ q ∂ν.restrict I, f q = Jᶜ.indicator g q := by
    apply ae_restrict_of_forall_mem hI
    intro q hq
    rw [h q hq]
    by_cases hp : q∈J
    · rw [ite_eq_left hp,indicator_of_notMem (not_not_intro hp)]
    · rw [ite_eq_right hp,indicator_of_mem hp]
  rw [integral_congr_ae H,integral_indicator hJ.compl,Measure.restrict_restrict hJ.compl,Measure.restrict_restrict hI,inter_comm]

mutual
  theorem CompactTree.choose_congr_window_le (w : CompactWeights) (J : Set ClockLevel)
      (x : X) (a : ClockLevel) (T : CompactTree X) (f g : CompactTree X → ℝ)
      (he : ∀ U,T.windowForks J≤U.windowForks J → f U=g U) :
      T.choose w x a f=T.choose w x a g := by
    have hB (q : ClockLevel) : T.windowForks J≤(T.branchAt q x).windowForks J := by
      by_cases h : q∈J
      · simpa only [branchAt,windowForks,CompactForest.windowForks,h,ite_true,windowForks_twig,add_zero] using (lt_cons_self (T.windowForks J) q).le
      · rw [windowForks_branch J q x T h]
    cases T with
    | leaf A =>
      simp only [CompactTree.choose,he (.leaf (x ::ₘ A)) le_rfl]
      congr 1
      exact integral_congr_ae (.of_forall fun q => he _ (hB q))
    | fork r cs =>
      have hF (ds : CompactForest X) (hd : cs.windowForks J≤ds.windowForks J) :
          (CompactTree.fork r cs).windowForks J≤(CompactTree.fork r ds).windowForks J := by
        by_cases h : r∈J
        · simpa only [windowForks,h,ite_true,cons_le_cons_iff]
        · simpa only [windowForks,h,ite_false]
      rw [CompactTree.choose,CompactTree.choose,he _ (hF _ (by simp only [CompactForest.windowForks,windowForks_twig,zero_add,le_rfl])),
        CompactForest.choose_congr_window_le w J x r cs _ _ (fun ds hd => he _ (hF ds hd))]
      congr 1
      exact integral_congr_ae (.of_forall fun q => he _ (hB q))
  termination_by structural T

  theorem CompactForest.choose_congr_window_le (w : CompactWeights) (J : Set ClockLevel)
      (x : X) (a : ClockLevel) (cs : CompactForest X) (f g : CompactForest X → ℝ)
      (he : ∀ ds,cs.windowForks J≤ds.windowForks J → f ds=g ds) :
      CompactTree.chooseChildren w x a cs f=CompactTree.chooseChildren w x a cs g := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactTree.chooseChildren]
      rw [CompactTree.choose_congr_window_le w J x a T _ _ (fun U hU =>
          he (.cons U ts) (by exact add_le_add_left hU (ts.windowForks J))),
        CompactForest.choose_congr_window_le w J x a ts _ _ (fun us hU =>
          he (.cons T us) (by exact add_le_add_right hU (T.windowForks J)))]
  termination_by structural cs
end

theorem CompactTree.run_congr_window_le (w : CompactWeights) (J : Set ClockLevel)
    (a : ClockLevel) (xs : List X) (T : CompactTree X) (f g : CompactTree X → ℝ)
    (he : ∀ U,T.windowForks J≤U.windowForks J → f U=g U) :
    T.run w a xs f=T.run w a xs g := by
  induction xs generalizing T with
  | nil => exact he T le_rfl
  | cons x xs ih =>
    rw [run,run]
    exact T.choose_congr_window_le w J x a _ _ (fun U hU => ih U fun V hV => he V (hU.trans hV))

mutual
  theorem CompactTree.choose_restrict_window (w : CompactWeights) (J : Set ClockLevel) (hJ : MeasurableSet J)
      (x : X) (a : ClockLevel) (T : CompactTree X) (f g : CompactTree X → ℝ)
      (he : ∀ U,T.windowForks J≤U.windowForks J → f U=if U.windowForks J=T.windowForks J then g U else 0) :
      T.choose w x a f=T.choose (w.omitWindow J) x a g := by
    have hB (q : ClockLevel) : f (T.branchAt q x) = if q∈J then 0 else g (T.branchAt q x) := by
      by_cases h : q∈J
      · have eq : (T.branchAt q x).windowForks J=q ::ₘ T.windowForks J := by
          simp [branchAt,windowForks,CompactForest.windowForks,h]
        have ht : T.windowForks J < (T.branchAt q x).windowForks J := by rw [eq]; exact lt_cons_self _ _
        rw [he _ ht.le,ite_eq_right (ne_of_gt ht),ite_eq_left h]
      · have ht := windowForks_branch J q x T h
        rw [he _ ht.ge,ite_eq_left ht,ite_eq_right h]
    cases T with
    | leaf A =>
      rw [CompactTree.choose,CompactTree.choose,he (.leaf (x ::ₘ A)) le_rfl,ite_eq_left (show (CompactTree.leaf (x ::ₘ A)).windowForks J=(CompactTree.leaf A).windowForks J from rfl)]
      exact congrArg (_ - ·) (withoutPocket_edge w.free _ J measurableSet_Ioc hJ _ _ (fun q _ => hB q))
    | fork r cs =>
      have hF (ds : CompactForest X) (hd : cs.windowForks J≤ds.windowForks J) :
          (CompactTree.fork r cs).windowForks J≤(CompactTree.fork r ds).windowForks J := by
        by_cases h : r∈J
        · simpa only [windowForks,h,ite_true,cons_le_cons_iff]
        · simpa only [windowForks,h,ite_false]
      have hFk : (CompactTree.fork r (.cons (twig x) cs)).windowForks J = (CompactTree.fork r cs).windowForks J := by
        simp only [windowForks,CompactForest.windowForks,windowForks_twig,zero_add]
      rw [CompactTree.choose,CompactTree.choose,he _ hFk.ge,ite_eq_left hFk,
        CompactForest.choose_restrict_window w J hJ x r cs (fun ds => f (.fork r ds)) (fun ds => g (.fork r ds)) (fun ds hd => by
          rw [he _ (hF ds hd)]
          by_cases h : r∈J <;> simp only [windowForks,h,ite_true,ite_false,cons_inj_right])]
      exact congrArg (_ - ·) (withoutPocket_edge w.free _ J measurableSet_Ioo hJ _ _ (fun q _ => hB q))
  termination_by structural T

  theorem CompactForest.choose_restrict_window (w : CompactWeights) (J : Set ClockLevel) (hJ : MeasurableSet J)
      (x : X) (a : ClockLevel) (cs : CompactForest X) (f g : CompactForest X → ℝ)
      (he : ∀ ds,cs.windowForks J≤ds.windowForks J → f ds=if ds.windowForks J=cs.windowForks J then g ds else 0) :
      CompactTree.chooseChildren w x a cs f=CompactTree.chooseChildren (w.omitWindow J) x a cs g := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactTree.chooseChildren]
      rw [CompactTree.choose_restrict_window w J hJ x a T (fun U => f (.cons U ts)) (fun U => g (.cons U ts)) (fun U hU => by
          rw [he (.cons U ts) (by exact add_le_add_left hU (ts.windowForks J))]
          simp only [CompactForest.windowForks,add_right_cancel_iff]),
        CompactForest.choose_restrict_window w J hJ x a ts (fun us => f (.cons T us)) (fun us => g (.cons T us)) (fun us hU => by
          rw [he (.cons T us) (by exact add_le_add_right hU (T.windowForks J))]
          simp only [CompactForest.windowForks,add_left_cancel_iff])]
  termination_by structural cs
end

theorem CompactTree.run_restrict_window (w : CompactWeights) (J : Set ClockLevel) (hJ : MeasurableSet J)
    (a : ClockLevel) (xs : List X) (T : CompactTree X) (f : CompactTree X → ℝ) :
    T.run w a xs (fun U => if U.windowForks J=T.windowForks J then f U else 0)=
      T.run (w.omitWindow J) a xs f := by
  induction xs generalizing T with
  | nil => simp only [run,ite_true]
  | cons x xs ih =>
    rw [run,run]
    apply T.choose_restrict_window w J hJ x a
    intro U hU
    by_cases h : U.windowForks J=T.windowForks J
    · rw [ite_eq_left h,← h]
      exact ih U
    · rw [ite_eq_right h]
      have hZero : U.run w a xs (fun _ => 0)=0 := by
        simpa only [zero_mul] using (U.run_mulConst w a xs (fun _ => 0) 0)
      refine (U.run_congr_window_le w J a xs _ (fun _ => 0) (fun V hV => ?_)).trans hZero
      exact ite_eq_right (fun hv => h (le_antisymm (hv ▸ hV) hU))

end
end SKSharp.Heat
