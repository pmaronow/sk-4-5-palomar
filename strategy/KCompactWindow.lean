module
public import KCompactRetimingTrim
public import KCompactChoiceSupport

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual

  def CompactTree.windowForks (J : Set ClockLevel) : CompactTree X → Multiset ClockLevel
    | .leaf _ => 0
    | .fork q cs => if q ∈ J then q ::ₘ cs.windowForks J else cs.windowForks J

  def CompactForest.windowForks (J : Set ClockLevel) : CompactForest X → Multiset ClockLevel
    | .nil => 0
    | .cons T cs => T.windowForks J+cs.windowForks J
end

@[simp] theorem CompactTree.windowForks_twig (J : Set ClockLevel) (x : X) :
    (CompactTree.twig x).windowForks J = 0 := rfl

@[simp] theorem CompactTree.windowForks_branch (J : Set ClockLevel) (q : ClockLevel) (x : X) (T : CompactTree X)
    (hq : q ∉ J) : (T.branchAt q x).windowForks J = T.windowForks J := by
  simp only [branchAt,windowForks,CompactForest.windowForks,hq,ite_false,windowForks_twig,add_zero]

mutual
  theorem CompactTree.choose_congr_window (w : CompactWeights) (J : Set ClockLevel) (hJ : w.free J = 0)
      (x : X) (a : ClockLevel) (T : CompactTree X) (f g : CompactTree X → ℝ)
      (he : ∀ U, U.windowForks J = T.windowForks J → f U = g U) :
      T.choose w x a f = T.choose w x a g := by
    have hae : ∀ᵐ r ∂w.free, r ∉ J := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hJ
    cases T with
    | leaf A =>
      rw [CompactTree.choose,CompactTree.choose,he (.leaf (x ::ₘ A)) rfl]
      congr 1
      apply integral_congr_ae
      filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self)] with r hr
      exact he _ (CompactTree.windowForks_branch J r x _ hr)
    | fork r cs =>
      have hF (ds : CompactForest X) (hd : ds.windowForks J = cs.windowForks J) :
          (CompactTree.fork r ds).windowForks J = (CompactTree.fork r cs).windowForks J := by
        simp only [CompactTree.windowForks,hd]
      rw [CompactTree.choose,CompactTree.choose,he _ (hF _ (by simp only [CompactForest.windowForks,CompactTree.windowForks_twig,zero_add])),
        CompactForest.choose_congr_window w J hJ x r cs _ _ (fun ds hd => he _ (hF ds hd))]
      congr 1
      apply integral_congr_ae
      filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self)] with p hp
      exact he _ (CompactTree.windowForks_branch J p x _ hp)
  termination_by structural T

  theorem CompactForest.choose_congr_window (w : CompactWeights) (J : Set ClockLevel) (hJ : w.free J = 0)
      (x : X) (a : ClockLevel) (cs : CompactForest X) (f g : CompactForest X → ℝ)
      (he : ∀ ds, ds.windowForks J = cs.windowForks J → f ds = g ds) :
      CompactTree.chooseChildren w x a cs f = CompactTree.chooseChildren w x a cs g := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactTree.chooseChildren]
      rw [CompactTree.choose_congr_window w J hJ x a T _ _ (fun U hU =>
          he (.cons U ts) (by simp only [CompactForest.windowForks,hU])),
        CompactForest.choose_congr_window w J hJ x a ts _ _ (fun us hus =>
          he (.cons T us) (by simp only [CompactForest.windowForks,hus]))]
  termination_by structural cs
end

theorem CompactTree.run_congr_window (w : CompactWeights) (J : Set ClockLevel) (hJ : w.free J = 0)
    (a : ClockLevel) (xs : List X) (T : CompactTree X) (f g : CompactTree X → ℝ)
    (he : ∀ U, U.windowForks J = T.windowForks J → f U = g U) :
    T.run w a xs f = T.run w a xs g := by
  induction xs generalizing T with
  | nil => exact he T rfl
  | cons x xs ih =>
    rw [run,run]
    exact T.choose_congr_window w J hJ x a _ _ (fun U hu => ih U fun V hv => he V (hv.trans hu))

end
end SKSharp.Heat
