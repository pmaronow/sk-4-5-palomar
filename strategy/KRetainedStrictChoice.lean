module
public import KRetainedTieValue
public import ShortThermalIncidence

@[expose] public section

open MeasureTheory Set Filter SKSharp.Heat
open scoped Classical

namespace SKSharp.Heat.CompactTree
noncomputable section

variable {X : Type}

mutual

  def forksAfter (q : ClockLevel) : CompactTree X → Prop
    | .leaf _ => True
    | .fork r cs => q < r ∧ forestAfter q cs

  def forestAfter (q : ClockLevel) : CompactForest X → Prop
    | .nil => True
    | .cons t ts => forksAfter q t ∧ forestAfter q ts
end

mutual
  theorem forksAfter_sharedLevel_gt (q : ClockLevel) (hq : q < 1) (x y : X) (T : CompactTree X)
      (hT : forksAfter q T) : q < sharedLevel x y T := by
    cases T with
    | leaf => exact hq
    | fork r cs => exact forestAfter_sharedLevel_gt q hq r hT.1 x y cs hT.2
  termination_by structural T

  theorem forestAfter_sharedLevel_gt (q : ClockLevel) (hq : q < 1) (r : ClockLevel) (hqr : q < r)
      (x y : X) (cs : CompactForest X) (hcs : forestAfter q cs) : q < sharedLevelForest x y r cs := by
    cases cs with
    | nil => exact hqr
    | cons T ts =>
      unfold sharedLevelForest
      split_ifs
      · exact forksAfter_sharedLevel_gt q hq x y T hcs.1
      · exact forestAfter_sharedLevel_gt q hq r hqr x y ts hcs.2
  termination_by structural cs
end

mutual
  theorem choose_congr_after_labels (w : CompactWeights) (x : X) (q lower : ClockLevel)
      (hl : q ≤ lower) (T : CompactTree X) (hT : T.forksAfter q) (f g : CompactTree X → ℝ)
      (h : ∀ U, U.forksAfter q → U.labels = x ::ₘ T.labels → f U = g U) :
      choose w x lower T f = choose w x lower T g := by
    cases T with
    | leaf A =>
      rw [choose,choose,h (.leaf (x ::ₘ A)) trivial rfl]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      apply h (branchAt r x (.leaf A)) ⟨hl.trans_lt hr.1,trivial,trivial,trivial⟩
      simp only [branchAt,twig,labels,forestLabels,add_zero]
      rw [add_comm,Multiset.cons_add,zero_add]
    | fork r cs =>
      have h₁ : chooseChildren w x r cs (fun ds => f (.fork r ds)) =
          chooseChildren w x r cs (fun ds => g (.fork r ds)) := by
        apply chooseForest_congr_after_labels w x q r hT.1.le cs hT.2
        intro ds hd hl
        exact h _ ⟨hT.1,hd⟩ hl
      have h₂ : f (.fork r (.cons (.twig x) cs)) = g (.fork r (.cons (.twig x) cs)) :=
        h _ ⟨hT.1,trivial,hT.2⟩ (by simp [labels,forestLabels,twig])
      rw [choose,choose,h₁,h₂]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro z hz
      apply h (branchAt z x (.fork r cs)) ⟨hl.trans_lt hz.1,hT,trivial,trivial⟩
      simp only [branchAt,twig,labels,forestLabels,add_zero]
      rw [add_comm,Multiset.cons_add,zero_add]
  termination_by structural T

  theorem chooseForest_congr_after_labels (w : CompactWeights) (x : X) (q lower : ClockLevel)
      (hl : q ≤ lower) (cs : CompactForest X) (hcs : forestAfter q cs) (f g : CompactForest X → ℝ)
      (h : ∀ ds, forestAfter q ds → forestLabels ds = x ::ₘ forestLabels cs → f ds = g ds) :
      chooseChildren w x lower cs f = chooseChildren w x lower cs g := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      rw [chooseChildren,chooseChildren]
      congr 1
      · apply choose_congr_after_labels w x q lower hl T hcs.1
        intro U hU hL
        apply h (.cons U ts) ⟨hU,hcs.2⟩
        simp [forestLabels,hL]
      · apply chooseForest_congr_after_labels w x q lower hl ts hcs.2
        intro ds hD hL
        apply h (.cons T ds) ⟨hcs.1,hD⟩
        simp [forestLabels,hL,Multiset.add_cons]
  termination_by structural cs
end

end
end SKSharp.Heat.CompactTree

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem choose_retained_after_earlierBirth_zero_of_fresh (w : CompactWeights) (lower r q : ClockLevel)
    (hrq : r < q) (hq : w.free {q} = 0) (T : CompactTree X) (x y : X)
    (hxy : x ≠ y) (hx : x ∉ T.labels) (hy : y ∉ T.labels) (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (CompactTree.branchAt r x T) (retainedSplitTest q x y f) = 0 := by
  let W (z : ClockLevel) : ℝ := if z = q then 1 else 0
  have he (U : CompactTree X) : retainedSplitTest q x y f U = laterSplitTest r x y W f U := by
    unfold retainedSplitTest laterSplitTest W
    by_cases hS : U.shareLeaf x y
    · simp [hS]
    · by_cases hL : U.sharedLevel x y = q
      · simp [hS,hL,hrq]
      · simp [hS,hL]
  rw [funext he]
  change CompactTree.choose w y lower (fork₂ r T (.twig x)) (laterSplitTest r x y W f) = 0
  rw [choose_later_only_right w lower r r le_rfl x y hxy T (.twig x) hx hy
    (by simp [CompactTree.twig,CompactTree.labels,hxy.symm])]
  simp_rw [←he]
  rw [show CompactTree.twig x = .leaf (x ::ₘ 0) from rfl,CompactTree.choose]
  have hShared : retainedSplitTest q x y f (fork₂ r T (.leaf (y ::ₘ x ::ₘ 0))) = 0 :=
    retainedSplitTest_zero_of_share q x y f _ (by simp [fork₂,CompactTree.shareLeaf,CompactTree.shareLeafForest])
  rw [hShared,zero_sub,neg_eq_zero]
  apply integral_eq_zero_of_ae
  have hne : ∀ᵐ z : ClockLevel ∂w.free, z ≠ q := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using hq
  filter_upwards [ae_restrict_of_ae hne] with z hz
  apply retainedSplitTest_zero_of_level
  have hs : (fork₂ r T (CompactTree.branchAt z y (.twig x))).sharedLevel x y = z := by
    simp [fork₂,CompactTree.branchAt,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
      CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,hxy,hxy.symm,hx]
  change (fork₂ r T (CompactTree.branchAt z y (.twig x))).sharedLevel x y ≠ q
  rwa [hs]

end
end SKSharp.Scalar
