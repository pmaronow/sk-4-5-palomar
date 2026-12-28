module
public import KEarlierGeometry

@[expose] public section

open MeasureTheory Set Multiset SKSharp.Heat Paper
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def laterSplitTest (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ)
    (f : CompactTree X → ℝ) (T : CompactTree X) : ℝ :=
  if ¬T.shareLeaf x y ∧ q < T.sharedLevel x y then W (T.sharedLevel x y)*f T else 0

def scalarPairLaterAtFork (q z : ClockLevel) (o p x y : X) : CompactTree X :=
  fork₃ q (scalarPairTree x y z) (.twig o) (.twig p)

theorem laterSplitTest_eq_zero_of_level (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ)
    (f : CompactTree X → ℝ) (T : CompactTree X) (h : T.sharedLevel x y ≤ q) :
    laterSplitTest q x y W f T = 0 := by
  simp [laterSplitTest,not_lt_of_ge h]

theorem laterSplitTest_eq_zero_of_share (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ)
    (f : CompactTree X → ℝ) (T : CompactTree X) (h : T.shareLeaf x y) :
    laterSplitTest q x y W f T = 0 := by
  simp [laterSplitTest,h]

theorem sharedLevel_fork₂_separated (q : ClockLevel) (x y : X) (S T : CompactTree X)
    (hS : ¬(x ∈ S.labels ∧ y ∈ S.labels)) (hT : ¬(x ∈ T.labels ∧ y ∈ T.labels)) :
    (fork₂ q S T).sharedLevel x y = q := by
  classical
  simp [fork₂,CompactTree.sharedLevel,CompactTree.sharedLevelForest,hS,hT]

theorem choose_later_only_left (w : CompactWeights) (lower q p : ClockLevel) (hp : p ≤ q)
    (x y : X) (hxy : x ≠ y) (S T : CompactTree X)
    (hyS : y ∉ S.labels) (hxT : x ∉ T.labels) (hyT : y ∉ T.labels)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (fork₂ p S T) (laterSplitTest q x y W f) =
      CompactTree.choose w y p S (fun U => laterSplitTest q x y W f (fork₂ p U T)) := by
  classical
  let g := laterSplitTest q x y W f
  have hOther : CompactTree.choose w y p T (fun U => g (fork₂ p S U)) = 0 := by
    have he : CompactTree.choose w y p T (fun U => g (fork₂ p S U)) =
        CompactTree.choose w y p T (fun _ => 0) := by
      apply CompactTree.choose_congr_on_labels
      intro U hu
      have hxU : x ∉ U.labels := by rw [hu]; simp [hxy,hxT]
      exact laterSplitTest_eq_zero_of_level q x y W f _ (by
        rw [sharedLevel_fork₂_separated p x y S U (fun e => hyS e.2) (fun e => hxU e.1)]
        exact hp)
    rw [he]
    simpa only [zero_mul] using CompactTree.choose_mulConst w y p T 0 (fun _ => 1)
  have hNew : g (fork₃ p (.twig y) S T) = 0 := by
    apply laterSplitTest_eq_zero_of_level
    have he : (fork₃ p (.twig y) S T).sharedLevel x y = p := by
      simp [fork₃,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
        CompactTree.twig,CompactTree.labels,hxy,hyS,hyT]
    rw [he]
    exact hp
  have hEarly : (∫ r in Ioo lower p, g (CompactTree.branchAt r y (fork₂ p S T)) ∂w.free) = 0 := by
    have hY : y ∉ (fork₂ p S T).labels := by simp [fork₂,CompactTree.labels,CompactTree.forestLabels,hyS,hyT]
    calc
      _ = ∫ _ in Ioo lower p, (0:ℝ) ∂w.free := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        apply laterSplitTest_eq_zero_of_level
        rw [sharedLevel_branchAt_new_right r x y (fork₂ p S T) hxy hY]
        exact hr.2.le.trans hp
      _ = 0 := integral_zero _ _
  change CompactTree.choose w y lower (fork₂ p S T) g = _
  simp only [fork₂,CompactTree.choose,CompactTree.chooseChildren,CompactForest.length,Nat.cast_succ,
    Nat.cast_zero,zero_add,add_zero]
  change CompactTree.choose w y p S (fun U => g (fork₂ p U T))+
    CompactTree.choose w y p T (fun U => g (fork₂ p S U))+
    (w.left p-(1+1)*w.right p)*g (fork₃ p (.twig y) S T)-
    (∫ r in Ioo lower p, g (CompactTree.branchAt r y (fork₂ p S T)) ∂w.free) = _
  rw [hOther,hNew,hEarly,mul_zero,add_zero,sub_zero]
  simp only [add_zero,g,fork₂]

theorem choose_later_only_right (w : CompactWeights) (lower q p : ClockLevel) (hp : p ≤ q)
    (x y : X) (hxy : x ≠ y) (S T : CompactTree X)
    (hxS : x ∉ S.labels) (hyS : y ∉ S.labels) (hyT : y ∉ T.labels)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (fork₂ p S T) (laterSplitTest q x y W f) =
      CompactTree.choose w y p T (fun U => laterSplitTest q x y W f (fork₂ p S U)) := by
  classical
  let g := laterSplitTest q x y W f
  have hOther : CompactTree.choose w y p S (fun U => g (fork₂ p U T)) = 0 := by
    have he : CompactTree.choose w y p S (fun U => g (fork₂ p U T)) =
        CompactTree.choose w y p S (fun _ => 0) := by
      apply CompactTree.choose_congr_on_labels
      intro U hu
      have hxU : x ∉ U.labels := by rw [hu]; simp [hxy,hxS]
      exact laterSplitTest_eq_zero_of_level q x y W f _ (by
        rw [sharedLevel_fork₂_separated p x y U T (fun e => hxU e.1) (fun e => hyT e.2)]
        exact hp)
    rw [he]
    simpa only [zero_mul] using CompactTree.choose_mulConst w y p S 0 (fun _ => 1)
  have hNew : g (fork₃ p (.twig y) S T) = 0 := by
    apply laterSplitTest_eq_zero_of_level
    have he : (fork₃ p (.twig y) S T).sharedLevel x y = p := by
      simp [fork₃,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
        CompactTree.twig,CompactTree.labels,hxy,hyS,hyT]
    rw [he]
    exact hp
  have hEarly : (∫ r in Ioo lower p, g (CompactTree.branchAt r y (fork₂ p S T)) ∂w.free) = 0 := by
    have hY : y ∉ (fork₂ p S T).labels := by simp [fork₂,CompactTree.labels,CompactTree.forestLabels,hyS,hyT]
    calc
      _ = ∫ _ in Ioo lower p, (0:ℝ) ∂w.free := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        apply laterSplitTest_eq_zero_of_level
        rw [sharedLevel_branchAt_new_right r x y (fork₂ p S T) hxy hY]
        exact hr.2.le.trans hp
      _ = 0 := integral_zero _ _
  change CompactTree.choose w y lower (fork₂ p S T) g = _
  simp only [fork₂,CompactTree.choose,CompactTree.chooseChildren,CompactForest.length,Nat.cast_succ,
    Nat.cast_zero,zero_add,add_zero]
  change CompactTree.choose w y p S (fun U => g (fork₂ p U T))+
    CompactTree.choose w y p T (fun U => g (fork₂ p S U))+
    (w.left p-(1+1)*w.right p)*g (fork₃ p (.twig y) S T)-
    (∫ r in Ioo lower p, g (CompactTree.branchAt r y (fork₂ p S T)) ∂w.free) = _
  rw [hOther,hNew,hEarly,mul_zero,zero_add,add_zero,sub_zero]
  rfl

theorem laterSplitTest_pairCommonBirth (r z q : ClockLevel) (o p x y : X)
    (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    laterSplitTest q x y W f (scalarPairCommonBirth r z q o p x y) =
      if q < z then W z*f (scalarPairCommonBirth r z q o p x y) else 0 := by
  have hs : (scalarPairCommonBirth r z q o p x y).sharedLevel x y = z := by
    simp [scalarPairCommonBirth,fork₂,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
      scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,hxy,hxy.symm,hxo,hxp]
  have hne : ¬(scalarPairCommonBirth r z q o p x y).shareLeaf x y := by
    simp [scalarPairCommonBirth,fork₂,scalarPairTree,CompactTree.shareLeaf,CompactTree.shareLeafForest,
      CompactTree.twig,hxy,hxy.symm,hxo,hxp,hyo,hyp]
  simp only [laterSplitTest,hs,hne,not_false_eq_true,true_and]

theorem choose_later_inside_first_birth (w : CompactWeights) (lower r q : ClockLevel)
    (hrq : r < q) (o p x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p)
    (hyo : y ≠ o) (hyp : y ≠ p) (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (CompactTree.branchAt r x (scalarPairTree o p q))
      (laterSplitTest q x y W f) =
      -∫ z in Ioc q 1, W z*f (scalarPairCommonBirth r z q o p x y) ∂w.free := by
  let T := scalarPairTree o p q
  let g := laterSplitTest q x y W f
  have hTx : x ∉ T.labels := by simp [T,scalarPairTree_labels,hxo,hxp]
  have hTy : y ∉ T.labels := by simp [T,scalarPairTree_labels,hyo,hyp]
  change CompactTree.choose w y lower (fork₂ r T (.twig x)) g = _
  rw [choose_later_only_right w lower q r hrq.le x y hxy T (.twig x) hTx hTy
      (by simp [CompactTree.twig,CompactTree.labels,hxy.symm])]
  rw [CompactTree.twig,CompactTree.choose]
  have hzero : g (fork₂ r T (.leaf (y ::ₘ x ::ₘ 0))) = 0 := by
    apply laterSplitTest_eq_zero_of_share
    simp [fork₂,CompactTree.shareLeaf,CompactTree.shareLeafForest]
  change g (fork₂ r T (.leaf (y ::ₘ x ::ₘ 0)))-
    (∫ z in Ioc r 1, g (fork₂ r T (CompactTree.branchAt z y (.leaf (x ::ₘ 0)))) ∂w.free) = _
  rw [hzero,zero_sub]
  congr 1
  let F (z : ClockLevel) := W z*f (scalarPairCommonBirth r z q o p x y)
  have he (z : ClockLevel) :
      g (fork₂ r T (CompactTree.branchAt z y (.leaf (x ::ₘ 0)))) = (Ioi q).indicator F z :=
    laterSplitTest_pairCommonBirth r z q o p x y hxy hxo hxp hyo hyp W f
  change (∫ z in Ioc r 1, g (fork₂ r T (CompactTree.branchAt z y (.leaf (x ::ₘ 0)))) ∂w.free) = _
  rw [funext he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he' : Ioi q ∩ Ioc r 1 = Ioc q 1 := Set.ext fun _ =>
    ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hrq.trans h.1,h.2⟩⟩
  rw [he']

theorem laterSplitTest_pairLaterAtFork (q z : ClockLevel) (o p x y : X)
    (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    laterSplitTest q x y W f (scalarPairLaterAtFork q z o p x y) =
      if q < z then W z*f (scalarPairLaterAtFork q z o p x y) else 0 := by
  have hs : (scalarPairLaterAtFork q z o p x y).sharedLevel x y = z := by
    simp [scalarPairLaterAtFork,fork₃,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
      scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,hxy,hxy.symm]
  have hne : ¬(scalarPairLaterAtFork q z o p x y).shareLeaf x y := by
    simp [scalarPairLaterAtFork,fork₃,scalarPairTree,CompactTree.shareLeaf,CompactTree.shareLeafForest,
      CompactTree.twig,hxy,hxy.symm,hxo,hxp,hyo,hyp]
  simp only [laterSplitTest,hs,hne,not_false_eq_true,true_and]

theorem choose_later_inside_retained_birth (w : CompactWeights) (lower q : ClockLevel)
    (o p x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p)
    (hyo : y ≠ o) (hyp : y ≠ p) (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (fork₃ q (.twig x) (.twig o) (.twig p)) (laterSplitTest q x y W f) =
      -∫ z in Ioc q 1, W z*f (scalarPairLaterAtFork q z o p x y) ∂w.free := by
  let g := laterSplitTest q x y W f
  have hOther₁ : CompactTree.choose w y q (.twig o) (fun U => g (fork₃ q (.twig x) U (.twig p))) = 0 := by
    have he : CompactTree.choose w y q (.twig o) (fun U => g (fork₃ q (.twig x) U (.twig p))) =
        CompactTree.choose w y q (.twig o) (fun _ => 0) := by
      apply CompactTree.choose_congr_on_labels
      intro U hu
      have hxU : x ∉ U.labels := by rw [hu]; simp [CompactTree.twig,CompactTree.labels,hxy,hxo]
      apply laterSplitTest_eq_zero_of_level
      have h : (fork₃ q (.twig x) U (.twig p)).sharedLevel x y = q := by
        simp [fork₃,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,
          CompactTree.labels,hxy.symm,hxU,hxp]
      rw [h]
    rw [he]
    simpa only [zero_mul] using CompactTree.choose_mulConst w y q (.twig o) 0 (fun _ => 1)
  have hOther₂ : CompactTree.choose w y q (.twig p) (fun U => g (fork₃ q (.twig x) (.twig o) U)) = 0 := by
    have he : CompactTree.choose w y q (.twig p) (fun U => g (fork₃ q (.twig x) (.twig o) U)) =
        CompactTree.choose w y q (.twig p) (fun _ => 0) := by
      apply CompactTree.choose_congr_on_labels
      intro U hu
      have hxU : x ∉ U.labels := by rw [hu]; simp [CompactTree.twig,CompactTree.labels,hxy,hxp]
      apply laterSplitTest_eq_zero_of_level
      have h : (fork₃ q (.twig x) (.twig o) U).sharedLevel x y = q := by
        simp [fork₃,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,
          CompactTree.labels,hxy.symm,hxU,hxo]
      rw [h]
    rw [he]
    simpa only [zero_mul] using CompactTree.choose_mulConst w y q (.twig p) 0 (fun _ => 1)
  have hNew : g (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p)) = 0 := by
    apply laterSplitTest_eq_zero_of_level
    have hs : (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p)).sharedLevel x y = q := by
      simp [fork₄,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,
        CompactTree.labels,hxy,hxy.symm,hxo,hxp]
    rw [hs]
  have hY : y ∉ (fork₃ q (.twig x) (.twig o) (.twig p)).labels := by
    simp [fork₃,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,hxy.symm,hyo,hyp]
  have hEarly : (∫ r in Ioo lower q, g (CompactTree.branchAt r y (fork₃ q (.twig x) (.twig o) (.twig p))) ∂w.free) = 0 := by
    calc
      _ = ∫ _ in Ioo lower q, (0:ℝ) ∂w.free := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        apply laterSplitTest_eq_zero_of_level
        rw [sharedLevel_branchAt_new_right r x y (fork₃ q (.twig x) (.twig o) (.twig p)) hxy hY]
        exact hr.2.le
      _ = 0 := integral_zero _ _
  have hTwig : CompactTree.choose w y q (.twig x) (fun U => g (fork₃ q U (.twig o) (.twig p))) =
      -∫ z in Ioc q 1, W z*f (scalarPairLaterAtFork q z o p x y) ∂w.free := by
    rw [show CompactTree.twig x = .leaf (x ::ₘ 0) from rfl,CompactTree.choose]
    have hz : g (fork₃ q (.leaf (y ::ₘ x ::ₘ 0)) (.twig o) (.twig p)) = 0 := by
      apply laterSplitTest_eq_zero_of_share
      simp [fork₃,CompactTree.shareLeaf,CompactTree.shareLeafForest]
    rw [hz,zero_sub]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz'
    change g (scalarPairLaterAtFork q z o p x y) = _
    dsimp only [g]
    rw [laterSplitTest_pairLaterAtFork q z o p x y hxy hxo hxp hyo hyp W f]
    simp only [hz'.1,ite_true]
  change CompactTree.choose w y lower (fork₃ q (.twig x) (.twig o) (.twig p)) g = _
  simp only [fork₃,CompactTree.choose,CompactTree.chooseChildren,CompactForest.length,Nat.cast_succ,
    Nat.cast_zero,zero_add,add_zero]
  change CompactTree.choose w y q (.twig x) (fun U => g (fork₃ q U (.twig o) (.twig p)))+
      (CompactTree.choose w y q (.twig o) (fun U => g (fork₃ q (.twig x) U (.twig p)))+
        CompactTree.choose w y q (.twig p) (fun U => g (fork₃ q (.twig x) (.twig o) U)))+
      (w.left q-(1+1+1)*w.right q)*g (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p))-
      (∫ r in Ioo lower q, g (CompactTree.branchAt r y (fork₃ q (.twig x) (.twig o) (.twig p))) ∂w.free) = _
  rw [hTwig,hOther₁,hOther₂,hNew,hEarly,mul_zero,add_zero,add_zero,add_zero,sub_zero]

theorem run_later_binary_raw (w : CompactWeights) (lower q : ClockLevel)
    (o p x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p)
    (hyo : y ≠ o) (hyp : y ≠ p) (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    CompactTree.run w lower [x,y] (scalarPairTree o p q) (laterSplitTest q x y W f) =
      CompactTree.run w q [x,y] (.twig o) (fun U => laterSplitTest q x y W f (fork₂ q U (.twig p)))+
      CompactTree.run w q [x,y] (.twig p) (fun U => laterSplitTest q x y W f (fork₂ q (.twig o) U))-
      (w.left q-2*w.right q)*(∫ z in Ioc q 1, W z*f (scalarPairLaterAtFork q z o p x y) ∂w.free)+
      ∫ r in Ioo lower q, ∫ z in Ioc q 1, W z*f (scalarPairCommonBirth r z q o p x y) ∂w.free ∂w.free := by
  let g := laterSplitTest q x y W f
  let T := scalarPairTree o p q
  have h₁ : CompactTree.choose w x q (.twig o) (fun U => CompactTree.choose w y lower (fork₂ q U (.twig p)) g) =
      CompactTree.run w q [x,y] (.twig o) (fun U => g (fork₂ q U (.twig p))) := by
    simp only [CompactTree.run]
    apply CompactTree.choose_congr_on_labels
    intro U hu
    have hyU : y ∉ U.labels := by rw [hu]; simp [CompactTree.twig,CompactTree.labels,hxy.symm,hyo]
    exact choose_later_only_left w lower q q le_rfl x y hxy U (.twig p) hyU
      (by simp [CompactTree.twig,CompactTree.labels,hxp]) (by simp [CompactTree.twig,CompactTree.labels,hyp]) W f
  have h₂ : CompactTree.choose w x q (.twig p) (fun U => CompactTree.choose w y lower (fork₂ q (.twig o) U) g) =
      CompactTree.run w q [x,y] (.twig p) (fun U => g (fork₂ q (.twig o) U)) := by
    simp only [CompactTree.run]
    apply CompactTree.choose_congr_on_labels
    intro U hu
    have hyU : y ∉ U.labels := by rw [hu]; simp [CompactTree.twig,CompactTree.labels,hxy.symm,hyp]
    exact choose_later_only_right w lower q q le_rfl x y hxy (.twig o) U
      (by simp [CompactTree.twig,CompactTree.labels,hxo]) (by simp [CompactTree.twig,CompactTree.labels,hyo]) hyU W f
  have hE : (∫ r in Ioo lower q, CompactTree.choose w y lower (CompactTree.branchAt r x T) g ∂w.free) =
      -(∫ r in Ioo lower q, ∫ z in Ioc q 1, W z*f (scalarPairCommonBirth r z q o p x y) ∂w.free ∂w.free) := by
    rw [←integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo (fun r hr =>
      choose_later_inside_first_birth w lower r q hr.2 o p x y hxy hxo hxp hyo hyp W f)
  simp only [CompactTree.run,choose_binary_split w lower q o p x,binaryLateChoice]
  change CompactTree.choose w x q (.twig o) (fun U => CompactTree.choose w y lower (fork₂ q U (.twig p)) g)+
    CompactTree.choose w x q (.twig p) (fun U => CompactTree.choose w y lower (fork₂ q (.twig o) U) g)+
    (w.left q-2*w.right q)*CompactTree.choose w y lower (fork₃ q (.twig x) (.twig o) (.twig p)) g-
    (∫ r in Ioo lower q, CompactTree.choose w y lower (CompactTree.branchAt r x T) g ∂w.free) = _
  rw [h₁,h₂,choose_later_inside_retained_birth w lower q o p x y hxy hxo hxp hyo hyp W f,hE]
  simp only [mul_neg,←sub_eq_add_neg,sub_neg_eq_add,CompactTree.run,g]

end
end SKSharp.Scalar
