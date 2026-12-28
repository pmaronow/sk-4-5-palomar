module
public import KRetainedTieSupport

@[expose] public section

open MeasureTheory Set Paper SKSharp.Heat
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def separatedAtFork (x y : X) : CompactForest X → Prop
  | .nil => True
  | .cons T ts => ¬(x ∈ T.labels ∧ y ∈ T.labels) ∧ separatedAtFork x y ts

private theorem separatedAtFork_of_no_second (x y : X) (cs : CompactForest X)
    (hy : y ∉ CompactTree.forestLabels cs) : separatedAtFork x y cs := by
  cases cs with
  | nil => trivial
  | cons T ts =>
    change y ∉ T.labels+CompactTree.forestLabels ts at hy
    exact ⟨fun h => hy (Multiset.mem_add.mpr (Or.inl h.2)),
      separatedAtFork_of_no_second x y ts (fun h => hy (Multiset.mem_add.mpr (Or.inr h)))⟩
termination_by structural cs

private theorem not_shareLeafForest_of_separated (x y : X) (cs : CompactForest X)
    (h : separatedAtFork x y cs) : ¬CompactTree.shareLeafForest x y cs := by
  cases cs with
  | nil => exact not_false
  | cons T ts =>
    intro hS
    rcases hS with hS|hS
    · exact h.1 (shareLeaf_mem_labels x y T hS)
    · exact not_shareLeafForest_of_separated x y ts h.2 hS
termination_by structural cs

private theorem sharedLevelForest_of_separated (q : ClockLevel) (x y : X) (cs : CompactForest X)
    (h : separatedAtFork x y cs) : CompactTree.sharedLevelForest x y q cs = q := by
  cases cs with
  | nil => rfl
  | cons T ts =>
    rw [CompactTree.sharedLevelForest,ite_eq_right h.1]
    exact sharedLevelForest_of_separated q x y ts h.2
termination_by structural cs

theorem retainedSplitTest_fork_of_separated (q : ClockLevel) (x y : X) (f : CompactTree X → ℝ)
    (cs : CompactForest X) (h : separatedAtFork x y cs) :
    retainedSplitTest q x y f (.fork q cs) = f (.fork q cs) := by
  exact retainedSplitTest_of_separated q x y f _ (not_shareLeafForest_of_separated x y cs h)
    (sharedLevelForest_of_separated q x y cs h)

theorem choose_retained_atFork (w : CompactWeights) (lower q : ClockLevel) (x y : X) (hxy : x ≠ y)
    (cs : CompactForest X) (hy : y ∉ CompactTree.forestLabels cs) (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (.fork q cs) (retainedSplitTest q x y f) =
      CompactTree.chooseChildren w y q cs (fun ds => retainedSplitTest q x y f (.fork q ds))+
      (w.left q-(cs.length:ℝ)*w.right q)*f (.fork q (.cons (.twig y) cs)) := by
  let g := retainedSplitTest q x y f
  have hNew : g (.fork q (.cons (.twig y) cs)) = f (.fork q (.cons (.twig y) cs)) := by
    apply retainedSplitTest_fork_of_separated
    exact ⟨by simp [CompactTree.twig,CompactTree.labels,hxy],separatedAtFork_of_no_second x y cs hy⟩
  have hEarly : (∫ r in Ioo lower q, g (CompactTree.branchAt r y (.fork q cs)) ∂w.free) = 0 := by
    calc
      _ = ∫ _ in Ioo lower q, (0:ℝ) ∂w.free := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        apply retainedSplitTest_zero_of_level
        rw [sharedLevel_branchAt_new_right r x y (.fork q cs) hxy hy]
        exact ne_of_lt hr.2
      _ = 0 := integral_zero _ _
  change CompactTree.choose w y lower (.fork q cs) g = _
  rw [CompactTree.choose,hNew,hEarly,sub_zero]

private theorem wrappedWithin_zero (w : CompactWeights) (q : ClockLevel) (b : Bool) (o p x y : X)
    (hxp : x ≠ p) (hyp : y ≠ p) (f : CompactTree X → ℝ) (T : CompactTree X)
    (hT : T.labels = x ::ₘ o ::ₘ 0)
    (hLocal : CompactTree.choose w y q T (retainedSplitTest q x y (fun U => f (wrapScalarTwig b q p U))) = 0) :
    CompactTree.choose w y q T (fun U => retainedSplitTest q x y f (wrapScalarTwig b q p U)) = 0 := by
  rw [←hLocal]
  apply CompactTree.choose_congr_on_labels
  intro U hu
  have hxU : x ∈ U.labels := by rw [hu,hT]; simp
  have hyU : y ∈ U.labels := by rw [hu]; simp
  unfold retainedSplitTest
  rw [laterSplit_wrap_level b q p x y hxp hyp U hxU hyU,
    laterSplit_wrap_leaf b q p x y hxp U]

private theorem choose_retained_first_left (w : CompactWeights) (lower q : ClockLevel) (o p x y : X)
    (hxy : x ≠ y) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p)
    (f : CompactTree X → ℝ) :
    CompactTree.choose w x q (.twig o)
        (fun U => CompactTree.choose w y lower (fork₂ q U (.twig p)) (retainedSplitTest q x y f)) =
      CompactTree.choose w x q (.twig o) (fun U =>
        CompactTree.choose w y q (.twig p) (fun V => f (fork₂ q U V))+
          (w.left q-2*w.right q)*f (fork₃ q (.twig y) U (.twig p))) := by
  let g := retainedSplitTest q x y f
  have hPoint (U : CompactTree X) (hU : U.labels = x ::ₘ o ::ₘ 0)
      (hLoc : CompactTree.choose w y q U (fun V => g (fork₂ q V (.twig p))) = 0) :
      CompactTree.choose w y lower (fork₂ q U (.twig p)) g =
        CompactTree.choose w y q (.twig p) (fun V => f (fork₂ q U V))+
          (w.left q-2*w.right q)*f (fork₃ q (.twig y) U (.twig p)) := by
    have hyU : y ∉ U.labels := by rw [hU]; simp [hxy.symm,hyo]
    have hy : y ∉ CompactTree.forestLabels (.cons U (.cons (.twig p) .nil)) := by
      simp [CompactTree.forestLabels,CompactTree.labels,CompactTree.twig,hyU,hyp]
    have hOther : CompactTree.choose w y q (.twig p) (fun V => g (fork₂ q U V)) =
        CompactTree.choose w y q (.twig p) (fun V => f (fork₂ q U V)) := by
      apply CompactTree.choose_congr_on_labels
      intro V hV
      have hxV : x ∉ V.labels := by rw [hV]; simp [CompactTree.twig,CompactTree.labels,hxy,hxp]
      exact retainedSplitTest_fork_of_separated q x y f _ ⟨fun h => hyU h.2,fun h => hxV h.1,trivial⟩
    rw [fork₂,choose_retained_atFork w lower q x y hxy _ hy]
    simp only [CompactTree.chooseChildren,CompactForest.length,Nat.cast_succ,Nat.cast_zero,zero_add,add_zero]
    change CompactTree.choose w y q U (fun V => g (fork₂ q V (.twig p)))+
      CompactTree.choose w y q (.twig p) (fun V => g (fork₂ q U V))+
      (w.left q-(1+1)*w.right q)*f (fork₃ q (.twig y) U (.twig p)) = _
    rw [hLoc,hOther,zero_add]
    norm_num
  apply CompactTree.chooseTwig_congr
  · apply hPoint _ rfl
    exact wrappedWithin_zero w q true o p x y hxp hyp f _ rfl
      (choose_retained_after_twigLeaf_zero w q o x y _)
  · intro z hz
    have hU : (CompactTree.branchAt z x (.twig o)).labels = x ::ₘ o ::ₘ 0 := by
      change (o ::ₘ 0)+(x ::ₘ 0)+0 = _
      simpa only [add_zero,Multiset.cons_add,zero_add] using Multiset.cons_swap o x (0:Multiset X)
    apply hPoint _ hU
    exact wrappedWithin_zero w q true o p x y hxp hyp f _ hU
      (choose_retained_after_twigSplit_zero w q z hz.1 o x y _)

private theorem choose_retained_first_right (w : CompactWeights) (lower q : ClockLevel) (o p x y : X)
    (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o) (hyp : y ≠ p)
    (f : CompactTree X → ℝ) :
    CompactTree.choose w x q (.twig p)
        (fun U => CompactTree.choose w y lower (fork₂ q (.twig o) U) (retainedSplitTest q x y f)) =
      CompactTree.choose w x q (.twig p) (fun U =>
        CompactTree.choose w y q (.twig o) (fun V => f (fork₂ q V U))+
          (w.left q-2*w.right q)*f (fork₃ q (.twig y) (.twig o) U)) := by
  let g := retainedSplitTest q x y f
  have hPoint (U : CompactTree X) (hU : U.labels = x ::ₘ p ::ₘ 0)
      (hLoc : CompactTree.choose w y q U (fun V => g (fork₂ q (.twig o) V)) = 0) :
      CompactTree.choose w y lower (fork₂ q (.twig o) U) g =
        CompactTree.choose w y q (.twig o) (fun V => f (fork₂ q V U))+
          (w.left q-2*w.right q)*f (fork₃ q (.twig y) (.twig o) U) := by
    have hyU : y ∉ U.labels := by rw [hU]; simp [hxy.symm,hyp]
    have hy : y ∉ CompactTree.forestLabels (.cons (.twig o) (.cons U .nil)) := by
      simp [CompactTree.forestLabels,CompactTree.labels,CompactTree.twig,hyU,hyo]
    have hOther : CompactTree.choose w y q (.twig o) (fun V => g (fork₂ q V U)) =
        CompactTree.choose w y q (.twig o) (fun V => f (fork₂ q V U)) := by
      apply CompactTree.choose_congr_on_labels
      intro V hV
      have hxV : x ∉ V.labels := by rw [hV]; simp [CompactTree.twig,CompactTree.labels,hxy,hxo]
      exact retainedSplitTest_fork_of_separated q x y f _ ⟨fun h => hxV h.1,fun h => hyU h.2,trivial⟩
    rw [fork₂,choose_retained_atFork w lower q x y hxy _ hy]
    simp only [CompactTree.chooseChildren,CompactForest.length,Nat.cast_succ,Nat.cast_zero,zero_add,add_zero]
    change CompactTree.choose w y q (.twig o) (fun V => g (fork₂ q V U))+
      CompactTree.choose w y q U (fun V => g (fork₂ q (.twig o) V))+
      (w.left q-(1+1)*w.right q)*f (fork₃ q (.twig y) (.twig o) U) = _
    rw [hLoc,hOther,add_zero]
    norm_num
  apply CompactTree.chooseTwig_congr
  · apply hPoint _ rfl
    exact wrappedWithin_zero w q false p o x y hxo hyo f _ rfl
      (choose_retained_after_twigLeaf_zero w q p x y _)
  · intro z hz
    have hU : (CompactTree.branchAt z x (.twig p)).labels = x ::ₘ p ::ₘ 0 := by
      change (p ::ₘ 0)+(x ::ₘ 0)+0 = _
      simpa only [add_zero,Multiset.cons_add,zero_add] using Multiset.cons_swap p x (0:Multiset X)
    apply hPoint _ hU
    exact wrappedWithin_zero w q false p o x y hxo hyo f _ hU
      (choose_retained_after_twigSplit_zero w q z hz.1 p x y _)

private theorem choose_retained_after_birthAtFork (w : CompactWeights) (lower q : ClockLevel)
    (o p x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p)
    (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (fork₃ q (.twig x) (.twig o) (.twig p)) (retainedSplitTest q x y f) =
      CompactTree.choose w y q (.twig o) (fun U => f (fork₃ q (.twig x) U (.twig p)))+
      CompactTree.choose w y q (.twig p) (fun V => f (fork₃ q (.twig x) (.twig o) V))+
      (w.left q-3*w.right q)*f (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p)) := by
  let g := retainedSplitTest q x y f
  have hy : y ∉ CompactTree.forestLabels (.cons (.twig x) (.cons (.twig o) (.cons (.twig p) .nil))) := by
    simp [CompactTree.forestLabels,CompactTree.labels,CompactTree.twig,hxy.symm,hyo,hyp]
  have hO : CompactTree.choose w y q (.twig o) (fun U => g (fork₃ q (.twig x) U (.twig p))) =
      CompactTree.choose w y q (.twig o) (fun U => f (fork₃ q (.twig x) U (.twig p))) := by
    apply CompactTree.choose_congr_on_labels
    intro U hU
    have hxU : x ∉ U.labels := by rw [hU]; simp [CompactTree.twig,CompactTree.labels,hxy,hxo]
    exact retainedSplitTest_fork_of_separated q x y f _
      ⟨by simp [CompactTree.twig,CompactTree.labels,hxy.symm],fun h => hxU h.1,
        by simp [CompactTree.twig,CompactTree.labels,hxp],trivial⟩
  have hP : CompactTree.choose w y q (.twig p) (fun U => g (fork₃ q (.twig x) (.twig o) U)) =
      CompactTree.choose w y q (.twig p) (fun U => f (fork₃ q (.twig x) (.twig o) U)) := by
    apply CompactTree.choose_congr_on_labels
    intro U hU
    have hxU : x ∉ U.labels := by rw [hU]; simp [CompactTree.twig,CompactTree.labels,hxy,hxp]
    exact retainedSplitTest_fork_of_separated q x y f _
      ⟨by simp [CompactTree.twig,CompactTree.labels,hxy.symm],by simp [CompactTree.twig,CompactTree.labels,hxo],
        fun h => hxU h.1,trivial⟩
  have hX : CompactTree.choose w y q (.twig x) (fun U => g (fork₃ q U (.twig o) (.twig p))) = 0 := by
    have he : CompactTree.choose w y q (.twig x) (fun U => g (fork₃ q U (.twig o) (.twig p))) =
        CompactTree.choose w y q (.twig x) (fun _ => 0) := by
      apply CompactTree.chooseTwig_congr
      · apply retainedSplitTest_zero_of_share
        simp [fork₃,CompactTree.shareLeaf,CompactTree.shareLeafForest]
      · intro z hz
        apply retainedSplitTest_zero_of_level
        have hh : (fork₃ q (CompactTree.branchAt z y (.twig x)) (.twig o) (.twig p)).sharedLevel x y = z := by
          simp [fork₃,CompactTree.branchAt,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
            CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,hxy,hxy.symm]
        rw [hh]
        exact ne_of_gt hz.1
    rw [he]
    simpa only [zero_mul] using CompactTree.choose_mulConst w y q (.twig x) 0 (fun _ => 1)
  rw [fork₃,choose_retained_atFork w lower q x y hxy _ hy]
  simp only [CompactTree.chooseChildren,CompactForest.length,Nat.cast_succ,Nat.cast_zero,zero_add,add_zero]
  change CompactTree.choose w y q (.twig x) (fun U => g (fork₃ q U (.twig o) (.twig p)))+
      (CompactTree.choose w y q (.twig o) (fun U => g (fork₃ q (.twig x) U (.twig p)))+
        CompactTree.choose w y q (.twig p) (fun V => g (fork₃ q (.twig x) (.twig o) V)))+
    (w.left q-(1+1+1)*w.right q)*f (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p)) = _
  rw [hX,hO,hP,zero_add]
  norm_num

def retainedBinaryGrouped (w : CompactWeights) (q : ClockLevel) (o p x y : X)
    (f : CompactTree X → ℝ) : ℝ :=
  let C (z c : X) := CompactTree.choose w z q (.twig c)
  let a := w.left q-2*w.right q
  C x o (fun U => C y p (fun V => f (fork₂ q U V))+a*f (fork₃ q (.twig y) U (.twig p)))+
  C x p (fun U => C y o (fun V => f (fork₂ q V U))+a*f (fork₃ q (.twig y) (.twig o) U))+
  a*(C y o (fun U => f (fork₃ q (.twig x) U (.twig p)))+
    C y p (fun V => f (fork₃ q (.twig x) (.twig o) V))+
    (w.left q-3*w.right q)*f (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p)))

theorem run_retained_binary_grouped (w : CompactWeights) (lower q : ClockLevel) (hq : w.free {q} = 0)
    (o p x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p)
    (f : CompactTree X → ℝ) :
    CompactTree.run w lower [x,y] (scalarPairTree o p q) (retainedSplitTest q x y f) =
      retainedBinaryGrouped w q o p x y f := by
  let g := retainedSplitTest q x y f
  let T := scalarPairTree o p q
  have hEarly : (∫ r in Ioo lower q, CompactTree.choose w y lower (CompactTree.branchAt r x T) g ∂w.free) = 0 := by
    calc
      _ = ∫ _ in Ioo lower q, (0:ℝ) ∂w.free := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        exact choose_retained_after_earlierBirth_zero w lower r q hr.2 hq o p x y hxy hxo hxp hyo hyp f
      _ = 0 := integral_zero _ _
  simp only [CompactTree.run,choose_binary_split w lower q o p x,binaryLateChoice]
  change CompactTree.choose w x q (.twig o) (fun U => CompactTree.choose w y lower (fork₂ q U (.twig p)) g)+
    CompactTree.choose w x q (.twig p) (fun U => CompactTree.choose w y lower (fork₂ q (.twig o) U) g)+
    (w.left q-2*w.right q)*CompactTree.choose w y lower (fork₃ q (.twig x) (.twig o) (.twig p)) g-
    (∫ r in Ioo lower q, CompactTree.choose w y lower (CompactTree.branchAt r x T) g ∂w.free) = _
  rw [choose_retained_first_left w lower q o p x y hxy hxp hyo hyp f,
    choose_retained_first_right w lower q o p x y hxy hxo hyo hyp f,
    choose_retained_after_birthAtFork w lower q o p x y hxy hxo hxp hyo hyp f,hEarly,sub_zero]
  rfl

end
end SKSharp.Scalar
