module
public import HeatCompact

@[expose] public section

open MeasureTheory Set Multiset SKSharp.Heat

namespace SKSharp.Heat.CompactTree
noncomputable section

variable {X : Type}

mutual

  def forksAtLeast (q : ClockLevel) : CompactTree X → Prop
    | .leaf _ => True
    | .fork r cs => q ≤ r ∧ forestAtLeast q cs

  def forestAtLeast (q : ClockLevel) : CompactForest X → Prop
    | .nil => True
    | .cons t cs => forksAtLeast q t ∧ forestAtLeast q cs
end

mutual
  theorem sharedLevel_ge_of_forksAtLeast (x y : X) (q : ClockLevel) (t : CompactTree X)
      (ht : forksAtLeast q t) :
      q ≤ sharedLevel x y t := by
    cases t with
    | leaf M =>
      change (q:ℝ) ≤ 1
      exact q.property.2
    | fork r cs =>
      exact sharedLevelForest_ge_of_forestAtLeast x y q r cs ht.1 ht.2
  termination_by structural t

  theorem sharedLevelForest_ge_of_forestAtLeast (x y : X) (q r : ClockLevel) (cs : CompactForest X)
      (hr : q ≤ r) (ht : forestAtLeast q cs) :
      q ≤ sharedLevelForest x y r cs := by
    cases cs with
    | nil => exact hr
    | cons t ts =>
      unfold sharedLevelForest
      split_ifs
      · exact sharedLevel_ge_of_forksAtLeast x y q t ht.1
      · exact sharedLevelForest_ge_of_forestAtLeast x y q r ts hr ht.2
  termination_by structural cs
end

mutual
  theorem choose_zero_of_forksAtLeast (w : CompactWeights) (x : X) (q lower : ClockLevel)
      (hl : q ≤ lower) (t : CompactTree X) (ht : forksAtLeast q t)
      (f : CompactTree X → ℝ) (hf : ∀ u, forksAtLeast q u → f u = 0) :
      choose w x lower t f = 0 := by
    cases t with
    | leaf M =>
      rw [choose,hf (.leaf (x ::ₘ M)) trivial]
      have hz : (∫ r in Ioc lower 1, f (branchAt r x (.leaf M)) ∂w.free) = 0 := by
        calc
          _ = ∫ _r in Ioc lower 1, (0:ℝ) ∂w.free := by
            apply setIntegral_congr_fun measurableSet_Ioc
            intro r hr
            exact hf (branchAt r x (.leaf M)) ⟨hl.trans hr.1.le,trivial,trivial,trivial⟩
          _ = 0 := integral_zero _ _
      rw [hz,sub_zero]
    | fork r cs =>
      have hf' (ds : CompactForest X) (hd : forestAtLeast q ds) : f (.fork r ds) = 0 :=
        hf _ ⟨ht.1,hd⟩
      rw [choose,chooseForest_zero_of_forestAtLeast w x q r ht.1 cs ht.2 _ hf']
      have hz₁ : f (.fork r (.cons (.twig x) cs)) = 0 := hf _ ⟨ht.1,trivial,ht.2⟩
      have hz₂ : (∫ z in Ioo lower r, f (branchAt z x (.fork r cs)) ∂w.free) = 0 := by
        calc
          _ = ∫ _z in Ioo lower r, (0:ℝ) ∂w.free := by
            apply setIntegral_congr_fun measurableSet_Ioo
            intro z hz
            exact hf (branchAt z x (.fork r cs)) ⟨hl.trans hz.1.le,ht,trivial,trivial⟩
          _ = 0 := integral_zero _ _
      rw [hz₁,hz₂,mul_zero,add_zero,sub_zero]
  termination_by structural t

  theorem chooseForest_zero_of_forestAtLeast (w : CompactWeights) (x : X) (q lower : ClockLevel)
      (hl : q ≤ lower) (cs : CompactForest X) (ht : forestAtLeast q cs)
      (f : CompactForest X → ℝ) (hf : ∀ ds, forestAtLeast q ds → f ds = 0) :
      chooseChildren w x lower cs f = 0 := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      rw [chooseChildren,choose_zero_of_forksAtLeast w x q lower hl t ht.1
          (fun u => f (.cons u ts)) (fun u hu => hf (.cons u ts) ⟨hu,ht.2⟩),
        chooseForest_zero_of_forestAtLeast w x q lower hl ts ht.2
          (fun us => f (.cons t us)) (fun us hu => hf (.cons t us) ⟨ht.1,hu⟩),zero_add]
  termination_by structural cs
end

mutual
  theorem choose_congr_on_labels (w : CompactWeights) (x : X) (lower : ClockLevel)
      (t : CompactTree X) (f g : CompactTree X → ℝ)
      (h : ∀ u, labels u = x ::ₘ labels t → f u = g u) :
      choose w x lower t f = choose w x lower t g := by
    cases t with
    | leaf M =>
      rw [choose,choose,h _ rfl]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro q _
      apply h
      simp only [branchAt,twig,labels,forestLabels,add_zero]
      rw [add_comm,cons_add,zero_add]
    | fork q cs =>
      rw [choose,choose]
      have hchild : chooseChildren w x q cs (fun ds => f (.fork q ds)) =
          chooseChildren w x q cs (fun ds => g (.fork q ds)) := by
        apply chooseForest_congr_on_labels w x q cs
        intro ds hd
        exact h _ hd
      have hbirth : f (.fork q (.cons (.twig x) cs)) = g (.fork q (.cons (.twig x) cs)) := by
        apply h
        simp [labels,forestLabels,twig]
      rw [hchild,hbirth]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r _
      apply h
      simp only [branchAt,twig,labels,forestLabels,add_zero]
      rw [add_comm,cons_add,zero_add]
  termination_by structural t

  theorem chooseForest_congr_on_labels (w : CompactWeights) (x : X) (lower : ClockLevel)
      (cs : CompactForest X) (f g : CompactForest X → ℝ)
      (h : ∀ ds, forestLabels ds = x ::ₘ forestLabels cs → f ds = g ds) :
      chooseChildren w x lower cs f = chooseChildren w x lower cs g := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      rw [chooseChildren,chooseChildren]
      congr 1
      · apply choose_congr_on_labels w x lower t
        intro u hu
        apply h
        simp [forestLabels,hu]
      · apply chooseForest_congr_on_labels w x lower ts
        intro us hu
        apply h
        simp [forestLabels,hu,add_cons]
  termination_by structural cs
end

mutual
  theorem choose_mulConst (w : CompactWeights) (x : X) (lower : ClockLevel) (t : CompactTree X)
      (a : ℝ) (f : CompactTree X → ℝ) :
      choose w x lower t (fun u => a*f u) = a*choose w x lower t f := by
    cases t with
    | leaf M =>
      simp only [choose,integral_const_mul]
      ring
    | fork q cs =>
      simp only [choose,chooseForest_mulConst w x q cs a (fun ds => f (.fork q ds)),integral_const_mul]
      ring
  termination_by structural t

  theorem chooseForest_mulConst (w : CompactWeights) (x : X) (lower : ClockLevel) (cs : CompactForest X)
      (a : ℝ) (f : CompactForest X → ℝ) :
      chooseChildren w x lower cs (fun ds => a*f ds) = a*chooseChildren w x lower cs f := by
    cases cs with
    | nil => simp [chooseChildren]
    | cons t ts =>
      simp only [chooseChildren,choose_mulConst w x lower t a (fun u => f (.cons u ts)),
        chooseForest_mulConst w x lower ts a (fun us => f (.cons t us)),mul_add]
  termination_by structural cs
end

end
end SKSharp.Heat.CompactTree
