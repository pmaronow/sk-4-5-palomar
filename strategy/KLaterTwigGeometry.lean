module
public import KCompactSplitMeas
public import ShortThermalGeometry

@[expose] public section

open MeasureTheory Set Filter Multiset SKSharp.Heat SKSharp.Thermal CompactShape
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

private theorem laterTwigTest_oldThenNew (q z : ClockLevel) (hz : q < z)
    (o x y : X) (hxy : x ≠ y) (_hxo : x ≠ o) (hyo : y ≠ o)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    laterSplitTest q x y W f (oldThenNew o x y z) = W z*f (oldThenNew o x y z) := by
  simp [laterSplitTest,oldThenNew,twoMarks,CompactTree.branchAt,CompactTree.twig,
    CompactTree.shareLeaf,CompactTree.shareLeafForest,CompactTree.sharedLevel,
    CompactTree.sharedLevelForest,CompactTree.labels,hz,hxy,hxy.symm,hyo]

private theorem laterTwigTest_newThenOld (q z : ClockLevel) (hz : q < z)
    (o x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (_hyo : y ≠ o)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    laterSplitTest q x y W f (newThenOld o x y z) = W z*f (newThenOld o x y z) := by
  simp [laterSplitTest,newThenOld,twoMarks,CompactTree.twig,CompactTree.shareLeaf,
    CompactTree.shareLeafForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.labels,hz,hxy,hxy.symm,hxo]

private theorem laterTwigTest_laterOnOld (q z u : ClockLevel) (hz : q < z)
    (o x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    laterSplitTest q x y W f (laterOnOld o x y z u) = W z*f (laterOnOld o x y z u) := by
  simp [laterSplitTest,laterOnOld,CompactTree.branchAt,CompactTree.twig,CompactTree.shareLeaf,
    CompactTree.shareLeafForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.labels,CompactTree.forestLabels,hz,hxy,hxy.symm,hxo,hyo]

private theorem laterTwigTest_laterOnNew (q z u : ClockLevel) (hu : q < u)
    (o x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    laterSplitTest q x y W f (laterOnNew o x y z u) = W u*f (laterOnNew o x y z u) := by
  simp [laterSplitTest,laterOnNew,CompactTree.branchAt,CompactTree.twig,CompactTree.shareLeaf,
    CompactTree.shareLeafForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.labels,CompactTree.forestLabels,hu,hxy,hxy.symm,hxo,hyo]

private theorem laterTwigTest_earlierOnOld (q z u : ClockLevel) (hu : q < u)
    (o x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    laterSplitTest q x y W f (earlierOnOld o x y z u) = W u*f (earlierOnOld o x y z u) := by
  simp [laterSplitTest,earlierOnOld,CompactTree.branchAt,CompactTree.twig,CompactTree.shareLeaf,
    CompactTree.shareLeafForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.labels,CompactTree.forestLabels,hu,hxy,hxy.symm,hxo,hyo]

private theorem laterTwigTest_retained (q z : ClockLevel) (hz : q < z)
    (o x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    laterSplitTest q x y W f (newAtRetainedSplit o x y z) = W z*f (newAtRetainedSplit o x y z) := by
  simp [laterSplitTest,newAtRetainedSplit,CompactTree.twig,CompactTree.shareLeaf,
    CompactTree.shareLeafForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.labels,hz,hxy,hxy.symm,hxo,hyo]

private def leafS (x : X) : CompactShape X := .leaf (x ::ₘ 0)
private def pairS (x y : X) : CompactShape X :=
  .fork (.cons (leafS x) (.cons (leafS y) .nil))

theorem oldThenNew_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f) (o x y : X) :
    Measurable (fun z : ClockLevel => f (oldThenNew o x y z)) := by
  let S : CompactShape X := .fork (.cons (.leaf (x ::ₘ o ::ₘ 0)) (.cons (leafS y) .nil))
  let a (z : ClockLevel) : Unit×clocks S := ((),(z,((),((),()))))
  have ha : Measurable a := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact (hf S).comp ha

theorem newThenOld_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f) (o x y : X) :
    Measurable (fun z : ClockLevel => f (newThenOld o x y z)) := by
  let S : CompactShape X := .fork (.cons (.leaf (y ::ₘ o ::ₘ 0)) (.cons (leafS x) .nil))
  let a (z : ClockLevel) : Unit×clocks S := ((),(z,((),((),()))))
  have ha : Measurable a := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact (hf S).comp ha

theorem laterOnOld_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f) (o x y : X) :
    Measurable (fun z : ClockLevel×ClockLevel => f (laterOnOld o x y z.1 z.2)) := by
  let S : CompactShape X := .fork (.cons (pairS o y) (.cons (leafS x) .nil))
  let a (z : ClockLevel×ClockLevel) : Unit×clocks S := ((),(z.1,((z.2,((),((),()))),((),()))))
  have ha : Measurable a := measurable_const.prodMk (measurable_fst.prodMk
    ((measurable_snd.prodMk measurable_const).prodMk measurable_const))
  exact (hf S).comp ha

theorem laterOnNew_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f) (o x y : X) :
    Measurable (fun z : ClockLevel×ClockLevel => f (laterOnNew o x y z.1 z.2)) := by
  let S : CompactShape X := .fork (.cons (leafS o) (.cons (pairS x y) .nil))
  let a (z : ClockLevel×ClockLevel) : Unit×clocks S := ((),(z.1,((),((z.2,((),((),()))),()))))
  have ha : Measurable a := measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk
    ((measurable_snd.prodMk measurable_const).prodMk measurable_const)))
  exact (hf S).comp ha

theorem earlierOnOld_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f) (o x y : X) :
    Measurable (fun z : ClockLevel×ClockLevel => f (earlierOnOld o x y z.1 z.2)) := by
  have h := ((hf.birth y).birth x).eval (.twig o)
  have harg : Measurable (fun z : ClockLevel×ClockLevel => (((),z.2),z.1)) :=
    (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  exact h.comp harg

theorem newAtRetainedSplit_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f) (o x y : X) :
    Measurable (fun z : ClockLevel => f (newAtRetainedSplit o x y z)) := by
  let S : CompactShape X := .fork (.cons (leafS y) (.cons (leafS o) (.cons (leafS x) .nil)))
  let a (z : ClockLevel) : Unit×clocks S := ((),(z,((),((),((),())))))
  have ha : Measurable a := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact (hf S).comp ha

private theorem boundedSlice_integrable (η ν : Measure ClockLevel) [IsFiniteMeasure η] [IsFiniteMeasure ν]
    (S : Set (ClockLevel×ClockLevel)) (hS : MeasurableSet S)
    (F : ClockLevel → ClockLevel → ℝ) (hF : Measurable (Function.uncurry F))
    {C : ℝ} (hC : 0 ≤ C) (hFb : ∀ r u, ‖F r u‖ ≤ C) :
    Integrable (fun r => ∫ u in {u | (r,u) ∈ S}, F r u ∂η) ν := by
  let G := S.indicator (Function.uncurry F)
  have hG : Integrable G (ν.prod η) := (integrable_const C).mono'
    (hF.indicator hS).aestronglyMeasurable (.of_forall fun v => by
      by_cases hv : v ∈ S
      · simpa only [G,indicator_of_mem hv,Function.uncurry_def] using hFb v.1 v.2
      · simpa only [G,indicator_of_notMem hv,norm_zero] using hC)
  have he (r : ClockLevel) :
      (∫ u in {u | (r,u) ∈ S}, F r u ∂η) = ∫ u, G (r,u) ∂η := by
    have hr : MeasurableSet {u | (r,u) ∈ S} := hS.preimage (measurable_const.prodMk measurable_id)
    have hf (u : ClockLevel) : G (r,u) = ({u | (r,u) ∈ S} : Set ClockLevel).indicator (F r) u := rfl
    simp_rw [hf,integral_indicator hr]
  simpa only [he] using hG.integral_prod_left

theorem boundedLaterSlice_integrable (η ν : Measure ClockLevel) [IsFiniteMeasure η] [IsFiniteMeasure ν]
    (F : ClockLevel → ClockLevel → ℝ) (hF : Measurable (Function.uncurry F))
    {C : ℝ} (hC : 0 ≤ C) (hFb : ∀ r u, ‖F r u‖ ≤ C) :
    Integrable (fun r => ∫ u in Ioc r 1, F r u ∂η) ν := by
  have h := boundedSlice_integrable η ν {v : ClockLevel×ClockLevel | v.1 < v.2}
    (measurableSet_lt measurable_fst measurable_snd) F hF hC hFb
  have he (r : ClockLevel) : {u : ClockLevel | (r,u) ∈ {v : ClockLevel×ClockLevel | v.1 < v.2}} = Ioc r 1 :=
    Set.ext fun u => ⟨fun hu => ⟨hu,u.property.2⟩,And.left⟩
  simpa only [he] using h

theorem boundedEarlierSlice_integrable (η ν : Measure ClockLevel) [IsFiniteMeasure η] [IsFiniteMeasure ν]
    (q : ClockLevel) (F : ClockLevel → ClockLevel → ℝ) (hF : Measurable (Function.uncurry F))
    {C : ℝ} (hC : 0 ≤ C) (hFb : ∀ r u, ‖F r u‖ ≤ C) :
    Integrable (fun r => ∫ u in Ioo q r, F r u ∂η) ν := by
  exact boundedSlice_integrable η ν {v : ClockLevel×ClockLevel | q < v.2 ∧ v.2 < v.1}
    ((measurableSet_lt (measurable_const (a := q)) measurable_snd).inter
      (measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
        (measurable_subtype_coe.comp measurable_fst))) F hF hC hFb

def laterTwigDensity (w : CompactWeights) (q z : ClockLevel) (o x y : X) (f : CompactTree X → ℝ) : ℝ :=
  (-2*f (oldThenNew o x y z)+2*(∫ u in Ioc z 1, f (laterOnOld o x y z u) ∂w.free)-
    (w.left z-2*w.right z)*f (newAtRetainedSplit o x y z)+
    ∫ u in Ioo q z, f (laterOnNew o x y u z) ∂w.free)

set_option maxHeartbeats 1000000 in

theorem run_later_twig_reassembled (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m B C : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (q : ClockLevel) (o x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o)
    (W : ClockLevel → ℝ) (hW : Measurable W) (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B)
    (f : CompactTree X → ℝ) (hf : CompactPayoffMeasurable f) (hC : 0 ≤ C) (hfb : ∀ T, ‖f T‖ ≤ C)
    (hOld : ∀ z ∈ Ioc q 1, f (newThenOld o x y z) = f (oldThenNew o x y z))
    (hSwap : ∀ z u, q < u → u < z → f (earlierOnOld o x y z u) = f (laterOnOld o x y u z)) :
    (CompactTree.run w q [x,y] (.twig o) (laterSplitTest q x y W f) =
      ∫ z in Ioc q 1, W z*laterTwigDensity w q z o x y f ∂w.free) ∧
    IntegrableOn (fun z => W z*laterTwigDensity w q z o x y f) (Ioc q 1) w.free := by
  let g := laterSplitTest q x y W f
  let η := w.free
  let J := η.restrict (Ioc q 1)
  have hg : CompactPayoffMeasurable g := laterSplitTest_measurable hf q x y W hW
  have hgb : ∀ T, ‖g T‖ ≤ B*C := laterSplitTest_bound q x y W f hB hC hWb hfb
  have hZero (T : CompactTree X) (ht : T.shareLeaf x y) : g T = 0 :=
    laterSplitTest_eq_zero_of_share q x y W f T ht
  have hOld' (z : ClockLevel) (hz : z ∈ Ioc q 1) : g (newThenOld o x y z) = g (oldThenNew o x y z) := by
    dsimp only [g]
    rw [laterTwigTest_newThenOld q z hz.1 o x y hxy hxo hyo,
      laterTwigTest_oldThenNew q z hz.1 o x y hxy hxo hyo,hOld z hz]
  have hSwap' (z u : ClockLevel) (hqu : q < u) (huz : u < z) :
      g (earlierOnOld o x y z u) = g (laterOnOld o x y u z) := by
    dsimp only [g]
    rw [laterTwigTest_earlierOnOld q z u hqu o x y hxy hxo hyo,
      laterTwigTest_laterOnOld q u z hqu o x y hxy hxo hyo,hSwap z u hqu huz]
  have hOldI : IntegrableOn (fun z => g (newThenOld o x y z)) (Ioc q 1) η :=
    (integrable_const (B*C)).mono' (newThenOld_measurable hg o x y).aestronglyMeasurable (.of_forall fun z => hgb _)
  have hLaterI := boundedLaterSlice_integrable η J (fun z u => g (laterOnOld o x y z u))
    (laterOnOld_measurable hg o x y) (mul_nonneg hB hC) (fun _ _ => hgb _)
  have hEarlierI := boundedEarlierSlice_integrable η J q (fun z u => g (earlierOnOld o x y z u))
    (earlierOnOld_measurable hg o x y) (mul_nonneg hB hC) (fun _ _ => hgb _)
  have hNewI := boundedLaterSlice_integrable η J (fun z u => g (laterOnNew o x y z u))
    (laterOnNew_measurable hg o x y) (mul_nonneg hB hC) (fun _ _ => hgb _)
  have hSplitI : IntegrableOn (fun z => (w.left z-2*w.right z)*g (newAtRetainedSplit o x y z)) (Ioc q 1) η := by
    refine (integrable_const ((3*b)*(B*C))).mono'
      (((hL.sub (measurable_const.mul hR)).mul (newAtRetainedSplit_measurable hg o x y))).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [norm_mul]
    refine mul_le_mul ?_ (hgb _) (norm_nonneg _) (mul_nonneg (by norm_num) hw.b_nonneg)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,show ‖(2:ℝ)‖ = 2 from by norm_num]
    exact (add_le_add (hw.left z) (mul_le_mul_of_nonneg_left (hw.right z) (by norm_num))).trans_eq (by ring)
  have hJoint : Integrable ({v : ClockLevel×ClockLevel | v.1 < v.2}.indicator
      (fun v => g (laterOnOld o x y v.1 v.2))) (J.prod J) := by
    refine (integrable_const (B*C)).mono'
      ((laterOnOld_measurable hg o x y).indicator (measurableSet_lt measurable_fst measurable_snd)).aestronglyMeasurable
      (.of_forall fun v => ?_)
    by_cases hv : v ∈ {v : ClockLevel×ClockLevel | v.1 < v.2}
    · simpa only [indicator_of_mem hv] using hgb (laterOnOld o x y v.1 v.2)
    · simpa only [indicator_of_notMem hv,norm_zero] using mul_nonneg hB hC
  have hR := twoChoices_oneBranch_grouped w q o x y g hZero hOld' hSwap' hOldI hLaterI hEarlierI hNewI hSplitI hJoint
  let D (z : ClockLevel) := W z*f (oldThenNew o x y z)
  let A (z : ClockLevel) := W z*(∫ u in Ioc z 1, f (laterOnOld o x y z u) ∂η)
  let S (z : ClockLevel) := (2*w.right z-w.left z)*(W z*f (newAtRetainedSplit o x y z))
  let N (z : ClockLevel) := W z*(∫ u in Ioo q z, f (laterOnNew o x y u z) ∂η)
  have hD : (fun z => g (oldThenNew o x y z)) =ᵐ[J] D :=
    (ae_restrict_mem measurableSet_Ioc).mono fun z hz => laterTwigTest_oldThenNew q z hz.1 o x y hxy hxo hyo W f
  have hA : (fun z => ∫ u in Ioc z 1, g (laterOnOld o x y z u) ∂η) =ᵐ[J] A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    unfold A
    rw [←integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc (fun u _ => laterTwigTest_laterOnOld q z u hz.1 o x y hxy hxo hyo W f)
  have hS : (fun z => (2*w.right z-w.left z)*g (newAtRetainedSplit o x y z)) =ᵐ[J] S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    unfold S
    rw [show g (newAtRetainedSplit o x y z) = _ from laterTwigTest_retained q z hz.1 o x y hxy hxo hyo W f]
  have hNew : (∫ z in Ioc q 1, ∫ u in Ioc z 1, g (laterOnNew o x y z u) ∂η ∂η) = ∫ z, N z ∂J := by
    let F (z u : ClockLevel) := W u*f (laterOnNew o x y z u)
    have hJ : Integrable ({v : ClockLevel×ClockLevel | v.1 < v.2}.indicator
        (Function.uncurry F)) (J.prod J) := by
      refine (integrable_const (B*C)).mono' (((hW.comp measurable_snd).mul
        (laterOnNew_measurable hf o x y)).indicator (measurableSet_lt measurable_fst measurable_snd)).aestronglyMeasurable
        (.of_forall fun v => ?_)
      by_cases hv : v ∈ {v : ClockLevel×ClockLevel | v.1 < v.2}
      · simp only [indicator_of_mem hv,Function.uncurry_def,F,norm_mul]
        exact mul_le_mul (hWb _) (hfb _) (norm_nonneg _) hB
      · simpa only [indicator_of_notMem hv,norm_zero] using mul_nonneg hB hC
    calc
      _ = ∫ z in Ioc q 1, ∫ u in Ioc z 1, F z u ∂η ∂η := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro z hz
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu =>
          laterTwigTest_laterOnNew q z u (hz.1.trans hu.1) o x y hxy hxo hyo W f
      _ = ∫ z in Ioc q 1, ∫ u in Ioo q z, F u z ∂η ∂η := (oldBirthOrder_swap q hJ).symm
      _ = _ := by simp only [N,F,integral_const_mul,J]
  have hDi : Integrable D J := (integrable_const (B*C)).mono'
    (hW.mul (oldThenNew_measurable hf o x y)).aestronglyMeasurable (.of_forall fun z => by
      rw [show D z = _ from rfl,norm_mul]
      exact mul_le_mul (hWb z) (hfb _) (norm_nonneg _) hB)
  have hAi : Integrable A J := hLaterI.congr hA
  have hSi : Integrable S J := by
    have he (z : ClockLevel) : (2*w.right z-w.left z)*g (newAtRetainedSplit o x y z) =
        -((w.left z-2*w.right z)*g (newAtRetainedSplit o x y z)) := by ring
    have hI : Integrable (fun z => (2*w.right z-w.left z)*g (newAtRetainedSplit o x y z)) J := by
      simp_rw [he]
      exact hSplitI.neg
    exact hI.congr hS
  have hNi : Integrable N J := by
    have hF : Measurable (Function.uncurry (fun z u => W z*f (laterOnNew o x y u z))) :=
      (hW.comp measurable_fst).mul ((laterOnNew_measurable hf o x y).comp measurable_swap)
    have hB₁ (z u : ClockLevel) : ‖W z*f (laterOnNew o x y u z)‖ ≤ B*C := by
      rw [norm_mul]
      exact mul_le_mul (hWb z) (hfb _) (norm_nonneg _) hB
    simpa only [N,integral_const_mul] using boundedEarlierSlice_integrable η J q _ hF (mul_nonneg hB hC) hB₁
  have he (z : ClockLevel) : W z*laterTwigDensity w q z o x y f = (-2:ℝ)*D z+2*A z+N z+S z := by
    unfold laterTwigDensity D A N S
    ring
  have h₁ : Integrable (fun z => (-2:ℝ)*D z+2*A z) J := (hDi.const_mul _).add (hAi.const_mul _)
  have h₂ : Integrable (fun z => (-2:ℝ)*D z+2*A z+N z) J := h₁.add hNi
  refine ⟨?_,?_⟩
  · rw [hR,integral_congr_ae hD,integral_congr_ae hA,hNew,integral_congr_ae hS]
    change _ = ∫ z, W z*laterTwigDensity w q z o x y f ∂J
    simp_rw [he]
    rw [integral_add h₂ hSi,integral_add h₁ hNi,integral_add (hDi.const_mul _) (hAi.const_mul _),
      integral_const_mul,integral_const_mul]
  · simp_rw [he]
    exact h₂.add hSi

end
end SKSharp.Scalar
