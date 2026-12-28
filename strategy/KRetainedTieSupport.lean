module
public import KLaterRunPrice

@[expose] public section

open MeasureTheory Set Filter Paper SKSharp.Heat CompactShape
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def retainedSplitTest (q : ClockLevel) (x y : X) (f : CompactTree X → ℝ) (T : CompactTree X) : ℝ :=
  if ¬T.shareLeaf x y ∧ T.sharedLevel x y = q then f T else 0

theorem retainedSplitTest_of_separated (q : ClockLevel) (x y : X) (f : CompactTree X → ℝ)
    (T : CompactTree X) (hS : ¬T.shareLeaf x y) (hL : T.sharedLevel x y = q) :
    retainedSplitTest q x y f T = f T := by simp [retainedSplitTest,hS,hL]

theorem retainedSplitTest_zero_of_share (q : ClockLevel) (x y : X) (f : CompactTree X → ℝ)
    (T : CompactTree X) (h : T.shareLeaf x y) : retainedSplitTest q x y f T = 0 := by
  simp [retainedSplitTest,h]

theorem retainedSplitTest_zero_of_level (q : ClockLevel) (x y : X) (f : CompactTree X → ℝ)
    (T : CompactTree X) (h : T.sharedLevel x y ≠ q) : retainedSplitTest q x y f T = 0 := by
  simp [retainedSplitTest,h]

mutual
  theorem shareLeaf_mem_labels (x y : X) (T : CompactTree X) (h : T.shareLeaf x y) :
      x ∈ T.labels ∧ y ∈ T.labels := by
    cases T with
    | leaf => exact h
    | fork r cs => exact shareLeafForest_mem_labels x y cs h
  termination_by structural T

  theorem shareLeafForest_mem_labels (x y : X) (cs : CompactForest X)
      (h : CompactTree.shareLeafForest x y cs) :
      x ∈ CompactTree.forestLabels cs ∧ y ∈ CompactTree.forestLabels cs := by
    cases cs with
    | nil => exact False.elim h
    | cons T ts =>
      change T.shareLeaf x y ∨ CompactTree.shareLeafForest x y ts at h
      change x ∈ T.labels+CompactTree.forestLabels ts ∧ y ∈ T.labels+CompactTree.forestLabels ts
      rcases h with h|h
      · have hh := shareLeaf_mem_labels x y T h
        exact ⟨Multiset.mem_add.mpr (Or.inl hh.1),Multiset.mem_add.mpr (Or.inl hh.2)⟩
      · have hh := shareLeafForest_mem_labels x y ts h
        exact ⟨Multiset.mem_add.mpr (Or.inr hh.1),Multiset.mem_add.mpr (Or.inr hh.2)⟩
  termination_by structural cs
end

mutual
  theorem forksAtLeast_mono (q r : ClockLevel) (hqr : q ≤ r) (T : CompactTree X)
      (hT : T.forksAtLeast r) : T.forksAtLeast q := by
    cases T with
    | leaf => trivial
    | fork z cs => exact ⟨hqr.trans hT.1,forestAtLeast_mono q r hqr cs hT.2⟩
  termination_by structural T

  theorem forestAtLeast_mono (q r : ClockLevel) (hqr : q ≤ r) (cs : CompactForest X)
      (hT : CompactTree.forestAtLeast r cs) : CompactTree.forestAtLeast q cs := by
    cases cs with
    | nil => trivial
    | cons T ts => exact ⟨forksAtLeast_mono q r hqr T hT.1,forestAtLeast_mono q r hqr ts hT.2⟩
  termination_by structural cs
end

private theorem retainedSplitTest_zero_of_forksAtLeast (q r : ClockLevel) (hqr : q < r) (x y : X)
    (f : CompactTree X → ℝ) (T : CompactTree X) (hT : T.forksAtLeast r) : retainedSplitTest q x y f T = 0 :=
  retainedSplitTest_zero_of_level q x y f T (ne_of_gt (hqr.trans_le (T.sharedLevel_ge_of_forksAtLeast x y r hT)))

private theorem choose_retained_zero_of_lateFork (w : CompactWeights) (q r : ClockLevel) (hqr : q < r)
    (x y : X) (cs : CompactForest X) (hcs : CompactTree.forestAtLeast r cs) (f : CompactTree X → ℝ) :
    CompactTree.choose w y q (.fork r cs) (retainedSplitTest q x y f) = 0 := by
  let g := retainedSplitTest q x y f
  have hchild : CompactTree.chooseChildren w y r cs (fun ds => g (.fork r ds)) = 0 :=
    CompactTree.chooseForest_zero_of_forestAtLeast w y r r le_rfl cs hcs _
      (fun ds hds => retainedSplitTest_zero_of_forksAtLeast q r hqr x y f _ ⟨le_rfl,hds⟩)
  have hnew : g (.fork r (.cons (.twig y) cs)) = 0 :=
    retainedSplitTest_zero_of_forksAtLeast q r hqr x y f _ ⟨le_rfl,trivial,hcs⟩
  have he : (∫ z in Ioo q r, g (CompactTree.branchAt z y (.fork r cs)) ∂w.free) = 0 := by
    calc
      _ = ∫ _ in Ioo q r, (0:ℝ) ∂w.free := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro z hz
        apply retainedSplitTest_zero_of_forksAtLeast q z hz.1 x y f
        exact ⟨le_rfl,forksAtLeast_mono z r hz.2.le (.fork r cs) ⟨le_rfl,hcs⟩,trivial,trivial⟩
      _ = 0 := integral_zero _ _
  change CompactTree.choose w y q (.fork r cs) g = 0
  rw [CompactTree.choose,hchild,hnew,he,mul_zero,add_zero,sub_zero]

theorem choose_retained_after_twigLeaf_zero (w : CompactWeights) (q : ClockLevel)
    (o x y : X) (f : CompactTree X → ℝ) :
    CompactTree.choose w y q (.leaf (x ::ₘ o ::ₘ 0)) (retainedSplitTest q x y f) = 0 := by
  let g := retainedSplitTest q x y f
  have hLeaf : g (.leaf (y ::ₘ x ::ₘ o ::ₘ 0)) = 0 :=
    retainedSplitTest_zero_of_share q x y f _ (by simp [CompactTree.shareLeaf])
  have he : (∫ z in Ioc q 1, g (CompactTree.branchAt z y (.leaf (x ::ₘ o ::ₘ 0))) ∂w.free) = 0 := by
    calc
      _ = ∫ _ in Ioc q 1, (0:ℝ) ∂w.free := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro z hz
        exact retainedSplitTest_zero_of_forksAtLeast q z hz.1 x y f _ ⟨le_rfl,trivial,trivial,trivial⟩
      _ = 0 := integral_zero _ _
  change CompactTree.choose w y q (.leaf (x ::ₘ o ::ₘ 0)) g = 0
  rw [CompactTree.choose,hLeaf,he,sub_zero]

theorem choose_retained_after_twigSplit_zero (w : CompactWeights) (q z : ClockLevel)
    (hz : q < z) (o x y : X) (f : CompactTree X → ℝ) :
    CompactTree.choose w y q (CompactTree.branchAt z x (.twig o)) (retainedSplitTest q x y f) = 0 := by
  change CompactTree.choose w y q (.fork z (.cons (.twig o) (.cons (.twig x) .nil))) _ = 0
  exact choose_retained_zero_of_lateFork w q z hz x y (.cons (.twig o) (.cons (.twig x) .nil))
    ⟨trivial,trivial,trivial⟩ f

theorem run_retained_twig_zero (w : CompactWeights) (q : ClockLevel) (o x y : X) (f : CompactTree X → ℝ) :
    CompactTree.run w q [x,y] (.twig o) (retainedSplitTest q x y f) = 0 := by
  let g := retainedSplitTest q x y f
  have he := CompactTree.chooseTwig_congr w q x o
    (fun T => CompactTree.choose w y q T g) (fun _ => 0)
    (choose_retained_after_twigLeaf_zero w q o x y f)
    (fun z hz => choose_retained_after_twigSplit_zero w q z hz.1 o x y f)
  change CompactTree.choose w x q (.twig o) (fun T => CompactTree.choose w y q T g) = 0
  rw [he]
  simpa only [zero_mul] using CompactTree.choose_mulConst w x q (.twig o) 0 (fun _ => 1)

theorem run_retained_wrappedTwig_zero (w : CompactWeights) (q : ClockLevel) (left : Bool) (o p x y : X)
    (hxp : x ≠ p) (hyp : y ≠ p) (f : CompactTree X → ℝ) :
    CompactTree.run w q [x,y] (.twig o)
      (fun T => retainedSplitTest q x y f (wrapScalarTwig left q p T)) = 0 := by
  let F (T : CompactTree X) := f (wrapScalarTwig left q p T)
  have he (T : CompactTree X) (hT : T.labels = y ::ₘ x ::ₘ o ::ₘ 0) :
      retainedSplitTest q x y f (wrapScalarTwig left q p T) = retainedSplitTest q x y F T := by
    have hTx : x ∈ T.labels := by rw [hT]; simp
    have hTy : y ∈ T.labels := by rw [hT]; simp
    unfold retainedSplitTest
    rw [laterSplit_wrap_level left q p x y hxp hyp T hTx hTy,laterSplit_wrap_leaf left q p x y hxp T]
  rw [CompactTree.runTwoTwig_congr_on_labels w q o x y _ _ he,run_retained_twig_zero w q o x y F]

theorem choose_retained_after_earlierBirth_zero (w : CompactWeights) (lower r q : ClockLevel)
    (hrq : r < q) (hq : w.free {q} = 0) (o p x y : X)
    (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p)
    (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (CompactTree.branchAt r x (scalarPairTree o p q))
      (retainedSplitTest q x y f) = 0 := by
  let T := scalarPairTree o p q
  let W (v : ClockLevel) : ℝ := if v = q then 1 else 0
  have hTx : x ∉ T.labels := by simp [T,scalarPairTree_labels,hxo,hxp]
  have hTy : y ∉ T.labels := by simp [T,scalarPairTree_labels,hyo,hyp]
  have he (U : CompactTree X) : retainedSplitTest q x y f U = laterSplitTest r x y W f U := by
    unfold retainedSplitTest laterSplitTest W
    by_cases hS : U.shareLeaf x y
    · simp [hS]
    · by_cases hL : U.sharedLevel x y = q
      · simp [hS,hL,hrq]
      · simp [hS,hL]
  rw [funext he]
  change CompactTree.choose w y lower (fork₂ r T (.twig x)) (laterSplitTest r x y W f) = 0
  rw [choose_later_only_right w lower r r le_rfl x y hxy T (.twig x) hTx hTy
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
  change retainedSplitTest q x y f (scalarPairCommonBirth r z q o p x y) = 0
  apply retainedSplitTest_zero_of_level
  have hs : (scalarPairCommonBirth r z q o p x y).sharedLevel x y = z := by
    simp [scalarPairCommonBirth,fork₂,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
      scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,hxy,hxy.symm,hxo,hxp]
  rwa [hs]

end
end SKSharp.Scalar
