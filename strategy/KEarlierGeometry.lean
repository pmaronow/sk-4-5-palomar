module
public import KCompactChoiceSupport
public import KScalarEarlierPrice

@[expose] public section

open MeasureTheory Set Multiset SKSharp.Heat Paper
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def earlierSplitTest (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ)
    (f : CompactTree X → ℝ) (T : CompactTree X) : ℝ :=
  if T.sharedLevel x y < q then W (T.sharedLevel x y) * f T else 0

def binaryLateChoice (w : CompactWeights) (q : ClockLevel) (o p x : X) (f : CompactTree X → ℝ) : ℝ :=
  CompactTree.choose w x q (.twig o) (fun t => f (fork₂ q t (.twig p)))+
  CompactTree.choose w x q (.twig p) (fun t => f (fork₂ q (.twig o) t))+
  (w.left q-2*w.right q)*f (fork₃ q (.twig x) (.twig o) (.twig p))

theorem choose_binary_split (w : CompactWeights) (lower q : ClockLevel)
    (o p x : X) (f : CompactTree X → ℝ) :
    CompactTree.choose w x lower (scalarPairTree o p q) f =
      binaryLateChoice w q o p x f-
        ∫ r in Ioo lower q, f (CompactTree.branchAt r x (scalarPairTree o p q)) ∂w.free := by
  simp only [scalarPairTree,CompactTree.choose,CompactTree.chooseChildren,CompactForest.length,
    Nat.cast_succ,Nat.cast_zero,zero_add,add_zero,binaryLateChoice,fork₂,fork₃]
  ring

theorem lateChoice_congr (w : CompactWeights) (q : ClockLevel) (o p x : X)
    (f g : CompactTree X → ℝ) (h : ∀ cs : CompactForest X, CompactTree.forestAtLeast q cs →
      CompactTree.forestLabels cs = x ::ₘ (o ::ₘ p ::ₘ 0) →
        f (.fork q cs) = g (.fork q cs)) :
    binaryLateChoice w q o p x f = binaryLateChoice w q o p x g := by
  classical
  have h₁ : CompactTree.choose w x q (.twig o) (fun t => f (fork₂ q t (.twig p))) =
      CompactTree.choose w x q (.twig o) (fun t => g (fork₂ q t (.twig p))) := by
    rw [CompactTree.twig,CompactTree.choose,CompactTree.choose]
    have he : f (fork₂ q (.leaf (x ::ₘ o ::ₘ 0)) (.twig p)) = g (fork₂ q (.leaf (x ::ₘ o ::ₘ 0)) (.twig p)) := by
      apply h
      · exact ⟨trivial,trivial,trivial⟩
      · simp [CompactTree.forestLabels,CompactTree.labels,CompactTree.twig,cons_add]
    rw [he]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    apply h
    · exact ⟨⟨hr.1.le,trivial,trivial,trivial⟩,trivial,trivial⟩
    · simp [CompactTree.branchAt,CompactTree.twig,CompactTree.forestLabels,CompactTree.labels,cons_add,
        cons_swap o x]
  have h₂ : CompactTree.choose w x q (.twig p) (fun t => f (fork₂ q (.twig o) t)) =
      CompactTree.choose w x q (.twig p) (fun t => g (fork₂ q (.twig o) t)) := by
    rw [show CompactTree.twig p = .leaf (p ::ₘ 0) from rfl,CompactTree.choose,CompactTree.choose]
    have he : f (fork₂ q (.twig o) (.leaf (x ::ₘ p ::ₘ 0))) = g (fork₂ q (.twig o) (.leaf (x ::ₘ p ::ₘ 0))) := by
      apply h
      · exact ⟨trivial,trivial,trivial⟩
      · simp [CompactTree.forestLabels,CompactTree.labels,CompactTree.twig]
    rw [he]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    apply h
    · exact ⟨trivial,⟨hr.1.le,trivial,trivial,trivial⟩,trivial⟩
    · simp [CompactTree.branchAt,CompactTree.twig,CompactTree.forestLabels,CompactTree.labels]
      change p ::ₘ o ::ₘ x ::ₘ 0 = x ::ₘ o ::ₘ p ::ₘ 0
      rw [cons_swap p o,cons_swap p x,cons_swap o x]
  have h₃ : f (fork₃ q (.twig x) (.twig o) (.twig p)) = g (fork₃ q (.twig x) (.twig o) (.twig p)) := by
    apply h
    · exact ⟨trivial,trivial,trivial,trivial⟩
    · simp [CompactTree.forestLabels,CompactTree.labels,CompactTree.twig]
      exact cons_swap o x _
  rw [binaryLateChoice,binaryLateChoice,h₁,h₂,h₃]

theorem sharedLevel_branchAt_new_left (r : ClockLevel) (x y : X) (T : CompactTree X)
    (hxy : x ≠ y) (hx : x ∉ T.labels) :
    (CompactTree.branchAt r x T).sharedLevel x y = r := by
  classical
  simp [CompactTree.branchAt,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.twig,CompactTree.labels,hx,hxy.symm]

theorem sharedLevel_branchAt_new_right (r : ClockLevel) (x y : X) (T : CompactTree X)
    (hxy : x ≠ y) (hy : y ∉ T.labels) :
    (CompactTree.branchAt r y T).sharedLevel x y = r := by
  classical
  simp [CompactTree.branchAt,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.twig,CompactTree.labels,hy,hxy]

theorem choose_earlier_outside_fork (w : CompactWeights) (lower q : ClockLevel)
    (x y : X) (hxy : x ≠ y) (cs : CompactForest X) (hc : CompactTree.forestAtLeast q cs)
    (hy : y ∉ CompactTree.forestLabels cs) (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (.fork q cs) (earlierSplitTest q x y W f) =
      -∫ r in Ioo lower q, W r*f (CompactTree.branchAt r y (.fork q cs)) ∂w.free := by
  have hzero (T : CompactTree X) (hT : CompactTree.forksAtLeast q T) :
      earlierSplitTest q x y W f T = 0 := by
    simp only [earlierSplitTest,not_lt_of_ge (CompactTree.sharedLevel_ge_of_forksAtLeast x y q T hT),ite_false]
  have hC : CompactTree.chooseChildren w y q cs (fun ts => earlierSplitTest q x y W f (.fork q ts)) = 0 :=
    CompactTree.chooseForest_zero_of_forestAtLeast w y q q le_rfl cs hc _ (fun ts ht => hzero _ ⟨le_rfl,ht⟩)
  rw [CompactTree.choose,hC,hzero (.fork q (.cons (.twig y) cs)) ⟨le_rfl,trivial,hc⟩,mul_zero,zero_add,zero_sub]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  change earlierSplitTest q x y W f (CompactTree.branchAt r y (.fork q cs)) = _
  simp only [earlierSplitTest,sharedLevel_branchAt_new_right r x y (.fork q cs) hxy hy,hr.2,ite_true]

theorem lateChoice_earlier_second (w : CompactWeights) (lower q : ClockLevel)
    (o p x y : X) (hxy : x ≠ y) (hyo : y ≠ o) (hyp : y ≠ p)
    (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    binaryLateChoice w q o p x (fun T => CompactTree.choose w y lower T (earlierSplitTest q x y W f)) =
      binaryLateChoice w q o p x (fun T => -∫ r in Ioo lower q,
        W r*f (CompactTree.branchAt r y T) ∂w.free) := by
  apply lateChoice_congr
  intro cs hc hl
  apply choose_earlier_outside_fork w lower q x y hxy cs hc
  rw [hl]
  simp [hxy.symm,hyo,hyp]

theorem scalarPairTree_labels (q : ClockLevel) (o p : X) :
    (scalarPairTree o p q).labels = o ::ₘ p ::ₘ 0 := by
  simp [scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels]

theorem choose_earlier_inside_first_birth (w : CompactWeights) (lower r q : ClockLevel)
    (hrq : r < q) (o p x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p)
    (hyo : y ≠ o) (hyp : y ≠ p) (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (CompactTree.branchAt r x (scalarPairTree o p q))
      (earlierSplitTest q x y W f) =
        W r*CompactTree.choose w y r (scalarPairTree o p q) (fun T => f (CompactTree.branchAt r x T))-
        (∫ z in Ioo r q, W z*f (scalarPairCommonBirth r z q o p x y) ∂w.free)+
        (w.left r-2*w.right r)*(W r*f (scalarPairTwoBorn r q o p x y))-
        ∫ z in Ioo lower r, W z*f (CompactTree.branchAt z y (CompactTree.branchAt r x (scalarPairTree o p q))) ∂w.free := by
  classical
  let T := scalarPairTree o p q
  let g := earlierSplitTest q x y W f
  have hTx : x ∉ T.labels := by simp [T,scalarPairTree_labels,hxo,hxp]
  have hTy : y ∉ T.labels := by simp [T,scalarPairTree_labels,hyo,hyp]
  have hg : CompactTree.choose w y r T (fun S => g (CompactTree.branchAt r x S)) =
      W r*CompactTree.choose w y r T (fun S => f (CompactTree.branchAt r x S)) := by
    rw [←CompactTree.choose_mulConst]
    apply CompactTree.choose_congr_on_labels
    intro S hS
    have hSx : x ∉ S.labels := by rw [hS]; simp [hxy,hTx]
    simp only [g,earlierSplitTest,sharedLevel_branchAt_new_left r x y S hxy hSx,hrq,ite_true]
  have hshare : g (fork₂ r T (.leaf (y ::ₘ x ::ₘ 0))) = 0 := by
    have hsl : (fork₂ r T (.leaf (y ::ₘ x ::ₘ 0))).sharedLevel x y = 1 := by
      simp [fork₂,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.labels,hTx]
    simp only [g,earlierSplitTest,hsl,not_lt_of_ge (show q ≤ (1:ClockLevel) from q.property.2),ite_false]
  have hcommon (z : ClockLevel) :
      (scalarPairCommonBirth r z q o p x y).sharedLevel x y = z := by
    simp [scalarPairCommonBirth,fork₂,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
      scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,hxy,hxy.symm,
      hxo,hxp]
  have htwig : CompactTree.choose w y r (.twig x) (fun S => g (fork₂ r T S)) =
      -(∫ z in Ioo r q, W z*f (scalarPairCommonBirth r z q o p x y) ∂w.free) := by
    rw [CompactTree.twig,CompactTree.choose,hshare,zero_sub]
    congr 1
    let J := Iio q
    let F (z : ClockLevel) := W z*f (scalarPairCommonBirth r z q o p x y)
    have he (z : ClockLevel) : g (fork₂ r T (CompactTree.branchAt z y (.leaf (x ::ₘ 0)))) = J.indicator F z := by
      change g (scalarPairCommonBirth r z q o p x y) = _
      simp only [g,earlierSplitTest,hcommon]
      rfl
    change (∫ z in Ioc r 1, g (fork₂ r T (CompactTree.branchAt z y (.leaf (x ::ₘ 0)))) ∂w.free) = _
    rw [funext he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
    have he' : J ∩ Ioc r 1 = Ioo r q := by
      ext z
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,z.property.2⟩⟩
    rw [he']
  have hnew : g (scalarPairTwoBorn r q o p x y) = W r*f (scalarPairTwoBorn r q o p x y) := by
    have hsl : (scalarPairTwoBorn r q o p x y).sharedLevel x y = r := by
      simp [scalarPairTwoBorn,fork₃,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
        CompactTree.labels,CompactTree.twig,scalarPairTree_labels,hxo,hxp,hxy,hxy.symm]
    simp only [g,earlierSplitTest,hsl,hrq,ite_true]
  have hearly : (∫ z in Ioo lower r, g (CompactTree.branchAt z y (CompactTree.branchAt r x T)) ∂w.free) =
      ∫ z in Ioo lower r, W z*f (CompactTree.branchAt z y (CompactTree.branchAt r x T)) ∂w.free := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have hnot : y ∉ (CompactTree.branchAt r x T).labels := by
      simp [CompactTree.branchAt,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,hTy,hxy.symm]
    change g (CompactTree.branchAt z y (CompactTree.branchAt r x T)) = _
    simp only [g,earlierSplitTest,sharedLevel_branchAt_new_right z x y (CompactTree.branchAt r x T) hxy hnot,
      hz.2.trans hrq,ite_true]
  change CompactTree.choose w y lower (CompactTree.branchAt r x T) g = _
  simp only [CompactTree.branchAt,CompactTree.choose,CompactTree.chooseChildren,CompactForest.length,
    Nat.cast_succ,Nat.cast_zero,zero_add,add_zero]
  change CompactTree.choose w y r T (fun S => g (CompactTree.branchAt r x S))+
    CompactTree.choose w y r (.twig x) (fun S => g (fork₂ r T S))+
    (w.left r-(1+1)*w.right r)*g (scalarPairTwoBorn r q o p x y)-
    (∫ z in Ioo lower r, g (CompactTree.branchAt z y (CompactTree.branchAt r x T)) ∂w.free) = _
  rw [hg,htwig,hnew,hearly]
  simp only [T,CompactTree.branchAt]
  ring

theorem run_earlier_binary_raw (w : CompactWeights) (lower q : ClockLevel)
    (o p x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p)
    (hyo : y ≠ o) (hyp : y ≠ p) (W : ClockLevel → ℝ) (f : CompactTree X → ℝ) :
    CompactTree.run w lower [x,y] (scalarPairTree o p q) (earlierSplitTest q x y W f) =
    binaryLateChoice w q o p x (fun T => -∫ r in Ioo lower q, W r*f (CompactTree.branchAt r y T) ∂w.free)-
    ∫ r in Ioo lower q,
      W r*CompactTree.choose w y r (scalarPairTree o p q) (fun T => f (CompactTree.branchAt r x T))-
      (∫ z in Ioo r q, W z*f (scalarPairCommonBirth r z q o p x y) ∂w.free)+
      (w.left r-2*w.right r)*(W r*f (scalarPairTwoBorn r q o p x y))-
      (∫ z in Ioo lower r, W z*f (CompactTree.branchAt z y (CompactTree.branchAt r x (scalarPairTree o p q))) ∂w.free) ∂w.free := by
  simp only [CompactTree.run,choose_binary_split w lower q o p x]
  rw [lateChoice_earlier_second w lower q o p x y hxy hyo hyp]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  exact choose_earlier_inside_first_birth w lower r q hr.2 o p x y hxy hxo hxp hyo hyp W f

end
end SKSharp.Scalar
