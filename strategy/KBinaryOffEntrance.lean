module
public import KBinaryOffScalarKernel
public import KScalarLowerCutPair

@[expose] public section

open MeasureTheory Set Multiset Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat CompactTree
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem scalarPairTree_pair_geometry (q : ClockLevel) (o p : X) (hop : o≠p) :
    ¬(scalarPairTree o p q).shareLeaf o p ∧ (scalarPairTree o p q).sharedLevel o p=q := by
  simp [scalarPairTree,CompactTree.twig,shareLeaf,shareLeafForest,sharedLevel,sharedLevelForest,CompactTree.labels,hop,Ne.symm hop]

theorem scalarCovariance_commonBirth (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (r q z : ClockLevel) (hrq : r<q) (hrz : r<z) (o p x y : X)
    (hop : o≠p) (hxy : x≠y) (hxo : x≠o) (hxp : x≠p) (hyo : y≠o) (hyp : y≠p) :
    scalarCovariance β μ (keepPair o p) (keepPair x y) (scalarPairCommonBirth r z q o p x y) =
      conditionalSquareCovariance β μ z q r := by
  let T := scalarPairCommonBirth r z q o p x y
  have hOrd : T.orderedForks := by
    have hQ := scalarPairTree_order_before q o p
    have hZ := scalarPairTree_order_before z x y
    exact ⟨hQ.2 r hrq,hQ.1,hZ.2 r hrz,hZ.1,trivial⟩
  have hl : T.labels=y ::ₘ x ::ₘ o ::ₘ p ::ₘ 0 := by
    change (scalarPairTree o p q).labels+((scalarPairTree x y z).labels+0)=_
    rw [add_zero,add_comm,scalarPairTree_labels,scalarPairTree_labels,cons_add,cons_add,zero_add,cons_swap x y]
  have hd : T.labels.Nodup := by
    rw [hl]
    simp [nodup_cons,Ne.symm hxy,hxo,hxp,hyo,hyp,hop]
  have hp := scalarPairTree_pair_geometry q o p hop
  have hx := scalarPairTree_pair_geometry z x y hxy
  have hs₁ : ¬T.shareLeaf o p := by
    change ¬((scalarPairTree o p q).shareLeaf o p ∨ (scalarPairTree x y z).shareLeaf o p ∨ False)
    simp only [or_false,not_or]
    exact ⟨hp.1,fun h => by
      have he := shareLeaf_mem_labels o p _ h
      simpa [scalarPairTree_labels,Ne.symm hxo,Ne.symm hyo] using he.1⟩
  have hs₂ : ¬T.shareLeaf x y := by
    change ¬((scalarPairTree o p q).shareLeaf x y ∨ (scalarPairTree x y z).shareLeaf x y ∨ False)
    simp only [or_false,not_or]
    exact ⟨fun h => by
      have he := shareLeaf_mem_labels x y _ h
      simpa [scalarPairTree_labels,hxo,hxp] using he.1,hx.1⟩
  have hL₁ : T.sharedLevel o p=q := by
    change (if o∈(scalarPairTree o p q).labels ∧ p∈(scalarPairTree o p q).labels
      then (scalarPairTree o p q).sharedLevel o p else
        sharedLevelForest o p r (.cons (scalarPairTree x y z) .nil))=q
    rw [ite_eq_left (by simp [scalarPairTree_labels]),hp.2]
  have hL₂ : T.sharedLevel x y=z := by
    change (if x∈(scalarPairTree o p q).labels ∧ y∈(scalarPairTree o p q).labels then
      (scalarPairTree o p q).sharedLevel x y else (if x∈(scalarPairTree x y z).labels ∧
        y∈(scalarPairTree x y z).labels then (scalarPairTree x y z).sharedLevel x y else r))=z
    rw [ite_eq_right (by simp [scalarPairTree_labels,hxo,hxp]),
      ite_eq_left (by simp [scalarPairTree_labels]),hx.2]
  rw [scalarCovariance_four_eq_root_sub β hβ μ o p x y hop hxy T hOrd hd hl hs₁ hs₂,
    hL₁,hL₂,scalarRootValue_pairCommonBirth β hβ μ r z q hrz.le hrq.le,conditionalSquareCovariance,mul_comm (Gamma β μ q)]

private theorem noAtom_ne_ae (ν : Measure ClockLevel) {q : ClockLevel} (hν : ν {q}=0) :
    ∀ᵐ z ∂ν,z≠q := by
  rw [ae_iff]
  simpa only [not_not,Set.ofPred_eq_eq_singleton] using hν

set_option maxHeartbeats 1700000 in
theorem scalarPair_run_offSplit_covariance_from (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s∈Set.Icc 0 1) (hμ : μ∈scalarFloor s) (hν : ∀ r,parisiFreeMeasure μ s {r}=0)
    (t q : ClockLevel) (htq : t<q) (o p x y : X) (hop : o≠p) (hxy : x≠y)
    (hxo : x≠o) (hxp : x≠p) (hyo : y≠o) (hyp : y≠p)
    (W : ClockLevel→ℝ) (hW : Measurable W) {B : ℝ} (hB : 0≤B) (hWb : ∀ z,‖W z‖≤B) :
    let ν := parisiFreeMeasure μ s
    (scalarPairTree o p q).run (nativeScalarWeights μ s) t [x,y]
      (offSplitTest q x y ((Set.Ioi t).indicator W) (scalarCovariance β μ (keepPair o p) (keepPair x y))) =
      (∫ z in Set.Ioi t, W z*(-(2/β^2)*covarianceKernel β μ (q,z)) ∂ν) -
        ∫ r in Set.Ioc 0 t, ∫ z in Set.Ioi t, W z*conditionalSquareCovariance β μ z q r ∂ν ∂ν := by
  intro ν
  let T := scalarPairTree o p q
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let C := scalarCovariance β μ (keepPair o p) (keepPair x y)
  let W₀ := (Set.Ioi t).indicator W
  let F := offSplitTest q x y W₀ C
  let f (z : ClockLevel) := W₀ z*(-(2/β^2)*covarianceKernel β μ (q,z))
  have hq : 0<q := t.property.1.trans_lt htq
  have hW₀ : Measurable W₀ := hW.indicator measurableSet_Ioi
  have hWb₀ (z : ClockLevel) : ‖W₀ z‖≤B := by
    by_cases hz : z∈Set.Ioi t
    · rw [show W₀ z=W z from indicator_of_mem hz _]
      exact hWb z
    · rw [show W₀ z=0 from indicator_of_notMem hz _ ,norm_zero]
      exact hB
  have hS := scalarPair_run_offSplit_covariance_split β hβ μ s hs hμ hν q hq o p x y hop hxy hxo hxp hyo hyp
    W₀ hW₀ hB hWb₀
  have hK : Continuous (fun z : ClockLevel => -(2/β^2)*covarianceKernel β μ (q,z)) :=
    ((continuous_covarianceKernel β hβ μ).comp (continuous_const.prodMk continuous_subtype_val)).const_mul _
  have hf : Integrable f ν := by
    obtain ⟨M,hM⟩ := (isCompact_range hK.norm).bddAbove
    refine (integrable_const (B*M)).mono' ((hW₀.mul hK.measurable).aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [show f z=W₀ z*(-(2/β^2)*covarianceKernel β μ (q,z)) from rfl,norm_mul]
    exact mul_le_mul (hWb₀ _) (hM ⟨z,rfl⟩) (norm_nonneg _) hB
  have hUnion : Set.Ioo (0:ClockLevel) q ∪ Set.Ioc q 1 = Set.Ioi 0 \ {q} := by
    ext z
    constructor
    · intro h
      rcases h with h|h
      · exact ⟨h.1,h.2.ne⟩
      · exact ⟨hq.trans h.1,h.1.ne'⟩
    · rintro ⟨h₁,h₂⟩
      rcases lt_or_gt_of_ne h₂ with h|h
      · exact Or.inl ⟨h₁,h⟩
      · exact Or.inr ⟨h,z.property.2⟩
  have hDis : Disjoint (Set.Ioo (0:ClockLevel) q) (Set.Ioc q 1) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁.2.not_ge h₂.1.le)
  have hArea :
      (∫ z in Set.Ioo (0:ClockLevel) q,f z ∂ν)+(∫ z in Set.Ioc q 1,f z ∂ν) =
        ∫ z in Set.Ioi t,W z*(-(2/β^2)*covarianceKernel β μ (q,z)) ∂ν := by
    rw [←setIntegral_union hDis measurableSet_Ioc hf.integrableOn hf.integrableOn,hUnion,
      setIntegral_congr_set (show Set.Ioi (0:ClockLevel) \ {q}=ᵐ[ν] Set.Ioi 0 from by
        filter_upwards [noAtom_ne_ae ν (hν q)] with z hz
        simp only [mem_sdiff,mem_singleton_iff,hz,not_false_eq_true,and_true])]
    have hLower : (∫ z in Set.Ioi (0:ClockLevel),f z ∂ν)=∫ z in Set.Ioi t,f z ∂ν := by
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        (Set.Ioi_subset_Ioi (show (0:ClockLevel)≤t from t.property.1))
      exact .of_forall fun z hz => by
        change W₀ z*_ = 0
        rw [show W₀ z=0 from indicator_of_notMem hz.2 _,zero_mul]
    rw [hLower]
    refine setIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)
    change W₀ z*_ = W z*_
    rw [show W₀ z=W z from indicator_of_mem hz _]
  have hFM : TreeTestMeasurable (fun _ : Unit => F) :=
    offSplitTest_measurable q x y W₀ hW₀ (fun P =>
      (scalarSelected_measurable β μ _ P).sub ((scalarSelected_measurable β μ _ P).mul (scalarSelected_measurable β μ _ P)))
  have hFb := offSplitTest_bound q x y W₀ C hB (by norm_num : 0≤(2:ℝ)) hWb₀
    (scalarCovariance_bound β μ (keepPair o p) (keepPair x y))
  have hFo := scalarPairTree_order_before q o p
  have hSub := T.run_pair_lower_sub_above w (nativeScalarWeights_bounded μ s hs)
    (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s) x y hxy
    (by simp [T,scalarPairTree_labels,hxo,hxp]) (by simp [T,scalarPairTree_labels,hyo,hyp])
    0 t t.property.1 hFo.1 (hFo.2 t htq) F hFM hFb
    (fun U h => by
      unfold F offSplitTest
      split_ifs
      · rw [show W₀ (U.sharedLevel x y)=0 from indicator_of_notMem (not_lt.mpr h) _,zero_mul]
      · rfl)
    (fun U h => by simp [F,offSplitTest,h])
  have hCom :
      (∫ r in Set.Ioc 0 t, ∫ z in Set.Ioi t,F (fork₂ r T (scalarPairTree x y z)) ∂ν ∂ν) =
        ∫ r in Set.Ioc 0 t, ∫ z in Set.Ioi t,W z*conditionalSquareCovariance β μ z q r ∂ν ∂ν := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    apply integral_congr_ae
    filter_upwards [(noAtom_ne_ae ν (hν q)).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := t))] with z hz hzt
    let U := scalarPairCommonBirth r z q o p x y
    have hSU : ¬U.shareLeaf x y := by
      simp [U,scalarPairCommonBirth,fork₂,scalarPairTree,CompactTree.twig,shareLeaf,shareLeafForest,hxy,Ne.symm hxy,hxo,hxp]
    have hLU : U.sharedLevel x y=z := by
      simp [U,scalarPairCommonBirth,fork₂,scalarPairTree,CompactTree.twig,sharedLevel,sharedLevelForest,
        CompactTree.labels,forestLabels,hxo,hxp,hxy,Ne.symm hxy]
    change offSplitTest q x y W₀ C U=_
    unfold offSplitTest
    rw [hLU,ite_eq_left ⟨hSU,hz⟩,show W₀ z=W z from indicator_of_mem hzt _,
      show C U=conditionalSquareCovariance β μ z q r from scalarCovariance_commonBirth β hβ μ r q z
        (hr.2.trans_lt htq) (hr.2.trans_lt hzt) o p x y hop hxy hxo hxp hyo hyp]
  change T.run w 0 [x,y] F-T.run w t [x,y] F = _ at hSub
  change T.run w 0 [x,y] F= _ at hS
  change T.run w t [x,y] F=_
  change T.run w 0 [x,y] F-T.run w t [x,y] F=
    ∫ r in Set.Ioc 0 t, ∫ z in Set.Ioi t,F (fork₂ r T (scalarPairTree x y z)) ∂ν ∂ν at hSub
  rw [hCom,hS,hArea] at hSub
  linarith only [hSub]

end
end SKSharp.Scalar
