module
public import KBinaryScalarPayoff
public import KScalarRunPrice
public import KLaterRunPrice
public import ShortMixedScalarAtom
public import KSitesLinearLimit

@[expose] public section

open MeasureTheory Set Multiset Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat CompactTree CompactShape
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def offSplitTest (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ)
    (F : CompactTree X → ℝ) (T : CompactTree X) : ℝ :=
  if ¬T.shareLeaf x y ∧ T.sharedLevel x y≠q then W (T.sharedLevel x y)*F T else 0

theorem offSplitTest_measurable (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ) (hW : Measurable W)
    {F : CompactTree X → ℝ} (hF : CompactPayoffMeasurable F) :
    CompactPayoffMeasurable (offSplitTest q x y W F) := by
  intro S
  let _ : BorelSpace (clocks S) := clockBorel S
  have hL : Measurable (fun z : Unit×clocks S => (CompactShape.realize S z.2).sharedLevel x y) :=
    (continuous_sharedLevel x y S).measurable.comp measurable_snd
  have hG : MeasurableSet {z : Unit×clocks S |
      ¬(CompactShape.realize S z.2).shareLeaf x y ∧ (CompactShape.realize S z.2).sharedLevel x y≠q} := by
    simp_rw [shareLeaf_realize]
    exact (MeasurableSet.const _).inter (hL (measurableSet_singleton q)).compl
  exact ((hW.comp hL).mul (hF S)).ite hG measurable_const

theorem offSplitTest_bound (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ) (F : CompactTree X → ℝ)
    {B C : ℝ} (hB : 0≤B) (hC : 0≤C) (hW : ∀ r,‖W r‖≤B) (hF : ∀ T,‖F T‖≤C)
    (T : CompactTree X) : ‖offSplitTest q x y W F T‖≤B*C := by
  unfold offSplitTest
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul (hW _) (hF _) (norm_nonneg _) hB
  · exact (norm_zero.trans_le (mul_nonneg hB hC))

theorem earlierSplitTest_measurable (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ) (hW : Measurable W)
    {F : CompactTree X → ℝ} (hF : CompactPayoffMeasurable F) :
    CompactPayoffMeasurable (earlierSplitTest q x y W F) := by
  intro S
  let _ : BorelSpace (clocks S) := clockBorel S
  have hL : Measurable (fun z : Unit×clocks S => (CompactShape.realize S z.2).sharedLevel x y) :=
    (continuous_sharedLevel x y S).measurable.comp measurable_snd
  have hG : MeasurableSet {z : Unit×clocks S | (CompactShape.realize S z.2).sharedLevel x y<q} :=
    measurableSet_lt hL measurable_const
  exact ((hW.comp hL).mul (hF S)).ite hG measurable_const

theorem earlierSplitTest_bound (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ) (F : CompactTree X → ℝ)
    {B C : ℝ} (hB : 0≤B) (hC : 0≤C) (hW : ∀ r,‖W r‖≤B) (hF : ∀ T,‖F T‖≤C)
    (T : CompactTree X) : ‖earlierSplitTest q x y W F T‖≤B*C := by
  unfold earlierSplitTest
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul (hW _) (hF _) (norm_nonneg _) hB
  · exact (norm_zero.trans_le (mul_nonneg hB hC))

theorem offSplitTest_eq_earlier_add_later (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ)
    (F : CompactTree X → ℝ) (T : CompactTree X) (hd : T.labels.Nodup) :
    offSplitTest q x y W F T=earlierSplitTest q x y W F T+laterSplitTest q x y W F T := by
  have h (hL : T.shareLeaf x y) : ¬T.sharedLevel x y<q := by
    simpa only [T.sharedLevel_eq_one_of_share x y hd hL] using (not_lt_of_ge (show q≤1 from q.property.2))
  rcases lt_trichotomy (T.sharedLevel x y) q with he | he | he
  · have hl : ¬T.shareLeaf x y := fun H => h H he
    simp [offSplitTest,earlierSplitTest,laterSplitTest,hl,he,he.ne,he.not_gt]
  · simp [offSplitTest,earlierSplitTest,laterSplitTest,he]
  · simp [offSplitTest,earlierSplitTest,laterSplitTest,he,he.ne',he.not_gt]

private theorem gamma_norm_le_one (β : ℝ) (μ : Paper.ParisiMeasure) (q : Paper.Overlap) : ‖Gamma β μ q‖≤1 := by
  unfold Gamma
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := canonicalBrownianMeasure) (C := 1) (.of_forall fun ω => by
      simp only [M,jetProcess,parisiSpatialJet_one,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_parisiGradient_le_one β μ _))

theorem scalarPairTree_order_before (q : ClockLevel) (o p : X) :
    (scalarPairTree o p q).orderedForks ∧ ∀ a<q, Sites.Before a (scalarPairTree o p q) := by
  constructor
  · simp [scalarPairTree,CompactTree.twig,CompactTree.orderedForks,CompactTree.orderedForest]
  · intro a h al cs ha
    cases ha
    exact h

private theorem four_labels_nodup (o p x y : X) (hop : o≠p) (hxy : x≠y)
    (hxo : x≠o) (hxp : x≠p) (hyo : y≠o) (hyp : y≠p) :
    (y ::ₘ x ::ₘ o ::ₘ p ::ₘ 0).Nodup := by
  simp [nodup_cons,Ne.symm hxy,hxo,hxp,hyo,hyp,hop]

set_option maxHeartbeats 2000000 in
theorem scalarPair_run_offSplit_covariance_split (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s∈Set.Icc 0 1) (hμ : μ∈scalarFloor s) (hν : ∀ r,parisiFreeMeasure μ s {r}=0)
    (q : ClockLevel) (hq : 0<q) (o p x y : X) (hop : o≠p) (hxy : x≠y)
    (hxo : x≠o) (hxp : x≠p) (hyo : y≠o) (hyp : y≠p)
    (W : ClockLevel → ℝ) (hW : Measurable W) {B : ℝ} (hB : 0≤B) (hWb : ∀ z,‖W z‖≤B) :
    (scalarPairTree o p q).run (nativeScalarWeights μ s) 0 [x,y]
      (offSplitTest q x y W (scalarCovariance β μ (keepPair o p) (keepPair x y))) =
      (∫ z in Set.Ioo (0:ClockLevel) q, W z*(-(2/β^2)*covarianceKernel β μ (q,z)) ∂parisiFreeMeasure μ s) +
      ∫ z in Set.Ioc q 1, W z*(-(2/β^2)*covarianceKernel β μ (q,z)) ∂parisiFreeMeasure μ s := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let T := scalarPairTree o p q
  let F := scalarRootValue (X := X) β μ
  let C := scalarCovariance β μ (keepPair o p) (keepPair x y)
  let Z (z : ClockLevel) := W z*(Gamma β μ q*Gamma β μ z)
  have hZm : Measurable Z := hW.mul
    (((continuousOn_iff_continuous_domRestrict.mp (continuousOn_Gamma β hβ μ)).measurable).const_mul _)
  have hZb (z : ClockLevel) : ‖Z z‖≤B := by
    rw [show Z z=W z*(Gamma β μ q*Gamma β μ z) from rfl,norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_of_le_one_right (norm_nonneg _) (gamma_norm_le_one β μ z)).trans (gamma_norm_le_one β μ q))).trans
      (hWb z)
  have hTo : T.orderedForks := (scalarPairTree_order_before q o p).1
  have hCA : CompactPayoffMeasurable C := fun S =>
    (scalarSelected_measurable β μ _ S).sub ((scalarSelected_measurable β μ _ S).mul (scalarSelected_measurable β μ _ S))
  have hCb (U : CompactTree X) : ‖C U‖≤2 := scalarCovariance_bound _ _ _ _ _
  have hQ : ∀ z : ClockLevel, 0<z → (μ : Measure ClockLevel) {z}=0 :=
    fun z hz => parisiMeasure_noAtom_of_free_noAtom μ s hs hμ z hz (hν z)
  have hCDF : ∀ z∈Set.Ioo (0:ℝ) 1, ContinuousAt (parisiCDF μ) z := by
    intro z hz
    exact parisiCDF_continuousAt_of_noAtom_at μ ⟨z,hz.1.le,hz.2.le⟩ (hQ _ hz.1)
  have hSup (U : CompactTree X) (hh : T.InsertionSupport (∅ : Set ClockLevel) [x,y] U)
      (ht : U.trimKeep (fun z => z=o ∨ z=p) = T.trimKeep (fun z => z=o ∨ z=p)) :
      U.labels=y ::ₘ x ::ₘ o ::ₘ p ::ₘ 0 ∧ U.labels.Nodup ∧ ¬U.shareLeaf o p ∧ U.sharedLevel o p=q := by
    have hl : U.labels=y ::ₘ x ::ₘ o ::ₘ p ::ₘ 0 := by
      rw [hh.2.2.1,scalarPairTree_labels]
      change x ::ₘ y ::ₘ (o ::ₘ p ::ₘ 0)=y ::ₘ x ::ₘ o ::ₘ p ::ₘ 0
      exact cons_swap _ _ _
    have hd : U.labels.Nodup := hl.symm ▸ four_labels_nodup o p x y hop hxy hxo hxp hyo hyp
    have ho : o∈U.labels := by simp [hl]
    have hp : p∈U.labels := by simp [hl]
    have hGeom := U.trim_pair_geometry (fun z => z=o ∨ z=p) T hh.1 (Or.inl rfl) (Or.inr rfl)
      (count_eq_one_of_mem hd ho) (count_eq_one_of_mem hd hp) (ht.trans (scalarPairTree_trimKeep_original q o p))
    have hSep : ¬T.shareLeaf o p := by
      simp [T,scalarPairTree,CompactTree.twig,shareLeaf,shareLeafForest,hop,Ne.symm hop]
    have hLevel : T.sharedLevel o p=q := by
      simp [T,scalarPairTree,CompactTree.twig,sharedLevel,sharedLevelForest,hop,Ne.symm hop,CompactTree.labels]
    exact ⟨hl,hd,fun he => hSep (hGeom.1.mp he),hGeom.2.trans hLevel⟩
  let E := earlierSplitTest q x y
  let L := laterSplitTest q x y
  have hSum :
      T.run w 0 [x,y] (offSplitTest q x y W C)=T.run w 0 [x,y] (fun U => E W C U+L W C U) := by
    apply T.run_congr_support w ∅ (measure_empty) 0 [x,y] hTo
    intro U hU
    have hl : U.labels=y ::ₘ x ::ₘ o ::ₘ p ::ₘ 0 := by
      rw [hU.2.2.1,scalarPairTree_labels]
      change x ::ₘ y ::ₘ (o ::ₘ p ::ₘ 0)=y ::ₘ x ::ₘ o ::ₘ p ::ₘ 0
      exact cons_swap _ _ _
    exact offSplitTest_eq_earlier_add_later q x y W C U (hl.symm ▸ four_labels_nodup o p x y hop hxy hxo hxp hyo hyp)
  have hRewrite (S : (ClockLevel → ℝ) → (CompactTree X → ℝ) → CompactTree X → ℝ)
      (hS : ∀ U : CompactTree X, ∀ A H, S A H U =
        if (S (fun _ => 1) (fun _ => 1) U = 1) then A (U.sharedLevel x y)*H U else 0)
      (hGate : ∀ U : CompactTree X, U.labels.Nodup → S (fun _ => 1) (fun _ => 1) U=1 → ¬U.shareLeaf x y) :
      T.run w 0 [x,y] (S W C) = T.run w 0 [x,y] (fun U => S W F U-S Z (fun _ => 1) U) := by
    apply T.run_congr_support_trim w ∅ measure_empty 0 [x,y] hTo (fun z => z=o ∨ z=p)
    · intro z hz he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact he.elim hxo hxp
      · exact he.elim hyo hyp
    intro U hU ht
    obtain ⟨hl,hd,hsA,hqU⟩ := hSup U hU ht
    rw [hS U W C,hS U W F,hS U Z (fun _ => 1)]
    split_ifs with h
    · have he := scalarCovariance_four_eq_root_sub β hβ μ o p x y hop hxy U hU.1 hd hl hsA (hGate U hd h)
      change C U=F U-Gamma β μ (U.sharedLevel o p)*Gamma β μ (U.sharedLevel x y) at he
      rw [he,hqU]
      dsimp only [Z]
      ring
    · rw [sub_zero]
  have hE := hRewrite E (by
    intro U A H
    unfold E earlierSplitTest
    by_cases h : U.sharedLevel x y<q
    · simp only [ite_eq_left h,mul_one,eq_self,ite_eq_left True.intro]
    · simp only [ite_eq_right h,zero_ne_one,ite_false])
    (by
      intro U hd hu hs
      unfold E earlierSplitTest at hu
      rw [U.sharedLevel_eq_one_of_share x y hd hs,ite_eq_right (not_lt_of_ge (show q≤(1:ClockLevel) from q.property.2))] at hu
      exact zero_ne_one hu)
  have hL := hRewrite L (by
    intro U A H
    unfold L laterSplitTest
    by_cases h : ¬U.shareLeaf x y ∧ q<U.sharedLevel x y
    · simp only [ite_eq_left h,mul_one,eq_self,ite_eq_left True.intro]
    · simp only [ite_eq_right h,zero_ne_one,ite_false])
    (by
      intro U _ h
      unfold L laterSplitTest at h
      split_ifs at h with he
      · exact he.1
      · exact False.elim (zero_ne_one h))
  have hw := nativeScalarWeights_bounded μ s hs
  have hwL := nativeScalarWeights_left_measurable μ s
  have hwR := nativeScalarWeights_right_measurable μ s
  have hOne : CompactPayoffMeasurable (fun _ : CompactTree X => (1:ℝ)) := fun _ => measurable_const
  have hF := scalarRootValue_testMeasurable (X := X) β μ
  have hFb := scalarRootValue_bound (X := X) β μ
  rw [hSum,T.run_static_add w hw (mul_nonneg hB (by norm_num : 0≤(2:ℝ))) hwL hwR 0 [x,y] _ _
    (earlierSplitTest_measurable q x y W hW hCA) (laterSplitTest_measurable hCA q x y W hW)
    (earlierSplitTest_bound q x y W C hB (by norm_num) hWb hCb)
    (laterSplitTest_bound q x y W C hB (by norm_num) hWb hCb),
    hE,hL,T.run_static_sub w hw (mul_nonneg hB zero_le_one) hwL hwR 0 [x,y] _ _
    (earlierSplitTest_measurable q x y W hW hF) (earlierSplitTest_measurable q x y Z hZm hOne)
    (earlierSplitTest_bound q x y W F hB zero_le_one hWb hFb)
    (earlierSplitTest_bound q x y Z _ hB zero_le_one hZb (by simp)),
    T.run_static_sub w hw (mul_nonneg hB zero_le_one) hwL hwR 0 [x,y] _ _
    (laterSplitTest_measurable hF q x y W hW) (laterSplitTest_measurable hOne q x y Z hZm)
    (laterSplitTest_bound q x y W F hB zero_le_one hWb hFb)
    (laterSplitTest_bound q x y Z _ hB zero_le_one hZb (by simp))]
  have hEarlier := scalarRun_earlier_covariance β hβ μ s hs hμ q
    (fun z hz => hCDF z ⟨hz.1,hz.2.trans_le q.property.2⟩) (fun z hz => hQ z hz.1)
    (hQ q hq) o p x y hxy hxo hxp hyo hyp W hW hB hWb
  have hLater := scalarRun_later_covariance β hβ μ s hs hμ q hq
    (fun z hz => hCDF z ⟨hz.1,hz.2.trans_le q.property.2⟩) (hQ q hq)
    o p x y hxy hxo hxp hyo hyp W hW hB hWb
    (fun u _ _ z hz => hCDF z ⟨q.property.1.trans_lt hz.1,hz.2.trans_le u.property.2⟩)
    (fun u hu _ => hQ u (hq.trans hu.1))
  have hZ : (fun z : ClockLevel => W z*(Gamma β μ z*Gamma β μ q))=Z := by ext z; rw [mul_comm (Gamma β μ z)]
  rw [hZ] at hEarlier
  change (_-_) + (_-_) = _
  rw [hEarlier,hLater]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z _
  dsimp only
  rw [covarianceKernel_symm β μ z q]

end
end SKSharp.Scalar
