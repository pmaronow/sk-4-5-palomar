module
public import KScalarWindowPair
public import KCompactRunLinear

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

mutual
  @[simp] theorem maskedScalarTree_empty (β : ℝ) (μ : Paper.ParisiMeasure)
      (a : ClockLevel) (T : CompactTree X) (v : ℝ) :
      maskedScalarTree β μ a (fun _ => false) T v = 1 := by
    cases T with
    | leaf A => simp [maskedScalarTree,selectTreeMarks,scalarTreeValue]
    | fork q cs =>
      change compactTransition β μ a q (maskedScalarForest β μ (max a q) (fun _ => false) cs) v = 1
      rw [funext (maskedScalarForest_empty β μ (max a q) cs),compactTransition_const]
  termination_by structural T

  @[simp] theorem maskedScalarForest_empty (β : ℝ) (μ : Paper.ParisiMeasure)
      (a : ClockLevel) (cs : CompactForest X) (v : ℝ) :
      maskedScalarForest β μ a (fun _ => false) cs v = 1 := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      change maskedScalarTree β μ a (fun _ => false) T v *
        maskedScalarForest β μ a (fun _ => false) ts v = 1
      rw [maskedScalarTree_empty β μ a T v,maskedScalarForest_empty β μ a ts v,one_mul]
  termination_by structural cs
end

set_option maxHeartbeats 1700000 in

theorem scalarWindow_retained_gamma_covariance_of_noAtom (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s)
    (a l q u : ClockLevel) (hq : q∈Ioo l u)
    (hNoAtom : (nativeScalarWeights μ s).free {q} = 0)
    (T : CompactTree X) (ho : T.orderedForks) (hd : T.labels.Nodup)
    (hTw : T.windowForks (Ioo l u)=q ::ₘ 0)
    (o p x y : X) (hop : o≠p) (hoT : o∈T.labels) (hpT : p∈T.labels)
    (hSep : ¬T.shareLeaf o p) (hLevel : T.sharedLevel o p=q)
    (hxy : x≠y) (hx : x∉T.labels) (hy : y∉T.labels) :
    T.run (nativeScalarWeights μ s) a [x,y]
      (retainedSplitTest q x y (scalarCovariance β μ (keepPair o p) (keepPair x y))) =
      2*GammaPrime β μ q/β^2 := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let A := keepPair o p
  let B := keepPair x y
  let C (z : X) := A z || B z
  let m := scalarSelected (X := X) β μ
  let G (f : CompactTree X → ℝ) := T.run w a [x,y] (retainedSplitTest q x y f)
  have hB₁ : B x=true := (keepPair_iff x y x).mpr (Finset.mem_insert_self ..)
  have hB₂ : B y=true := (keepPair_iff x y y).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hDeriv := hasDerivAt_scalarWindowTree_of_noAtom β hβ μ s hs hμ C 0 a l q u bot_le hq
    T (Deletion.from_strict ho) ho hTw x y hxy hx hy (by simp [C,hB₁]) (by simp [C,hB₂]) 0
    (t := (q:ℝ)) hq (by simpa only [kernelLevel_coe] using hNoAtom)
  simp only [kernelLevel_coe,retimeWindow_self] at hDeriv
  have hq1 : q<1 := hq.2.trans_le u.property.2
  have hq0 : (0:ClockLevel)<q := bot_le.trans_lt hq.1
  have hEq : (fun r => m C (retimeWindow q r T)) =ᶠ[𝓝 (q:ℝ)] Gamma β μ := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (q:ℝ)∈Ioo (l:ℝ) (u:ℝ) from hq)] with r hr
    have hr' : r∈Icc (0:ℝ) 1 := ⟨l.property.1.trans hr.1.le,hr.2.le.trans u.property.2⟩
    let v := kernelLevel r
    have hv : (v:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
    have hvJ : v∈Ioo l u := by change (l:ℝ)<v ∧ (v:ℝ)<u; rwa [hv]
    have hvT : retimeWindow q r T=retimeWindow q v T := by rw [hv]
    let U := retimeWindow q v T
    have hl : U.labels=T.labels := CompactTree.retime_labels _ _
    have hU := retimeWindow_ordered l q u hq T ho hTw v hvJ
    have hV : U.sharedLevel o p=v := by
      rw [show U.sharedLevel o p=Function.update id q v (T.sharedLevel o p) from retimeWindow_sharedLevel q v hq1 o p T,
        hLevel,Function.update_self]
    have he := maskedScalarTree_pair_gamma β hβ μ U hU (hl.symm ▸ hd) hop
      (hl.symm ▸ hoT) (hl.symm ▸ hpT) (fun h => hSep ((retimeWindow_shareLeaf q v o p T).mp h))
    change m C (retimeWindow q r T) = Gamma β μ r
    rw [hvT]
    change scalarSelected β μ (fun z => A z || keepPair x y z) U = Gamma β μ r
    rw [scalarSelected_or_fresh β μ A U x y (hl.symm ▸ hx) (hl.symm ▸ hy)]
    change maskedScalarTree β μ 0 (keepPair o p) U 0 = Gamma β μ r
    rw [he,hV,hv]
  have hEq' : β^2/2*G (m C) = GammaPrime β μ q := hDeriv.unique
    ((hasDerivAt_Gamma_GammaPrime β hβ μ ⟨hq0,hq1⟩).congr_of_eventuallyEq hEq)
  have hCov : G (scalarCovariance β μ A B) = G (m C)-G (fun U => m A U*m B U) := by
    let f := m C
    let g (U : CompactTree X) := m A U*m B U
    have hf := (admissible_maskedScalarTree β μ 0 C 0).scalar_retained q x y
    have hg := ((admissible_maskedScalarTree β μ 0 A 0).scalar_mul
      (admissible_maskedScalarTree β μ 0 B 0)).scalar_retained q x y
    obtain ⟨M,hM,hMf⟩ := hf.bdd
    obtain ⟨N,_,hNg⟩ := hg.bdd
    have he (U : CompactTree X) :
        retainedSplitTest q x y (scalarCovariance β μ A B) U =
          retainedSplitTest q x y f U-retainedSplitTest q x y g U := by
      unfold retainedSplitTest
      split_ifs
      · rfl
      · rw [sub_zero]
    unfold G
    rw [funext he]
    exact T.run_static_sub w (nativeScalarWeights_bounded μ s hs) hM
      (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s)
      a [x,y] _ _ hf.scalar_treeMeasurable hg.scalar_treeMeasurable hMf hNg
  have hBz : G (m B) = 0 := by
    have hd := hasDerivAt_scalarWindowTree_of_noAtom β hβ μ s hs hμ B 0 a l q u bot_le hq
      T (Deletion.from_strict ho) ho hTw x y hxy hx hy hB₁ hB₂ 0 (t := (q:ℝ)) hq
      (by simpa only [kernelLevel_coe] using hNoAtom)
    simp only [kernelLevel_coe,retimeWindow_self] at hd
    have hh (r : ℝ) : m B (retimeWindow q r T)=1 := by
      have hf := scalarSelected_or_fresh β μ (fun _ => false) (retimeWindow q r T) x y
        (by simpa only [retimeWindow,CompactTree.retime_labels] using hx)
        (by simpa only [retimeWindow,CompactTree.retime_labels] using hy)
      simpa only [m,B,Bool.false_or,scalarSelected,maskedScalarTree_empty] using hf
    have he := hd.unique ((hasDerivAt_const (q:ℝ) (1:ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hh))
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  have hProd : G (fun U => m A U*m B U) = 0 := by
    have hF : G (fun U => m A U*m B U) = m A T*G (m B) := by
      unfold G
      rw [← CompactTree.run_mulConst]
      apply T.run_congr_ignoredTrim w a [x,y] ho (fun z => A z = true)
      · intro z hz hz'
        have hzT : z∈T.labels := by
          rcases Finset.mem_insert.mp ((keepPair_iff o p z).mp hz') with h|h
          · exact h.symm ▸ hoT
          · exact (Finset.mem_singleton.mp h).symm ▸ hpT
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl
        · exact hx hzT
        · exact hy hzT
      · intro U hU htrim
        have h := maskedScalarTree_trim β hβ μ A 0 U (Deletion.from_strict hU) 0
        rw [htrim,← maskedScalarTree_trim β hβ μ A 0 T (Deletion.from_strict ho)] at h
        have he : m A U=m A T := h
        unfold retainedSplitTest
        split_ifs
        · dsimp only
          rw [he]
        · rw [mul_zero]
    rw [hF,hBz,mul_zero]
  change G (scalarCovariance β μ A B) = _
  rw [hCov,hProd,sub_zero,eq_div_iff (pow_ne_zero 2 hβ)]
  linarith only [hEq']

theorem scalarWindow_retained_gamma_covariance (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s)
    (a l q u : ClockLevel) (hq : q∈Ioo l u)
    (hGap : (nativeScalarWeights μ s).free (Ioo l u) = 0)
    (T : CompactTree X) (ho : T.orderedForks) (hd : T.labels.Nodup)
    (hTw : T.windowForks (Ioo l u)=q ::ₘ 0)
    (o p x y : X) (hop : o≠p) (hoT : o∈T.labels) (hpT : p∈T.labels)
    (hSep : ¬T.shareLeaf o p) (hLevel : T.sharedLevel o p=q)
    (hxy : x≠y) (hx : x∉T.labels) (hy : y∉T.labels) :
    T.run (nativeScalarWeights μ s) a [x,y]
      (retainedSplitTest q x y (scalarCovariance β μ (keepPair o p) (keepPair x y))) =
      2*GammaPrime β μ q/β^2 :=
  scalarWindow_retained_gamma_covariance_of_noAtom β hβ μ s hs hμ a l q u hq
    (measure_mono_null (singleton_subset_iff.mpr hq) hGap) T ho hd hTw o p x y hop hoT hpT hSep
    hLevel hxy hx hy

end
end SKSharp.Scalar
