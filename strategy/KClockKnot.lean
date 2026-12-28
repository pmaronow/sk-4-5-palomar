module
public import KClockPlateau
public import KCompactRunFixedLimit
public import KScalarMovingRun

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

def collapseToKnot (q p : ClockLevel) (r : ClockLevel) : ClockLevel :=
  if r ∈ uIcc q p then p else r

theorem collapseToKnot_self (q p : ClockLevel) : collapseToKnot q p q = p :=
  ite_eq_left (left_mem_uIcc)

theorem collapseToKnot_monotone (q p : ClockLevel) : Monotone (collapseToKnot q p) := by
  intro x y hxy
  unfold collapseToKnot
  split_ifs with hx hy hy
  · exact le_rfl
  · have h : max q p < y := lt_of_not_ge (fun h => hy ⟨hx.1.trans hxy,h⟩)
    exact (le_max_right _ _).trans h.le
  · have h : x < min q p := lt_of_not_ge (fun h => hx ⟨h,hxy.trans hy.2⟩)
    exact h.le.trans (min_le_right _ _)
  · exact hxy

theorem collapseToKnot_eq_outside (l q u p : ClockLevel) (hq : q ∈ Ioo l u) (hp : p ∈ Icc l u)
    (r : ClockLevel) (hr : r ∉ Ioo l u) : collapseToKnot q p r = r := by
  unfold collapseToKnot
  split_ifs with h
  · rcases le_total q p with he|he
    · rw [uIcc_of_le he] at h
      have hu : u ≤ r := le_of_not_gt (fun hu => hr ⟨hq.1.trans_le h.1,hu⟩)
      exact (hp.2.trans hu).antisymm h.2
    · rw [uIcc_of_ge he] at h
      have hl : r ≤ l := le_of_not_gt (fun hl => hr ⟨hl,h.2.trans_lt hq.2⟩)
      exact h.1.antisymm (hl.trans hp.1)
  · rfl

theorem collapseToKnot_preserves_measure (ν : Measure ClockLevel) (l q u p : ClockLevel)
    (hq : q ∈ Ioo l u) (hp : p ∈ Icc l u) (hGap : ν (Ioo l u) = 0) :
    ν.map (collapseToKnot q p) = ν := by
  have hae : ∀ᵐ r ∂ν, r ∉ Ioo l u := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hGap
  have hg : collapseToKnot q p =ᵐ[ν] id :=
    hae.mono (fun r hr => collapseToKnot_eq_outside l q u p hq hp r hr)
  simpa only [Measure.map_id] using Measure.map_congr hg

theorem collapseToKnot_tail_zero (ν : Measure ClockLevel) (a l q u p : ClockLevel)
    (ha : a ≤ l) (hq : q ∈ Ioo l u) (hp : p ∈ Icc l u) (hGap : ν (Ioo l u) = 0) :
    ν (ClockPlateau.tail (collapseToKnot q p) a) = 0 := by
  have ha' : collapseToKnot q p a = a :=
    collapseToKnot_eq_outside l q u p hq hp a (fun h => h.1.not_ge ha)
  apply measure_mono_null _ hGap
  intro r hr
  by_contra h
  have he := collapseToKnot_eq_outside l q u p hq hp r h
  exact hr.1.ne ((show collapseToKnot q p r = collapseToKnot q p a from hr.2).trans ha' |>.symm.trans he)

mutual
  theorem CompactTree.retime_congr_forkNodes (g h : ClockLevel → ClockLevel) (T : CompactTree X)
      (he : ∀ r ∈ T.forkNodes, g r = h r) :
      T.retimeClocks g = T.retimeClocks h := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [CompactTree.forkNodes] at he
      simp only [CompactTree.retimeClocks,he q (Finset.mem_insert_self ..),
        CompactForest.retime_congr_forkNodes g h cs (fun r hr => he r (Finset.mem_insert_of_mem hr))]
  termination_by structural T

  theorem CompactForest.retime_congr_forkNodes (g h : ClockLevel → ClockLevel) (cs : CompactForest X)
      (he : ∀ r ∈ CompactTree.forestForkNodes cs, g r = h r) :
      cs.retimeClocks g = cs.retimeClocks h := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactTree.forestForkNodes,Finset.mem_union] at he
      simp only [CompactForest.retimeClocks,
        CompactTree.retime_congr_forkNodes g h T (fun r hr => he r (.inl hr)),
        CompactForest.retime_congr_forkNodes g h ts (fun r hr => he r (.inr hr))]
  termination_by structural cs
end

theorem CompactTree.retimeWindow_eq_collapseToKnot (l q u p : ClockLevel)
    (hq : q ∈ Ioo l u) (hp : p ∈ Icc l u) (T : CompactTree X)
    (hT : T.windowForks (Ioo l u) = q ::ₘ 0) :
    SKSharp.Scalar.retimeWindow q p T = T.retimeClocks (collapseToKnot q p) := by
  have hp' : SKSharp.Scalar.kernelLevel (p:ℝ) = p := projIcc_of_mem zero_le_one p.property
  unfold SKSharp.Scalar.retimeWindow
  rw [hp']
  apply T.retime_congr_forkNodes
  intro r hr
  by_cases he : r = q
  · subst r
    rw [Function.update_self,collapseToKnot_self]
  · have hOut : r ∉ Ioo l u := by
      intro hr'
      have hM := (CompactTree.mem_windowForks (Ioo l u) r T).mpr ⟨hr',hr⟩
      rw [hT] at hM
      exact he (by simpa only [Multiset.mem_cons,Multiset.notMem_zero,or_false] using hM)
    rw [Function.update_of_ne he,id_eq,collapseToKnot_eq_outside l q u p hq hp r hOut]

set_option maxHeartbeats 1400000 in

theorem CompactTree.tendsto_window_run_at_knot (ν : Measure ClockLevel) [IsFiniteMeasure ν] (s : ℝ)
    (a l q u p : ClockLevel) (ha : a ≤ l) (hq : q ∈ Ioo l u) (hp : p ∈ Icc l u)
    (hGap : ν (Ioo l u) = 0) (xs : List X) (T V : CompactTree X)
    (hTo : T.orderedForks) (hTa : Sites.Before a T) (hTq : T.windowForks (Ioo l u) = q ::ₘ 0)
    (hV : Rearranged (SKSharp.Scalar.retimeWindow q p T) V)
    (hVo : V.orderedForks) (hVa : Sites.Before a V)
    (H : ℝ → CompactTree X → ℝ) (hM : TreeTestMeasurable H)
    (hB : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r U, U.size ≤ k → ‖H r U‖ ≤ C)
    (hP : Deletion.Ready (H p))
    (hCont : ∀ U, Tendsto (fun r => H r (SKSharp.Scalar.retimeWindow q r U))
      (𝓝[Ioo (l:ℝ) (u:ℝ)] (p:ℝ)) (𝓝 (H p (SKSharp.Scalar.retimeWindow q p U)))) :
    Tendsto (fun r => (SKSharp.Scalar.retimeWindow q r T).run (.ofFree s ν) a xs (H r))
      (𝓝[Ioo (l:ℝ) (u:ℝ)] (p:ℝ)) (𝓝 (V.run (.ofFree s ν) a xs (H p))) := by
  let w := CompactWeights.ofFree s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let M := T.size+2*xs.length
  let F (r : ℝ) (U : CompactTree X) := H r (SKSharp.Scalar.retimeWindow q r U)
  let G (r : ℝ) (U : CompactTree X) := if U.size ≤ M then F r U else 0
  have hFm : TreeTestMeasurable F := hM.retime_family _ (SKSharp.Scalar.measurable_windowClock q)
  have hGm : TreeTestMeasurable G := by
    intro S
    by_cases he : S.size ≤ M
    · simpa only [G,CompactShape.size_realize,he,ite_true] using hFm S
    · simp only [G,CompactShape.size_realize,he,ite_false]
      exact measurable_const
  obtain ⟨C,hC,hCb⟩ := hB M
  have hGb (r : ℝ) (U : CompactTree X) : ‖G r U‖ ≤ C := by
    unfold G
    split_ifs with he
    · apply hCb
      rw [SKSharp.Scalar.retimeWindow,CompactTree.retimeClocks_size]
      exact he
    · simpa only [norm_zero] using hC
  have hGL (U : CompactTree X) :
      Tendsto (fun r => G r U) (𝓝[Ioo (l:ℝ) (u:ℝ)] (p:ℝ)) (𝓝 (G p U)) := by
    by_cases he : U.size ≤ M
    · simpa only [G,he,ite_true,F] using hCont U
    · simpa only [G,he,ite_false] using tendsto_const_nhds
  have hCut (r : ℝ) : T.run w a xs (G r) = T.run w a xs (F r) :=
    T.run_congr_on_size w a xs _ _ (fun U hU => ite_eq_left hU)
  have ht : Tendsto (fun r => T.run w a xs (F r))
      (𝓝[Ioo (l:ℝ) (u:ℝ)] (p:ℝ)) (𝓝 (T.run w a xs (F p))) := by
    simpa only [hCut] using T.run_fixed_tendsto w (CompactWeights.ofFree_bounded s ν) hC
      (CompactWeights.ofFree_left_measurable s ν) (CompactWeights.ofFree_right_measurable s ν)
      G (G p) hGm hGb hGL a xs
  have hval : T.run w a xs (F p) = V.run w a xs (H p) := by
    let g := collapseToKnot q p
    have hVa' : g a = a := collapseToKnot_eq_outside l q u p hq hp a (fun h => h.1.not_ge ha)
    have hW : Rearranged (T.retimeClocks g) V := T.retimeWindow_eq_collapseToKnot l q u p hq hp hTq ▸ hV
    calc
      _ = T.run w a xs (fun U => H p (U.retimeClocks g)) :=
        T.run_congr_window w (Ioo l u) hGap a xs _ _ (fun U hU => congrArg (H p)
          (U.retimeWindow_eq_collapseToKnot l q u p hq hp (hU.trans hTq)))
      _ = _ := by
        have he := ClockPlateau.run_strict ν s g (collapseToKnot_monotone q p) a xs T V hTo hTa
          (collapseToKnot_tail_zero ν a l q u p ha hq hp hGap) hW hVo (hVa'.symm ▸ hVa) (H p) hP
        simpa only [hVa',g,collapseToKnot_preserves_measure ν l q u p hq hp hGap] using he
  rw [hval] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨l.property.1.trans hr.1.le,hr.2.le.trans u.property.2⟩
  have hpr : (SKSharp.Scalar.kernelLevel r : ℝ) = r :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
  have hqr : SKSharp.Scalar.kernelLevel r ∈ Ioo l u := by
    change (l:ℝ) < (SKSharp.Scalar.kernelLevel r:ℝ) ∧ (SKSharp.Scalar.kernelLevel r:ℝ) < (u:ℝ)
    rwa [hpr]
  have hsub : uIcc q (SKSharp.Scalar.kernelLevel r) ⊆ Ioo l u := by
    intro z hz
    exact ⟨(lt_min hq.1 hqr.1).trans_le hz.1,hz.2.trans_lt (max_lt hq.2 hqr.2)⟩
  have he := (RetimesSignedWeights.ofFree_update s ν q (SKSharp.Scalar.kernelLevel r)
    (measure_mono_null hsub hGap)).run a xs T (H r)
  simpa only [Function.update_of_ne (ne_of_lt (ha.trans_lt hq.1)),id_eq,F,w,SKSharp.Scalar.retimeWindow] using he

end
end SKSharp.Heat
