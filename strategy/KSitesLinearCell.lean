module
public import WeakClock
public import KSitesLinearRows
public import KSitesFreezeGeometry

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames SKSharp.Scalar

variable {O : Type} [Fintype O]
local instance : DecidableEq (Name O) := Classical.decEq _

def siteOriginal : Name O → Prop
  | .inl _ => True
  | .inr _ => False

theorem markedTree_insert_labels (T U : CompactTree (Name O)) {i : ℕ}
    (hT : T.labels = (active ∅).val) (hU : U.labels=(↑(marks (O := O) i) : Multiset (Name O))+T.labels) :
    U.labels=(active {i}).val := by
  rw [hU,hT,← show Cavity.tags (marks (O := O)) {i}=marks i by simp [Cavity.tags,marks],tags_labels]

theorem markedTree_insert_second_labels (T U : CompactTree (Name O)) {i j : ℕ} (hij : i≠j)
    (hT : T.labels=(active {i}).val) (hU : U.labels=(↑(marks (O := O) j) : Multiset (Name O))+T.labels) :
    U.labels=(active {i,j}).val := by
  rw [hU,hT,show ({i,j}:Finset ℕ)=insert j {i} by ext k; simp [or_comm],active_insert,
    Finset.insert_val_of_notMem,Finset.insert_val_of_notMem]
  · change (mark j false ::ₘ mark j true ::ₘ 0) + _ = _; simp only [Multiset.cons_add,zero_add]
  · simp [hij.symm]
  · simp [mark_distinct,hij.symm]

omit [Fintype O] in
theorem clockGate_retime_level_iff (l q u p : ClockLevel) (hq : q∈Ioo l u) (hp : p∈Ioo l u)
    (U : CompactTree (Name O)) (hU : U.windowForks (Ioo l u)=q ::ₘ 0) (i : ℕ) :
    (retimeWindow q p U).sharedLevel (mark i false) (mark i true) = p ↔
      U.sharedLevel (mark i false) (mark i true)=q := by
  rw [retimeWindow_sharedLevel q p (hq.2.trans_le u.property.2)]
  let r := U.sharedLevel (mark i false) (mark i true)
  change Function.update id q p r=p ↔ r=q
  by_cases h : r=q
  · simp [h,Function.update_self]
  · rw [Function.update_of_ne h,id_eq]
    refine ⟨fun he => ?_,fun he => False.elim (h he)⟩
    have hr : r∈Ioo l u := he.symm ▸ hp
    have hR : r∈U.forkNodes := by
      rcases U.sharedLevel_cases (mark i false) (mark i true) with h|h
      · exact False.elim ((hp.2.trans_le u.property.2).ne (he.symm.trans h))
      · exact h
    have hm := (CompactTree.mem_windowForks (Ioo l u) r U).mpr ⟨hr,hR⟩
    rw [hU] at hm
    simpa only [Multiset.mem_cons,Multiset.notMem_zero,or_false] using hm

theorem scalarOffPhysical_measurable (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (r : ℝ) :
    TreeTestMeasurable (fun _ : Unit => scalarOffPhysical D clock ht G i r) := by
  intro T
  let _ : BorelSpace (clocks T) := clockBorel T
  have h := (continuous_sharedLevel (mark i false) (mark i true) T).measurable.comp
    (measurable_snd : Measurable (fun p : Unit×clocks T => p.2))
  exact measurable_const.ite (measurableSet_eq_fun h measurable_const) ((scalarClockResponse_ready D clock ht G i).meas T)

def scalarLinearDerivativeNested (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) (μ : Paper.ParisiMeasure)
    (T : CompactTree (Name O)) (q : ClockLevel) : ℝ :=
  T.run (nativeScalarWeights μ D.s) 0 (marks i) (fun U =>
    scalarOffPhysical D clock ht G i q U * (siteScalarBeta D^2/2*
      U.run (nativeScalarWeights μ D.s) 0 (marks j)
        (retainedSplitTest q (mark j false) (mark j true)
          (scalarThreeConnected (siteScalarBeta D) μ (keepPair (.inl a) (.inl b))
            (keepPair (mark i false) (mark i true)) (keepPair (mark j false) (mark j true))))))

set_option maxHeartbeats 2300000 in
theorem hasDerivAt_scalarLinearOff_nested (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i j : ℕ) (hij : i≠j) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (l q u : ClockLevel) (hq : q∈Ioo l u) (hGap : parisiFreeMeasure μ D.s (Ioo l u)=0)
    (S : Spine (Name O))
    (hS : S.stemBefore q)
    (T : CompactTree (Name O)) (hT : T=S.plug (scalarPairTree (.inl a) (.inl b) q))
    (ho : T.orderedForks) (hR : T.Reduced) (hl : T.labels=(active ∅).val)
    (hTw : T.windowForks (Ioo l u)=q ::ₘ 0) :
    HasDerivAt (fun r => scalarLinearOff D clock ht G a b i μ (retimeWindow q r T) r)
      (scalarLinearDerivativeNested D clock ht G a b i j μ T q) (q:ℝ) := by
  let x : Name O := mark i false
  let y : Name O := mark i true
  let c : Name O := mark j false
  let d : Name O := mark j true
  let A : Name O := .inl a
  let B : Name O := .inl b
  let K₁ := keepPair A B
  let K₂ := keepPair x y
  let R := scalarOffPhysical D clock ht G i
  let J := Ioo l u
  have hNd : T.labels.Nodup := hl.symm ▸ (active ∅).nodup
  have hwatch : ∀ z∈marks (O := O) i, ¬siteOriginal z := by
    intro z hz
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> simp [siteOriginal,mark]
  have hTrim : T.trimKeep siteOriginal=some T := T.trimKeep_all_reduced _ hR (fun z hz => by
    rw [hl] at hz
    cases z with
    | inl z => trivial
    | inr k =>
      have he : mark k.1 k.2∈active (O := O) ∅ := hz
      exact False.elim (Finset.notMem_empty _ ((active_mark ∅ k.1 k.2).mp he)))
  have hLabels : (↑(marks (O := O) i) : Multiset (Name O))+T.labels=(active {i}).val :=
    markedTree_insert_labels T (.leaf ((↑(marks (O := O) i) : Multiset (Name O))+T.labels)) hl rfl
  have hFull (U : CompactTree (Name O)) (hU : T.InsertionSupport J (marks i) U) :
      U.labels=(active {i}).val := hU.2.2.1.trans hLabels
  have hOrdPair : T.sharedLevel A B=q := by
    let P := scalarPairTree A B q
    have hPN : (S.plug P).labels.Nodup := hT ▸ hNd
    have hA : A∈P.labels := by simp [P,scalarPairTree_labels]
    have hB : B∈P.labels := by simp [P,scalarPairTree_labels]
    rw [hT,S.sharedLevel_plug P A B hA hB (S.omitsOutside_of_plug_nodup P hPN hB)]
    simp [P,scalarPairTree,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.labels,
      CompactTree.twig,A,B,hab,Ne.symm hab]
  have hPast (z : Name O) (hz : z∈movingObserved a b i) (hzO : siteOriginal z) :
      T.sharedLevel A z<q := by
    let P := scalarPairTree A B q
    have hzA : z≠A := fun he => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 he
    have hzB : z≠B := (Finset.mem_erase.mp hz).1
    have hzT : z∈T.labels := by
      rw [hl]
      cases z with
      | inl o => exact active_original ∅ o
      | inr zz => exact False.elim hzO
    rw [hT] at hzT ⊢
    exact S.sharedLevel_cross_lt P q hS (hT ▸ hNd)
      (by simp [P,scalarPairTree_labels]) (by simp [P,scalarPairTree_labels,hzA,hzB]) hzT
  have hRest (z : Name O) (hz : z∈movingObserved a b i) : siteOriginal z ∨ z=x ∨ z=y := by
    cases z with
    | inl o => exact .inl trivial
    | inr v =>
      obtain ⟨k,j⟩ := v
      have hm : mark k j∈active (O := O) {i} := movingObserved_subset a b i hz
      have hk : k=i := Finset.mem_singleton.mp ((active_mark {i} k j).mp hm)
      subst k
      cases j
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  have hRfreeze (r : ℝ) (hr : r∈Ioo (l:ℝ) (u:ℝ)) (U : CompactTree (Name O))
      (hU : T.InsertionSupport J (marks i) U) (hTr : U.trimKeep siteOriginal=T.trimKeep siteOriginal) :
      R r (retimeWindow q r U)=R q U := by
    let p := kernelLevel r
    have hr' : r∈Icc (0:ℝ) 1 := ⟨l.property.1.trans hr.1.le,hr.2.le.trans u.property.2⟩
    have hp : (p:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
    have hpJ : p∈Ioo l u := by change (l:ℝ)<p ∧ (p:ℝ)<u; rwa [hp]
    let V := retimeWindow q p U
    have hRV : retimeWindow q r U=V := by change _=retimeWindow q p U; rw [hp]
    have hW : U.windowForks (Ioo l u)=q ::ₘ 0 := hU.2.1.trans hTw
    have hGates := clockGate_retime_level_iff l q u p hq hpJ U hW i
    have hShare : V.shareLeaf x y ↔ U.shareLeaf x y := retimeWindow_shareLeaf q p x y U
    unfold R scalarOffPhysical
    rw [hRV,kernelLevel_coe]
    by_cases he : U.sharedLevel (mark i false) (mark i true)=q
    · rw [ite_eq_left (hGates.mpr he),ite_eq_left he]
    · rw [ite_eq_right (fun he' => he (hGates.mp he')),ite_eq_right he]
      have hUl := hFull U hU
      have huN := hUl.symm ▸ (active {i}).nodup
      have hvL : V.labels=U.labels := CompactTree.retime_labels _ _
      have hProj : ∀ z∈movingObserved a b i,z∈U.labels :=
        fun z hz => hUl.symm ▸ movingObserved_subset a b i hz
      have ha : A∈U.labels := hUl.symm ▸ active_original {i} a
      have hb : B∈U.labels := hUl.symm ▸ active_original {i} b
      have hUo := retimeWindow_ordered l q u hq U hU.1 hW p hpJ
      apply scalarClockResponse_same_trim D clock ht G a b hG i V U hUo hU.1 (hvL.symm ▸ huN) huN
        (fun z hz => hvL.symm ▸ hProj z hz) hProj _ hShare
      cases h : U.trimKeep (fun z => z∈movingObserved a b i) with
      | none => simp only [V,retimeWindow,CompactTree.retime_trim,h,Option.map_none]
      | some W =>
        have hNo := CompactTree.moving_clock_absent_of_offdiag J q hq (hq.2.trans_le u.property.2) T U W hU.1 huN hW
          siteOriginal (fun z => z∈movingObserved a b i) (hTr.trans hTrim) h ha hb trivial trivial hOrdPair
          hPast hRest (fun h => he h.2)
        unfold V retimeWindow
        rw [kernelLevel_coe]
        exact CompactTree.trim_retime_update_of_absent q p _ U W h hNo
  have hBfreeze (r : ℝ) (hr : r∈Ioo (l:ℝ) (u:ℝ)) (U : CompactTree (Name O))
      (hU : T.InsertionSupport J (marks i) U) (_ : U.trimKeep siteOriginal=T.trimKeep siteOriginal)
      (hR : R q U≠0) : scalarSelected (siteScalarBeta D) μ K₂ (retimeWindow q r U) =
        scalarSelected (siteScalarBeta D) μ K₂ U := by
    let p := kernelLevel r
    have hr' : r∈Icc (0:ℝ) 1 := ⟨l.property.1.trans hr.1.le,hr.2.le.trans u.property.2⟩
    have hp : (p:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
    have hpJ : p∈Ioo l u := by change (l:ℝ)<p ∧ (p:ℝ)<u; rwa [hp]
    have hUl := hFull U hU
    have hx : x∈U.labels := hUl.symm ▸ (active_mark {i} i false).mpr (Finset.mem_singleton_self _)
    have hy : y∈U.labels := hUl.symm ▸ (active_mark {i} i true).mpr (Finset.mem_singleton_self _)
    have hOff : ¬(¬U.shareLeaf x y ∧ U.sharedLevel x y=q) := by
      intro h
      apply hR
      simp only [R,scalarOffPhysical,kernelLevel_coe,show U.sharedLevel (mark i false) (mark i true)=q from h.2,ite_true]
    rw [←hp]
    exact scalarSelected_pair_frozen (siteScalarBeta D) (Real.sqrt_pos.mpr clock.2.2.1).ne' μ
      l q u p hq hpJ U hU.1 (hUl.symm ▸ (active {i}).nodup) (hU.2.1.trans hTw) (mark_distinct i) hx hy hOff
  have hFresh (flag : Bool) : mark (O := O) j flag∉(↑(marks (O := O) i) : Multiset (Name O))+T.labels := by
    rw [hLabels]
    exact fun h => hij.symm (Finset.mem_singleton.mp ((active_mark {i} j flag).mp h))
  have hA (z : Bool) : K₁ (mark j z)=false := by simp [K₁,keepPair,A,B,mark]
  have hB (z : Bool) : K₂ (mark j z)=false := by simp [K₂,keepPair,x,y,mark,hij.symm]
  have hβ : siteScalarBeta D≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  obtain ⟨C,hC,hCb⟩ := (clipped_admissible D ht G i).bdd
  have hBound (r : ℝ) (U : CompactTree (Name O)) : ‖R r U‖≤C := by
    unfold R scalarOffPhysical scalarClockResponse
    split_ifs <;> simp only [norm_zero,hC,hCb]
  exact hasDerivAt_movingCovariance_onTrim (siteScalarBeta D) hβ μ D.s
    ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ hμ 0 0 l q u
    (ne_of_lt (bot_le.trans_lt hq.1)) hq hGap T ho hTw (marks i)
    (hLabels.symm ▸ (active {i}).nodup) c d (mark_distinct j) (hFresh false) (hFresh true)
    K₁ K₂ (hA false) (hA true) (hB false) (hB true) siteOriginal hwatch
    R (scalarOffPhysical_measurable D clock ht G i) hC hBound hRfreeze hBfreeze

end
end SKSharp.Heat.Sites
