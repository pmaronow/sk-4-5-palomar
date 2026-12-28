module
public import KScalarMovingMoments
public import KClockKnot

@[expose] public section

open MeasureTheory Set Paper FRSB SKSharp.Heat Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  theorem CompactTree.ordered_retime_on_forkNodes (g : ClockLevel → ClockLevel)
      (T : CompactTree X) (ho : T.orderedForks)
      (hm : ∀ x ∈ T.forkNodes, ∀ y ∈ T.forkNodes, x<y → g x<g y) :
      (T.retimeClocks g).orderedForks := by
    cases T with
    | leaf => trivial
    | fork p cs =>
      have hp : p ∈ (.fork p cs : CompactTree X).forkNodes := Finset.mem_insert_self ..
      exact CompactForest.ordered_retime_on_forkNodes g p cs ho
        (fun r hr h => hm p hp r (Finset.mem_insert_of_mem hr) h)
        (fun r hr z hz h => hm r (Finset.mem_insert_of_mem hr) z (Finset.mem_insert_of_mem hz) h)
  termination_by structural T

  theorem CompactForest.ordered_retime_on_forkNodes (g : ClockLevel → ClockLevel)
      (p : ClockLevel) (cs : CompactForest X) (ho : CompactTree.orderedForest p cs)
      (h₀ : ∀ r ∈ CompactTree.forestForkNodes cs, p<r → g p<g r)
      (hm : ∀ x ∈ CompactTree.forestForkNodes cs, ∀ y ∈ CompactTree.forestForkNodes cs, x<y → g x<g y) :
      CompactTree.orderedForest (g p) (cs.retimeClocks g) := by
    cases cs with
    | nil => trivial
    | cons T ts =>
      have hT (r : ClockLevel) (hr : r∈T.forkNodes) :
          r ∈ CompactTree.forestForkNodes (.cons T ts) := Finset.mem_union_left _ hr
      have hts (r : ClockLevel) (hr : r∈CompactTree.forestForkNodes ts) :
          r ∈ CompactTree.forestForkNodes (.cons T ts) := Finset.mem_union_right _ hr
      refine ⟨?_,CompactTree.ordered_retime_on_forkNodes g T ho.2.1
        (fun x hx y hy h => hm x (hT x hx) y (hT y hy) h),
        CompactForest.ordered_retime_on_forkNodes g p ts ho.2.2 (fun r hr h => h₀ r (hts r hr) h)
          (fun x hx y hy h => hm x (hts x hx) y (hts y hy) h)⟩
      cases T with
      | leaf => rintro _ _ ⟨⟩
      | fork r ds =>
        rintro _ _ ⟨⟩
        exact h₀ r (hT r (Finset.mem_insert_self ..)) (ho.1 _ _ rfl)
  termination_by structural cs
end

end
end SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem retimeWindow_ordered (l q u : ClockLevel) (hq : q∈Ioo l u)
    (T : CompactTree X) (ho : T.orderedForks) (hQ : T.windowForks (Ioo l u)=q ::ₘ 0)
    (p : ClockLevel) (hp : p∈Ioo l u) :
    (retimeWindow q p T).orderedForks := by
  unfold retimeWindow
  rw [kernelLevel_coe]
  apply CompactTree.ordered_retime_on_forkNodes _ T ho
  have hOut (r : ClockLevel) (hr : r∈T.forkNodes) (hne : r≠q) : r∉Ioo l u := by
    intro hrJ
    have h := (CompactTree.mem_windowForks (Ioo l u) r T).mpr ⟨hrJ,hr⟩
    rw [hQ] at h
    exact hne (by simpa only [Multiset.mem_cons,Multiset.notMem_zero,or_false] using h)
  intro r hr z hz hrz
  by_cases h : r=q
  · subst r
    rw [Function.update_self,Function.update_of_ne hrz.ne',id_eq]
    have hz' : u≤z := le_of_not_gt (fun h => hOut z hz hrz.ne' ⟨hq.1.trans hrz,h⟩)
    exact hp.2.trans_le hz'
  · by_cases h' : z=q
    · subst z
      rw [Function.update_of_ne h,id_eq,Function.update_self]
      have hr' : r≤l := le_of_not_gt (fun hr' => hOut r hr h ⟨hr',hrz.trans hq.2⟩)
      exact hr'.trans_lt hp.1
    · rw [Function.update_of_ne h,id_eq,Function.update_of_ne h',id_eq]
      exact hrz

theorem retimeWindow_sharedLevel (q p : ClockLevel) (hq : q<1) (x y : X) (T : CompactTree X) :
    (retimeWindow q p T).sharedLevel x y = Function.update id q p (T.sharedLevel x y) := by
  rw [retimeWindow,kernelLevel_coe]
  exact CompactTree.retime_sharedLevel _ (Function.update_of_ne hq.ne' _ _) x y T

theorem retimeWindow_shareLeaf (q p : ClockLevel) (x y : X) (T : CompactTree X) :
    (retimeWindow q p T).shareLeaf x y ↔ T.shareLeaf x y :=
  CompactTree.retime_shareLeaf _ x y T

private theorem reduced_pair_leaf_of_share (T : CompactTree X) (hR : T.Reduced)
    {x y : X} (hxy : x≠y) (hT : T.labels = x ::ₘ y ::ₘ 0) (hS : T.shareLeaf x y) :
    T=.leaf (x ::ₘ y ::ₘ 0) := by
  cases T with
  | leaf A => exact congrArg CompactTree.leaf hT
  | fork p cs =>
    have hCard := CompactTree.reducedForest_length_le_card hR.2
    rw [show CompactTree.forestLabels cs=x ::ₘ y ::ₘ 0 from hT,card_cons,card_cons,card_zero] at hCard
    have hh : cs.length=2 := le_antisymm hCard hR.1
    cases cs with
    | nil => simp [CompactForest.length] at hh
    | cons U us =>
      cases us with
      | nil => simp [CompactForest.length] at hh
      | cons V vs =>
        have hv : vs=.nil := by
          cases vs with
          | nil => rfl
          | cons W ws => simp only [CompactForest.length] at hh; omega
        subst vs
        have hUn : 0<U.labels.card := Multiset.card_pos.mpr (CompactTree.reduced_labels_ne_zero hR.2.1)
        have hVn : 0<V.labels.card := Multiset.card_pos.mpr (CompactTree.reduced_labels_ne_zero hR.2.2.1)
        have hc := congrArg Multiset.card hT
        simp only [CompactTree.labels,CompactTree.forestLabels,Multiset.card_add,card_zero,card_cons] at hc
        obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp (show U.labels.card=1 by omega)
        obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp (show V.labels.card=1 by omega)
        rw [CompactTree.reduced_singleton hR.2.1 _ hi,CompactTree.reduced_singleton hR.2.2.1 _ hj] at hS
        simp only [CompactTree.shareLeaf,CompactTree.shareLeafForest,CompactTree.twig,Multiset.mem_cons,
          notMem_zero,or_false] at hS
        rcases hS with h|h <;> exact False.elim (hxy (h.1.trans h.2.symm))

theorem scalarSelected_pair_share (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (T : CompactTree X) (ho : T.orderedForks) (hd : T.labels.Nodup)
    {x y : X} (hxy : x ≠ y) (hs : T.shareLeaf x y) :
    scalarSelected β μ (keepPair x y) T = 1 := by
  let M : Finset X := {x,y}
  have hxyT := shareLeaf_mem_labels x y T hs
  have hm (z : X) (hz : z ∈ M) : z ∈ T.labels := by
    simp only [M,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hxyT.1
    · exact hxyT.2
  obtain ⟨U,hU,hUl,_,hUr,_⟩ := T.trim_selected ho hd M (Finset.insert_nonempty _ _) hm
  have hUx : U.labels=x ::ₘ y ::ₘ 0 := by simp [hUl,M,hxy]
  have hg := T.trim_pair_geometry (fun z => z ∈ M) U ho (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (count_eq_one_of_mem hd hxyT.1) (count_eq_one_of_mem hd hxyT.2) hU
  have hU' := reduced_pair_leaf_of_share U hUr hxy hUx (hg.1.mp hs)
  have hm' : (fun z => keepPair x y z = true) = (fun z => z ∈ M) :=
    funext fun z => propext (keepPair_iff x y z)
  unfold scalarSelected
  rw [maskedScalarTree_trim_some β hβ μ (keepPair x y) 0 T U (Deletion.from_strict ho)
    (by rw [hm']; exact hU) 0,hU',scalarTreeValue_twoMarks]

theorem scalarSelected_pair_frozen (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (l q u p : ClockLevel) (hq : q∈Ioo l u) (hp : p∈Ioo l u)
    (T : CompactTree X) (ho : T.orderedForks) (hd : T.labels.Nodup)
    (hTw : T.windowForks (Ioo l u)=q ::ₘ 0)
    {x y : X} (hxy : x≠y) (hx : x∈T.labels) (hy : y∈T.labels)
    (hGate : ¬(¬T.shareLeaf x y ∧ T.sharedLevel x y=q)) :
    scalarSelected β μ (keepPair x y) (retimeWindow q p T) = scalarSelected β μ (keepPair x y) T := by
  let U := retimeWindow q p T
  have hUo : U.orderedForks := retimeWindow_ordered l q u hq T ho hTw p hp
  have hl : U.labels=T.labels := CompactTree.retime_labels _ _
  have hUd : U.labels.Nodup := hl.symm ▸ hd
  by_cases hS : T.shareLeaf x y
  · rw [scalarSelected_pair_share β hβ μ U hUo hUd hxy ((retimeWindow_shareLeaf q p x y T).mpr hS),
      scalarSelected_pair_share β hβ μ T ho hd hxy hS]
  · have hUshare : ¬U.shareLeaf x y := fun h => hS ((retimeWindow_shareLeaf q p x y T).mp h)
    have hq1 : q<1 := hq.2.trans_le u.property.2
    have hqr : T.sharedLevel x y≠q := fun h => hGate ⟨hS,h⟩
    have he : U.sharedLevel x y=T.sharedLevel x y := by
      rw [show U.sharedLevel x y=Function.update id q p (T.sharedLevel x y) from retimeWindow_sharedLevel q p hq1 x y T,
        Function.update_of_ne hqr,id_eq]
    exact (maskedScalarTree_pair_gamma β hβ μ U hUo hUd hxy (hl.symm ▸ hx) (hl.symm ▸ hy) hUshare).trans
      ((congrArg (fun q : ClockLevel => Gamma β μ q) he).trans (maskedScalarTree_pair_gamma β hβ μ T ho hd hxy hx hy hS).symm)

end
end SKSharp.Scalar
