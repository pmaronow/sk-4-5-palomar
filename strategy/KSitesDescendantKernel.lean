module
public import KSpinePairWeight
public import KScalarSpineMask
public import KBinaryOffEntrance

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar Multiset CompactTree

variable {O : Type} [Fintype O]
local instance : DecidableEq (Name O) := Classical.decEq _

def scalarLinearOffDescendants (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (q : ClockLevel) : ℝ :=
  (S.pairChart (.inl a) (.inl b) q).run (nativeScalarWeights μ D.s) 0 (marks i)
    (descendantPairTest (S.cut 0) (.inl a) (mark i false) (mark i true) (fun U =>
      scalarOffPhysical D clock ht G i q U *
        scalarCovariance (siteScalarBeta D) μ (keepPair (.inl a) (.inl b)) (keepPair (mark i false) (mark i true)) U))

set_option maxHeartbeats 2300000 in
theorem scalarLinearOffDescendants_eq_kernel (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i : ℕ) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (hν : ∀ r,parisiFreeMeasure μ D.s {r}=0)
    (S : Spine (Name O)) (q : ClockLevel) (hq : 0<q)
    (hO : (S.pairChart (.inl a) (.inl b) q).orderedForks)
    (hB : Before 0 (S.pairChart (.inl a) (.inl b) q))
    (hR : (S.pairChart (.inl a) (.inl b) q).Reduced)
    (hL : (S.pairChart (.inl a) (.inl b) q).labels=(active ∅).val) :
    let β := siteScalarBeta D
    let ν := parisiFreeMeasure μ D.s
    let t := S.cut 0
    let W := descendantPairWeight D clock ht G i S
    scalarLinearOffDescendants D clock ht G a b i μ S q =
      (∫ z in Set.Ioi t,W z*(-(2/β^2)*covarianceKernel β μ (q,z)) ∂ν) -
        ∫ r in Set.Ioc 0 t,∫ z in Set.Ioi t, W z*conditionalSquareCovariance β μ z q r ∂ν ∂ν := by
  intro β ν t W
  let o : Name O := .inl a
  let p : Name O := .inl b
  let x : Name O := mark i false
  let y : Name O := mark i true
  let P := scalarPairTree o p q
  let T := S.plug P
  let w := nativeScalarWeights μ D.s
  let C := scalarCovariance β μ (keepPair o p) (keepPair x y)
  let F (U : CompactTree (Name O)) := scalarOffPhysical D clock ht G i q U*C U
  have htq : t<q := S.cut_lt_of_strict_plug_fork 0 q _ hO (fun _ => hq)
  have ht1 : t<1 := htq.trans_le q.property.2
  have hTo : T.orderedForks := hO
  have hPo := scalarPairTree_order_before q o p
  have hPb := hPo.2 t htq
  change T.labels=(active ∅).val at hL
  have hNd : T.labels.Nodup := hL.symm ▸ (active ∅).nodup
  have hX : x∉T.labels := by
    rw [hL]
    exact fun he => Finset.notMem_empty _ ((active_mark ∅ i false).mp he)
  have hY : y∉T.labels := by
    rw [hL]
    exact fun he => Finset.notMem_empty _ ((active_mark ∅ i true).mp he)
  have hOP : o∈P.labels := by simp [P,scalarPairTree_labels]
  have hPP : p∈P.labels := by simp [P,scalarPairTree_labels]
  have hSo := (S.ordered_plug_split 0 P (T.weak_order_of_before 0 hO hB)).1
  have hβ : β≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hs : D.s∈Set.Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hOmit₁ : ∀ z∈S.labels,keepPair o p z=false := by
    intro z hz
    have hDis : Disjoint S.labels P.labels := by
      rw [Spine.plug_labels] at hNd
      exact (Multiset.nodup_add.mp hNd).2.2
    have hzo : z≠o := fun he => (Multiset.disjoint_left.mp hDis hz) (he.symm ▸ hOP)
    have hzp : z≠p := fun he => (Multiset.disjoint_left.mp hDis hz) (he.symm ▸ hPP)
    simp [keepPair,hzo,hzp]
  have hOmit₂ : ∀ z∈S.labels,keepPair x y z=false := by
    intro z hz
    have hZT : z∈T.labels := (Spine.plug_labels S P).symm ▸ mem_add.mpr (.inl hz)
    have hzx : z≠x := fun he => hX (he ▸ hZT)
    have hzy : z≠y := fun he => hY (he ▸ hZT)
    simp [keepPair,hzx,hzy]
  have hStep :
      P.run w t [x,y] (fun U => F (S.plug U)) =
        P.run w t [x,y] (offSplitTest q x y ((Set.Ioi t).indicator W) C) := by
    apply P.run_congr_chronology_labels w t [x,y] hPo.1 hPb
    intro U hUo hUb hUL
    have hGlob : (S.plug U).labels=(active {i}).val := by
      apply markedTree_insert_labels T (S.plug U) hL
      rw [Spine.plug_labels,hUL,Spine.plug_labels]
      change S.labels+(↑(marks (O := O) i)+P.labels)=_
      ac_rfl
    have hNx : x∈U.labels := by rw [hUL]; simp [x]
    have hNy : y∈U.labels := by rw [hUL]; simp [y]
    have hOut := S.omitsOutside_of_plug_nodup U (hGlob.symm ▸ (active {i}).nodup) hNy
    have hLev := S.sharedLevel_plug U x y hNx hNy hOut
    have hSep := S.shareLeaf_plug U x y hOut
    have hLcut : U.sharedLevel x y∈Set.Ioi t :=
      forksAfter_sharedLevel_gt t ht1 x y U (U.forksAfter_of_orderedForest_child t ⟨hUb,hUo,trivial⟩)
    have hCov : C (S.plug U)=C U := scalarCovariance_spine_unselected β hβ μ S hSo
      (keepPair o p) (keepPair x y) hOmit₁ hOmit₂ U hUb
    change (if (S.plug U).sharedLevel x y=kernelLevel q then 0 else scalarClockResponse D clock ht G i (S.plug U))*C (S.plug U)=_
    rw [hLev,kernelLevel_coe,hCov]
    unfold offSplitTest
    rw [Set.indicator_of_mem hLcut]
    by_cases hz : U.sharedLevel x y=q
    · simp [hz]
    · by_cases h : U.shareLeaf x y
      · have hBoth : (S.plug U).shareLeaf x y := hSep.mpr h
        simp [hz,h,hBoth,scalarClockResponse,x,y]
      · rw [ite_eq_right hz,ite_eq_left ⟨h,hz⟩]
        rw [scalarClockResponse_on_descendant_pair D clock ht G a b hG i S q T rfl hO hR hL U hUo hUb hUL h]
  obtain ⟨B,hB₀,hWb⟩ := descendantPairWeight_bound D clock ht G i
  have hW : Measurable W := (continuous_descendantPairWeight D clock ht G i S).measurable
  change T.run w 0 [x,y] (descendantPairTest t o x y F)=_
  rw [S.run_pair_both_inside w 0 P o x y F (mark_distinct i) hOP hX hY hNd hTo hB hPb ht1,hStep]
  exact scalarPair_run_offSplit_covariance_from β hβ μ D.s hs hμ hν t q htq o p x y
    (Sum.inl_injective.ne hab) (mark_distinct i) (by simp [x,o,mark]) (by simp [x,p,mark])
    (by simp [y,o,mark]) (by simp [y,p,mark]) W hW hB₀ (hWb S)

end
end SKSharp.Heat.Sites
