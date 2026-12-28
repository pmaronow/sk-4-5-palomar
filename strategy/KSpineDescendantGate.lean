module
public import KSpineOutsideSupport
public import KSpineRetainedSupport
public import SpinePair

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree SKSharp.Scalar

variable {X : Type}

def descendantPairTest (t : ClockLevel) (o x y : X) (F : CompactTree X → ℝ) (T : CompactTree X) : ℝ :=
  if t<T.sharedLevel o x ∧ t<T.sharedLevel o y then F T else 0

theorem scalarSpineOrdered_spine_ordered (a : ClockLevel) (S : Spine X) (h : scalarSpineOrdered a S) :
    S.ordered a := by
  induction S generalizing a with
  | hole => trivial
  | fork q L S R ih => exact ⟨h.1,ih q h.2⟩

theorem CompactTree.weak_order_of_before (a : ClockLevel) (T : CompactTree X) (hO : T.orderedForks) (hB : Sites.Before a T) :
    Deletion.Ordered a T := by
  cases T with
  | leaf => trivial
  | fork q cs => exact ⟨(hB _ _ rfl).le,(Deletion.from_strict hO).2⟩

theorem Spine.ordered_of_strict_plug (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (hO : (S.plug T).orderedForks) (hB : Sites.Before a (S.plug T)) : S.ordered a :=
  scalarSpineOrdered_spine_ordered a S
    (S.ordered_plug_split a T ((S.plug T).weak_order_of_before a hO hB)).1

theorem descendantPairTest_eq_zero_left (t a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (o x y : X) (F : CompactTree X → ℝ) (hS : S.ordered a) (hcut : S.cut a=t)
    (hn : (S.plug T).labels.Nodup) (ho : o∈T.labels) (hx : x∉T.labels) (hX : x∈(S.plug T).labels) :
    descendantPairTest t o x y F (S.plug T)=0 := by
  have h := S.sharedLevel_cross_le_cut a T hS hn ho hx hX
  rw [hcut] at h
  simp only [descendantPairTest,h.not_gt,false_and,ite_false]

theorem descendantPairTest_eq_zero_right (t a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (o x y : X) (F : CompactTree X → ℝ) (hS : S.ordered a) (hcut : S.cut a=t)
    (hn : (S.plug T).labels.Nodup) (ho : o∈T.labels) (hy : y∉T.labels) (hY : y∈(S.plug T).labels) :
    descendantPairTest t o x y F (S.plug T)=0 := by
  have h := S.sharedLevel_cross_le_cut a T hS hn ho hy hY
  rw [hcut] at h
  simp only [descendantPairTest,h.not_gt,and_false,ite_false]

theorem descendantPairTest_eq_both (t : ClockLevel) (ht : t<1) (S : Spine X) (T : CompactTree X)
    (o x y : X) (F : CompactTree X → ℝ) (hO : T.orderedForks) (hB : Sites.Before t T)
    (hn : (S.plug T).labels.Nodup) (ho : o∈T.labels) (hx : x∈T.labels) (hy : y∈T.labels) :
    descendantPairTest t o x y F (S.plug T)=F (S.plug T) := by
  have hT := T.forksAfter_of_orderedForest_child t ⟨hB,hO,trivial⟩
  have hX := forksAfter_sharedLevel_gt t ht o x T hT
  have hY := forksAfter_sharedLevel_gt t ht o y T hT
  rw [descendantPairTest,S.sharedLevel_plug T o x ho hx (S.omitsOutside_of_plug_nodup T hn hx),
    S.sharedLevel_plug T o y ho hy (S.omitsOutside_of_plug_nodup T hn hy)]
  exact ite_eq_left ⟨hX,hY⟩

set_option maxHeartbeats 4400000 in
theorem Spine.run_pair_both_inside (w : CompactWeights) (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (o x y : X) (F : CompactTree X → ℝ) (hxy : x≠y) (ho : o∈T.labels)
    (hX : x∉(S.plug T).labels) (hY : y∉(S.plug T).labels) (hn : (S.plug T).labels.Nodup)
    (hO : (S.plug T).orderedForks) (hB : Sites.Before a (S.plug T))
    (hT : Sites.Before (S.cut a) T) (ht : S.cut a<1) :
    (S.plug T).run w a [x,y] (descendantPairTest (S.cut a) o x y F) =
      T.run w (S.cut a) [x,y] (fun V => F (S.plug V)) := by
  let t := S.cut a
  let G := descendantPairTest t o x y F
  let Z := (S.plug T).labels
  have hTx : x∉T.labels := fun h => hX (S.mem_plug T h)
  have hTy : y∉T.labels := fun h => hY (S.mem_plug T h)
  have hTord := S.strict_plug_split T hO
  have hYX : (y ::ₘ x ::ₘ Z).Nodup := by
    exact nodup_cons.mpr ⟨fun h => (mem_cons.mp h).elim (Ne.symm hxy) hY, nodup_cons.mpr ⟨hX,hn⟩⟩
  have hXY : (x ::ₘ y ::ₘ Z).Nodup := by
    exact nodup_cons.mpr ⟨fun h => (mem_cons.mp h).elim hxy hX, nodup_cons.mpr ⟨hY,hn⟩⟩
  have hZero (P : Spine X) (V : CompactTree X) (hPo : (P.plug V).orderedForks)
      (hPb : Sites.Before a (P.plug V)) (hPcut : P.cut a=t) (hNd : (P.plug V).labels.Nodup)
      (hVo : o∈V.labels) (hCase : (x∉V.labels ∧ x∈(P.plug V).labels) ∨ (y∉V.labels ∧ y∈(P.plug V).labels)) :
      G (P.plug V)=0 := by
    have h := P.ordered_of_strict_plug a V hPo hPb
    rcases hCase with hz|hz
    · exact descendantPairTest_eq_zero_left t a P V o x y F h hPcut hNd hVo hz.1 hz.2
    · exact descendantPairTest_eq_zero_right t a P V o x y F h hPcut hNd hVo hz.1 hz.2
  have hFirstOutside :
      S.outside w x a (fun P => (P.plug T).choose w y a G)=0 := by
    rw [←S.outside_zero w x a]
    apply S.outside_congr_support w x a T hO hB
    intro P hP
    rw [P.split w y a T,hP.cut]
    have hInner : T.choose w y t (fun V => G (P.plug V))=0 := by
      rw [←Spine.choose_zero w y t T]
      change T.run w t [y] (fun V => G (P.plug V))=T.run w t [y] (fun _ => 0)
      apply T.run_congr_chronology_labels w t [y] hTord hT
      intro V hVo hVb hVl
      have hBefore : Sites.Before (P.cut a) V := by rwa [hP.cut]
      have hZ : (P.plug V).labels=x ::ₘ y ::ₘ Z := by
        dsimp only [Z]
        rw [P.plug_labels,hP.labels,hVl,S.plug_labels]
        simp only [coe_singleton,Multiset.singleton_add,cons_add,add_cons]
        exact Multiset.cons_swap _ _ _
      apply hZero P V (P.strict_plug_replace T V a hP.ordered hVo hBefore)
        (P.before_plug_replace T V a hP.before hBefore) hP.cut (hZ.symm ▸ hXY)
      · rw [hVl]; exact mem_add.mpr (.inr ho)
      · left
        have hxV : x∉V.labels := by
          rw [hVl,coe_singleton,Multiset.singleton_add,mem_cons]
          exact not_or.mpr ⟨hxy,hTx⟩
        exact ⟨hxV,hZ.symm ▸ mem_cons_self _ _⟩
    have hOuter : P.outside w y a (fun R => G (R.plug T))=0 := by
      rw [←P.outside_zero w y a]
      apply P.outside_congr_support w y a T hP.ordered hP.before
      intro R hR
      have hZ : (R.plug T).labels=y ::ₘ x ::ₘ Z := by
        dsimp only [Z]
        rw [R.plug_labels,hR.labels,hP.labels,S.plug_labels,cons_add,cons_add]
      exact hZero R T hR.ordered hR.before (hR.cut.trans hP.cut) (hZ.symm ▸ hYX) ho
        (.inr ⟨hTy,hZ.symm ▸ mem_cons_self _ _⟩)
    rw [hInner,hOuter,add_zero]
  change (S.plug T).choose w x a (fun U => U.choose w y a G)=_
  rw [S.split w x a T,hFirstOutside,add_zero]
  change T.run w t [x] (fun U => (S.plug U).choose w y a G)=T.run w t [x] (fun U => U.choose w y t (fun V => F (S.plug V)))
  apply T.run_congr_chronology_labels w t [x] hTord hT
  intro U hUo hUb hUl
  have hS_U := S.strict_plug_replace T U a hO hUo hUb
  have hS_B := S.before_plug_replace T U a hB hUb
  rw [S.split w y a U]
  have hOutside : S.outside w y a (fun P => G (P.plug U))=0 := by
    rw [←S.outside_zero w y a]
    apply S.outside_congr_support w y a U hS_U hS_B
    intro P hP
    have hZ : (P.plug U).labels=y ::ₘ x ::ₘ Z := by
      dsimp only [Z]
      rw [P.plug_labels,hP.labels,hUl,S.plug_labels]
      simp only [coe_singleton,Multiset.singleton_add,cons_add,add_cons]
      exact Multiset.cons_swap _ _ _
    have hoU : o∈U.labels := by rw [hUl]; exact mem_add.mpr (.inr ho)
    have hyU : y∉U.labels := by
      rw [hUl,coe_singleton,Multiset.singleton_add,mem_cons]
      exact not_or.mpr ⟨hxy.symm,hTy⟩
    exact hZero P U hP.ordered hP.before hP.cut (hZ.symm ▸ hYX) hoU
      (.inr ⟨hyU,hZ.symm ▸ mem_cons_self _ _⟩)
  rw [hOutside,add_zero]
  change U.run w t [y] (fun V => G (S.plug V))=U.run w t [y] (fun V => F (S.plug V))
  apply U.run_congr_chronology_labels w t [y] hUo hUb
  intro V hVo hVb hVl
  have hlV : V.labels=y ::ₘ x ::ₘ T.labels := by simp only [hVl,hUl,coe_singleton,Multiset.singleton_add]
  have hZ : (S.plug V).labels=y ::ₘ x ::ₘ Z := by
    dsimp only [Z]
    rw [S.plug_labels,hlV,S.plug_labels,add_cons,add_cons]
  apply descendantPairTest_eq_both t ht S V o x y F hVo hVb (hZ.symm ▸ hYX)
  · rw [hlV]; exact mem_cons_of_mem (mem_cons_of_mem ho)
  · rw [hlV]; exact mem_cons_of_mem (mem_cons_self _ _)
  · rw [hlV]; exact mem_cons_self _ _

end
end SKSharp.Heat
