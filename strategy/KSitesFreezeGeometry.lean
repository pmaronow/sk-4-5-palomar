module
public import KSitesMovingGeometry
public import HeatFarGeometry

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree
variable {X : Type}

mutual
  theorem CompactTree.trimKeep_all_reduced (P : X → Prop) (T : CompactTree X)
      (hR : T.Reduced) (hP : ∀ x∈T.labels,P x) : T.trimKeep P = some T := by
    cases T with
    | leaf A =>
      have he : A.filter P = A := by
        rw [show A.filter P=A.filter (fun _ => True) from Multiset.filter_congr (fun x hx => ⟨fun _ => trivial,fun _ => hP x hx⟩)]
        exact Multiset.filter_true _
      change (if A.filter P=0 then none else some (CompactTree.leaf (A.filter P))) = _
      rw [he,ite_eq_right hR]
    | fork q cs =>
      rw [Deletion.trim_fork,CompactForest.trimKeep_all_reduced P cs hR.2 hP]
      cases cs with
      | nil => have h := hR.1; simp [CompactForest.length] at h
      | cons U us =>
        cases us with
        | nil => have h := hR.1; simp [CompactForest.length] at h
        | cons V vs => rfl
  termination_by structural T

  theorem CompactForest.trimKeep_all_reduced (P : X → Prop) (cs : CompactForest X)
      (hR : CompactTree.ReducedForest cs) (hP : ∀ x∈forestLabels cs,P x) : cs.trimKeep P = cs := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      rw [CompactForest.trimKeep,
        CompactTree.trimKeep_all_reduced P T hR.1 (fun x hx => hP x (mem_add.mpr (.inl hx))),
        CompactForest.trimKeep_all_reduced P ts hR.2 (fun x hx => hP x (mem_add.mpr (.inr hx)))]
  termination_by structural cs
end

set_option maxHeartbeats 1300000 in

theorem CompactTree.moving_clock_absent_of_offdiag (J : Set ClockLevel) (q : ClockLevel)
    (hq : q∈J) (hq1 : q<1)
    (T₀ T V : CompactTree X) (ho : T.orderedForks) (hn : T.labels.Nodup)
    (hw : T.windowForks J=q ::ₘ 0)
    (old keep : X → Prop)
    (hoTrim : T.trimKeep old=some T₀) (hTrim : T.trimKeep keep=some V)
    {a b x y : X} (ha : a∈T.labels) (hb : b∈T.labels) (haOld : old a) (hbOld : old b)
    (hab : T₀.sharedLevel a b=q)
    (hPast : ∀ z, keep z → old z → T₀.sharedLevel a z<q)
    (hRest : ∀ z, keep z → old z ∨ z=x ∨ z=y)
    (hOff : ¬(¬T.shareLeaf x y ∧ T.sharedLevel x y=q)) :
    q∉V.forkNodes := by
  obtain ⟨S,cs,hT,hS,_⟩ := T.windowFork_unique_spine J q hw
  let B := CompactTree.fork q cs
  have hEx : S.excludesClock q := S.excludesClock_of_avoidsWindow J q hq hS
  have hAB := T.trim_pair_geometry old T₀ ho haOld hbOld
    (count_eq_one_of_mem hn ha) (count_eq_one_of_mem hn hb) hoTrim
  have hSplit : T.sharedLevel a b=q := hAB.2.trans hab
  have haB : a∈B.labels := (S.mem_of_sharedLevel_excluded B q hq1 hEx a b
    (hT ▸ ha) (hT ▸ hb) (hT ▸ hSplit)).1
  have hBo := S.strict_plug_split B (hT ▸ ho)
  have hW := Deletion.from_strict hBo
  have hBA : B.forksAtLeast q := B.forksAtLeast_of_ordered (show Deletion.Ordered q B from ⟨le_rfl,hW.2⟩)
  have hNoOld (z : X) (hzT : z∈T.labels) (hz : z∈B.labels) (hzK : keep z) (hzO : old z) : False := by
    have hOutside := S.omitsOutside_of_plug_nodup B (hT ▸ hn) hz
    have hzLev : q≤T.sharedLevel a z := by
      rw [hT,S.sharedLevel_plug B a z haB hz hOutside]
      exact B.sharedLevel_ge_of_forksAtLeast a z q hBA
    have hOldLev := (T.trim_pair_geometry old T₀ ho haOld hzO (count_eq_one_of_mem hn ha)
      (count_eq_one_of_mem hn hzT) hoTrim).2
    exact (hPast z hzK hzO).not_ge (hOldLev ▸ hzLev)
  intro hVq
  have hv := CompactTree.trimKeep_facts keep 0 T ho V hTrim
  have hvN : V.labels.Nodup := hv.labels.symm ▸ hn.filter _
  obtain ⟨z,t,hzt,hzV,htV,hSep,hLev⟩ := V.fork_realized_by_pair hv.reduced hvN q hVq
  have hzf : z∈T.labels ∧ keep z := mem_filter.mp (hv.labels ▸ hzV)
  have htf : t∈T.labels ∧ keep t := mem_filter.mp (hv.labels ▸ htV)
  have hUV := T.trim_pair_geometry keep V ho hzf.2 htf.2 (count_eq_one_of_mem hn hzf.1)
    (count_eq_one_of_mem hn htf.1) hTrim
  have hztq : T.sharedLevel z t=q := hUV.2.trans hLev
  have hSepT : ¬T.shareLeaf z t := fun h => hSep (hUV.1.mp h)
  have hzBhtB := S.mem_of_sharedLevel_excluded B q hq1 hEx z t (hT ▸ hzf.1) (hT ▸ htf.1) (hT ▸ hztq)
  have hz := (hRest z hzf.2).resolve_left (hNoOld z hzf.1 hzBhtB.1 hzf.2)
  have ht := (hRest t htf.2).resolve_left (hNoOld t htf.1 hzBhtB.2 htf.2)
  rcases hz with hz|hz <;> rcases ht with ht|ht
  · exact hzt (hz.trans ht.symm)
  · rw [hz,ht] at hSepT hztq
    exact hOff ⟨hSepT,hztq⟩
  · rw [hz,ht] at hSepT hztq
    exact hOff ⟨fun h => hSepT ((T.shareLeaf_comm x y).mp h),(T.sharedLevel_comm x y).trans hztq⟩
  · exact hzt (hz.trans ht.symm)

end
end SKSharp.Heat
