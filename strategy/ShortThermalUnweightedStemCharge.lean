module
public import WeakClock
public import ShortThermalFullSplit
public import ShortThermalEarlierBlock
public import ShortThermalPrefixRename
public import SpineArms

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem clippedPhysicalResponse_endExchange (D : Trial) (ht : 0 < D.ρ) (T : CompactTree FourNames)
    (hn : T.labels.Nodup) : clippedPhysicalResponse D ht (T.rename endExchange) = clippedPhysicalResponse D ht T := by
  have hShare := CompactTree.shareLeaf_rename endExchange endExchange.injective T 5 4
  have hLevel := CompactTree.sharedLevel_rename endExchange endExchange.injective T 5 4
  change (T.rename endExchange).shareLeaf 4 5 ↔ T.shareLeaf 5 4 at hShare
  change (T.rename endExchange).sharedLevel 4 5 = T.sharedLevel 5 4 at hLevel
  have hn' : (Rearranged.restore id 0 T).labels.Nodup := by rwa [CompactTree.restore_labels]
  rw [clippedPhysicalResponse_restore,clippedPhysicalResponse_restore,hShare,hLevel,
    CompactTree.shareLeaf_comm 5 4 T,CompactTree.sharedLevel_comm 5 4 T,CompactTree.restore_rename]
  split_ifs
  · rfl
  · exact physicalNamedResponse_endExchange D ht _ _ hn'

theorem guardedThermalCharge_endExchange (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (T : CompactTree FourNames) : guardedThermalCharge D h ht (T.rename endExchange) = guardedThermalCharge D h ht T := by
  unfold guardedThermalCharge
  rw [CompactTree.rename_labels]
  by_cases hn : T.labels.Nodup
  · rw [ite_eq_left (Multiset.Nodup.map endExchange.injective hn),ite_eq_left hn]
    have hc := sixNameScalarCovariance_renamed D h T endExchange hn 0 1 5 4
    change sixNameScalarCovariance D h (T.rename endExchange) 0 1 4 5 = sixNameScalarCovariance D h T 0 1 5 4 at hc
    unfold clippedSixNameThermalCharge
    rw [hc,sixNameScalarCovariance_swap_endpoints,clippedPhysicalResponse_endExchange D ht T hn]
  · have hm : ¬(T.labels.map endExchange).Nodup := fun ho => hn (Multiset.Nodup.of_map endExchange ho)
    rw [ite_eq_right hm,ite_eq_right hn]

theorem stemA_rearranged (p q : Level) (U : Option Level) :
    Rearranged (CompactTree.branchAt p 4 (Spine.attached q 0 5 3 2 1 U)) (earlyGeometry p q U) := by
  unfold earlyGeometry activeArm Spine.attached
  apply Rearranged.branch
  have h : SKSharp.Energy.activeBranch (0:Fin 6) 5 U = armAttachment 0 5 U := by
    cases U with
    | none => exact congrArg CompactTree.leaf (Multiset.cons_swap _ _ _)
    | some u => rfl
  rw [h]
  exact Rearranged.swapArms q (.cons (armAttachment 0 5 U) .nil) (.cons (.twig 2) .nil) .nil (.twig 3) (.twig 1)

theorem stemD_rearranged (p q : Level) (U : Option Level) :
    Rearranged (CompactTree.branchAt p 4 (Spine.attached q 3 5 0 2 1 U)) ((earlyGeometry p q U).rename activeExchange) := by
  simp only [earlyGeometry,CompactTree.rename_branchAt,activeArm,CompactTree.rename,CompactForest.rename,
    CompactTree.rename_twig,Spine.attached]
  apply Rearranged.branch
  have h : SKSharp.Energy.activeBranch (3:Fin 6) 5 U = (armAttachment 0 5 U).rename activeExchange := by
    cases U with
    | none => exact congrArg CompactTree.leaf (Multiset.cons_swap _ _ _)
    | some u => rfl
  rw [h]
  exact Rearranged.swapArms q (.cons ((armAttachment 0 5 U).rename activeExchange) .nil)
    (.cons (.twig 2) .nil) .nil (.twig 0) (.twig 1)

theorem earlierStem_activeSum (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    {p q : Level} (hpq : p ≤ q) (U : Option Level) (hU : ∀ u ∈ U, q ≤ u) :
    guardedThermalCharge D h ht (CompactTree.branchAt p 4 (Spine.attached q 0 5 3 2 1 U)) +
      guardedThermalCharge D h ht (CompactTree.branchAt p 4 (Spine.attached q 3 5 0 2 1 U)) =
        earlierChargeDifference D h ht p q U := by
  let T := earlyGeometry p q U
  let R := T.rename activeExchange
  have hn : T.labels.Nodup := earlyGeometry_nodup p q U
  have hn' : R.labels.Nodup := (CompactTree.rename_labels _ _).symm ▸ Multiset.Nodup.map activeExchange.injective hn
  have ⟨hs,hl⟩ := earlyGeometry_shareLevel p q U
  have hPhys : clippedPhysicalResponse D ht T = physicalNamedResponse D ht p T := by
    rw [clippedPhysicalResponse_restore,ite_eq_right hs,hl]
    change physicalNamedResponse D ht p (Rearranged.restore id 0 (earlyGeometry p q U)) = _
    rw [earlyGeometry_restore id hpq U hU,Option.map_id]
    rfl
  have hCov := sixNameScalarCovariance_renamed D h T activeExchange hn 3 1 4 5
  change sixNameScalarCovariance D h R 0 1 4 5 = sixNameScalarCovariance D h T 3 1 4 5 at hCov
  rw [guardedThermalCharge_stable D h ht (stemA_rearranged p q U),
    guardedThermalCharge_stable D h ht (stemD_rearranged p q U)]
  change guardedThermalCharge D h ht T + guardedThermalCharge D h ht R = _
  unfold guardedThermalCharge clippedSixNameThermalCharge
  rw [ite_eq_left hn,ite_eq_left hn',hCov]
  change sixNameScalarCovariance D h T 0 1 4 5 * clippedPhysicalResponse D ht T +
    sixNameScalarCovariance D h T 3 1 4 5 * clippedPhysicalResponse D ht (T.rename activeExchange) = _
  rw [clippedPhysicalResponse_activeExchange D ht T hn,hPhys]
  unfold earlierChargeDifference
  ring

end
end SKSharp.Thermal
