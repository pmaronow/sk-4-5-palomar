module
public import WeakClock
public import ShortThermalLaterCharge

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Heat
noncomputable section
variable {X : Type}

mutual
  theorem CompactTree.shareLeaf_symm (T : CompactTree X) (x y : X) :
      T.shareLeaf x y ↔ T.shareLeaf y x := by
    cases T with
    | leaf A => exact and_comm
    | fork q ts => exact CompactForest.shareLeafForest_symm ts x y
  theorem CompactForest.shareLeafForest_symm (ts : CompactForest X) (x y : X) :
      CompactTree.shareLeafForest x y ts ↔ CompactTree.shareLeafForest y x ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      exact or_congr (CompactTree.shareLeaf_symm t x y) (CompactForest.shareLeafForest_symm ts x y)
end

mutual
  theorem CompactTree.sharedLevel_symm (T : CompactTree X) (x y : X) :
      T.sharedLevel x y = T.sharedLevel y x := by
    cases T with
    | leaf A => rfl
    | fork q ts => exact CompactForest.sharedLevelForest_symm ts q x y
  theorem CompactForest.sharedLevelForest_symm (ts : CompactForest X) (q : ClockLevel) (x y : X) :
      CompactTree.sharedLevelForest x y q ts = CompactTree.sharedLevelForest y x q ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      unfold CompactTree.sharedLevelForest
      by_cases h : x ∈ t.labels ∧ y ∈ t.labels
      · rw [ite_eq_left h,ite_eq_left ⟨h.2,h.1⟩,CompactTree.sharedLevel_symm t x y]
      · rw [ite_eq_right h,ite_eq_right (fun hh => h ⟨hh.2,hh.1⟩),CompactForest.sharedLevelForest_symm ts q x y]
end

end
end SKSharp.Heat

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)

theorem sixNameScalarCovariance_rearranged {T U : CompactTree FourNames}
    (e : Rearranged T U) (hn : T.labels.Nodup) (a b x y : FourNames) :
    sixNameScalarCovariance D h T a b x y = sixNameScalarCovariance D h U a b x y :=
  scalarThermalCovariance_rearranged (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s
    (e.clock (varianceMap D) 0) (by rwa [CompactTree.restore_labels]) a b x y

theorem sixNameScalarCovariance_renamed (T : CompactTree FourNames) (e : FourNames ≃ FourNames)
    (hn : T.labels.Nodup) (a b x y : FourNames) :
    sixNameScalarCovariance D h (T.rename e) (e a) (e b) (e x) (e y) =
      sixNameScalarCovariance D h T a b x y := by
  unfold sixNameScalarCovariance
  rw [CompactTree.restore_rename]
  exact scalarThermalCovariance_renameTree _ _ _ _ _ e e.injective (by rwa [CompactTree.restore_labels]) a b x y

theorem sixNameThermalCharge_rearranged {T U : CompactTree FourNames}
    (e : Rearranged T U) (hn : T.labels.Nodup) :
    sixNameThermalCharge D h ht T = sixNameThermalCharge D h ht U := by
  unfold sixNameThermalCharge
  rw [e.share 4 5,e.level 4 5 hn,sixNameScalarCovariance_rearranged D h e hn]
  congr 1
  unfold physicalNamedResponse
  rw [e.namedEval_eq _ _ _ hn]

theorem sixNameScalarCovariance_swap_endpoints (T : CompactTree FourNames) (a b x y : FourNames) :
    sixNameScalarCovariance D h T a b y x = sixNameScalarCovariance D h T a b x y := by
  unfold sixNameScalarCovariance scalarThermalCovariance
  have he (r : FourNames) : (r=a ∨ r=b ∨ r=y ∨ r=x) ↔ (r=a ∨ r=b ∨ r=x ∨ r=y) := by
    tauto
  have hc : (fun r : FourNames => decide (r=a ∨ r=b ∨ r=y ∨ r=x)) =
      (fun r : FourNames => decide (r=a ∨ r=b ∨ r=x ∨ r=y)) := funext fun r => decide_eq_decide.mpr (he r)
  rw [hc,show (fun r : FourNames => decide (r=y ∨ r=x)) =
    (fun r : FourNames => decide (r=x ∨ r=y)) from funext fun r => decide_eq_decide.mpr or_comm]

theorem laterChargeDifference_from_active_exchange (p : Level) (T : CompactTree FourNames)
    (hn : (activeArm p T).labels.Nodup) :
    sixNameThermalCharge D h ht (activeArm p T) +
      sixNameThermalCharge D h ht (indexedFork p (Function.update originalArm 3 (T.rename activeExchange))) =
      laterChargeDifference D h ht p T := by
  let U := activeArm p T
  have hRen : (U.rename activeExchange).labels.Nodup := (CompactTree.rename_labels _ _).symm ▸
    Multiset.Nodup.map activeExchange.injective hn
  rw [← sixNameThermalCharge_rearranged D h ht (activeExchange_rightArm p T) hRen]
  have hShare := CompactTree.shareLeaf_rename activeExchange activeExchange.injective U 4 5
  have hsplit := CompactTree.sharedLevel_rename activeExchange activeExchange.injective U 4 5
  have hCov := sixNameScalarCovariance_renamed D h U activeExchange hn 3 1 4 5
  change (U.rename activeExchange).shareLeaf 4 5 ↔ U.shareLeaf 4 5 at hShare
  change (U.rename activeExchange).sharedLevel 4 5 = U.sharedLevel 4 5 at hsplit
  change sixNameScalarCovariance D h (U.rename activeExchange) 0 1 4 5 =
    sixNameScalarCovariance D h U 3 1 4 5 at hCov
  change sixNameThermalCharge D h ht U + sixNameThermalCharge D h ht (U.rename activeExchange) = _
  simp only [sixNameThermalCharge,laterChargeDifference,hShare,hsplit,hCov,physicalNamedResponse_activeExchange D ht _ U hn]
  split_ifs <;> ring

theorem laterChargeDifference_rename_endpoints (p : Level) (T : CompactTree FourNames)
    (hn : (activeArm p T).labels.Nodup) :
    laterChargeDifference D h ht p (T.rename endExchange) = laterChargeDifference D h ht p T := by
  let U := activeArm p T
  have he : activeArm p (T.rename endExchange) = U.rename endExchange := rfl
  have hShare := CompactTree.shareLeaf_rename endExchange endExchange.injective U 5 4
  have hsplit := CompactTree.sharedLevel_rename endExchange endExchange.injective U 5 4
  have hCov₁ := sixNameScalarCovariance_renamed D h U endExchange hn 0 1 5 4
  have hCov₂ := sixNameScalarCovariance_renamed D h U endExchange hn 3 1 5 4
  change (U.rename endExchange).shareLeaf 4 5 ↔ U.shareLeaf 5 4 at hShare
  change (U.rename endExchange).sharedLevel 4 5 = U.sharedLevel 5 4 at hsplit
  change sixNameScalarCovariance D h (U.rename endExchange) 0 1 4 5 =
    sixNameScalarCovariance D h U 0 1 5 4 at hCov₁
  change sixNameScalarCovariance D h (U.rename endExchange) 3 1 4 5 =
    sixNameScalarCovariance D h U 3 1 5 4 at hCov₂
  simp only [laterChargeDifference,he,hShare,hsplit,hCov₁,hCov₂,sixNameScalarCovariance_swap_endpoints,
    physicalNamedResponse_endExchange D ht _ U hn]
  rw [CompactTree.shareLeaf_symm U 5 4, CompactTree.sharedLevel_symm U 5 4]

end
end SKSharp.Thermal
