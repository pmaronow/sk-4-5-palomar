module
public import WeakClock
public import ShortThermalAdmissible
public import ShortThermalOppositeArm

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem clippedPhysicalResponse_restore (D : Trial) (ht : 0 < D.ρ) (T : CompactTree FourNames) :
    clippedPhysicalResponse D ht T =
      if T.shareLeaf 4 5 then 0 else physicalNamedResponse D ht (T.sharedLevel 4 5)
        (Rearranged.restore id 0 T) := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  have he : T = CompactShape.realize t q := (realize_shapeOf T).symm
  rw [he,clippedPhysicalResponse,endpointValue_realize,Rearranged.restore_realize,shareLeaf_realize]
  unfold physicalResponseObservable
  split_ifs
  · simp
  · exact (CompactTree.namedEval_realize _ _ _ _ _ _).symm

theorem clippedPhysicalResponse_rearranged (D : Trial) (ht : 0 < D.ρ)
    {T U : CompactTree FourNames} (e : Rearranged T U) (hn : T.labels.Nodup) :
    clippedPhysicalResponse D ht T = clippedPhysicalResponse D ht U := by
  have he := e.clock id 0
  have hn' : (Rearranged.restore id 0 T).labels.Nodup := by rwa [CompactTree.restore_labels]
  rw [clippedPhysicalResponse_restore,clippedPhysicalResponse_restore,e.share 4 5,e.level 4 5 hn]
  split_ifs
  · rfl
  · exact he.namedEval_eq _ _ _ hn' _

theorem clippedPhysicalResponse_activeExchange (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree FourNames) (hn : T.labels.Nodup) :
    clippedPhysicalResponse D ht (T.rename activeExchange) = -clippedPhysicalResponse D ht T := by
  have hs := CompactTree.shareLeaf_rename activeExchange activeExchange.injective T 4 5
  have hl := CompactTree.sharedLevel_rename activeExchange activeExchange.injective T 4 5
  change (T.rename activeExchange).shareLeaf 4 5 ↔ T.shareLeaf 4 5 at hs
  change (T.rename activeExchange).sharedLevel 4 5 = T.sharedLevel 4 5 at hl
  have hn' : (Rearranged.restore id 0 T).labels.Nodup := by rwa [CompactTree.restore_labels]
  rw [clippedPhysicalResponse_restore,clippedPhysicalResponse_restore,hs,hl,CompactTree.restore_rename]
  split_ifs
  · simp
  · exact physicalNamedResponse_activeExchange D ht _ _ hn'

theorem clippedPhysicalResponse_zero_of_exchange (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree FourNames) (hn : T.labels.Nodup) (h : Rearranged T (T.rename activeExchange)) :
    clippedPhysicalResponse D ht T = 0 := by
  have he := clippedPhysicalResponse_rearranged D ht h hn
  rw [clippedPhysicalResponse_activeExchange D ht T hn] at he
  linarith only [he]

theorem clippedSixNameThermalCharge_rearranged (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    {T U : CompactTree FourNames} (e : Rearranged T U) (hn : T.labels.Nodup) :
    clippedSixNameThermalCharge D h ht T = clippedSixNameThermalCharge D h ht U := by
  unfold clippedSixNameThermalCharge
  rw [sixNameScalarCovariance_rearranged D h e hn,clippedPhysicalResponse_rearranged D ht e hn]

def clippedOtherArmCharge (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (T : CompactTree FourNames) : ℝ :=
  sixNameScalarCovariance D h (activeArm p T) 3 1 4 5 * clippedPhysicalResponse D ht (activeArm p T)

theorem clippedOtherArmCharge_admissible (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) : Sites.Admissible (clippedOtherArmCharge D h ht p) :=
  admissible_activeArm ((sixNameScalarCovariance_admissible D h 3 1 4 5).mul (clippedPhysicalResponse_admissible D ht)) p

theorem clippedOtherArmCharge_eq (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (T : CompactTree FourNames) (hn : (activeArm p T).labels.Nodup) :
    clippedSixNameThermalCharge D h ht (indexedFork p (Function.update originalArm 3 (T.rename activeExchange))) =
      -clippedOtherArmCharge D h ht p T := by
  let U := activeArm p T
  have hRen : (U.rename activeExchange).labels.Nodup := (CompactTree.rename_labels _ _).symm ▸
    Multiset.Nodup.map activeExchange.injective hn
  rw [← clippedSixNameThermalCharge_rearranged D h ht (activeExchange_rightArm p T) hRen,
    clippedSixNameThermalCharge]
  have hCov := sixNameScalarCovariance_renamed D h U activeExchange hn 3 1 4 5
  change sixNameScalarCovariance D h (U.rename activeExchange) 0 1 4 5 =
    sixNameScalarCovariance D h U 3 1 4 5 at hCov
  change sixNameScalarCovariance D h (U.rename activeExchange) 0 1 4 5 *
    clippedPhysicalResponse D ht (U.rename activeExchange) = _
  rw [hCov,clippedPhysicalResponse_activeExchange D ht U hn]
  exact mul_neg _ _

theorem clippedLaterChargeDifference_sub (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (T : CompactTree FourNames) :
    clippedLaterChargeDifference D h ht p T =
      clippedSixNameThermalCharge D h ht (activeArm p T)-clippedOtherArmCharge D h ht p T := by
  dsimp only [clippedLaterChargeDifference,clippedOtherArmCharge,clippedSixNameThermalCharge]
  rw [sub_mul]

end
end SKSharp.Thermal
