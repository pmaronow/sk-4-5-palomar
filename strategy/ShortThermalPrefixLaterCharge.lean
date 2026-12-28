module
public import WeakClock
public import ShortThermalPrefixGeometry
public import ShortThermalOppositeArm

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def prefixLaterChargeDifference (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) : ℝ :=
  let U := activeArm p T
  if U.shareLeaf 4 5 then 0 else
    (sixNameScalarCovariance D h U 0 1 4 5-sixNameScalarCovariance D h U 3 1 4 5) *
      prefixPhysicalNamedResponse D ht p (U.sharedLevel 4 5) H U

theorem prefixLaterCharge_from_exchange (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) (hn : (activeArm p T).labels.Nodup) :
    prefixSixNameThermalCharge D h ht p H (activeArm p T) +
      prefixSixNameThermalCharge D h ht p H (indexedFork p (Function.update originalArm 3 (T.rename activeExchange))) =
        prefixLaterChargeDifference D h ht p H T := by
  let U := activeArm p T
  let R := U.rename activeExchange
  have hRen : R.labels.Nodup := (CompactTree.rename_labels _ _).symm ▸ Multiset.Nodup.map activeExchange.injective hn
  have he := prefixSixNameThermalCharge_rearranged D h ht p H (activeExchange_rightArm p T) hRen
  change prefixSixNameThermalCharge D h ht p H R =
    prefixSixNameThermalCharge D h ht p H (indexedFork p (Function.update originalArm 3 (T.rename activeExchange))) at he
  rw [← he]
  have hShare := CompactTree.shareLeaf_rename activeExchange activeExchange.injective U 4 5
  have hsplit := CompactTree.sharedLevel_rename activeExchange activeExchange.injective U 4 5
  have hCov := sixNameScalarCovariance_renamed D h U activeExchange hn 3 1 4 5
  change R.shareLeaf 4 5 ↔ U.shareLeaf 4 5 at hShare
  change R.sharedLevel 4 5 = U.sharedLevel 4 5 at hsplit
  change sixNameScalarCovariance D h R 0 1 4 5 = sixNameScalarCovariance D h U 3 1 4 5 at hCov
  change prefixSixNameThermalCharge D h ht p H U + prefixSixNameThermalCharge D h ht p H R = _
  simp only [prefixSixNameThermalCharge,prefixLaterChargeDifference,hShare,hsplit,hCov]
  have hP : prefixPhysicalNamedResponse D ht p (U.sharedLevel 4 5) H R =
      -prefixPhysicalNamedResponse D ht p (U.sharedLevel 4 5) H U :=
    prefixPhysicalNamedResponse_activeExchange D ht p _ H U hn
  rw [hP]
  split_ifs <;> ring

theorem prefixLaterCharge_endExchange (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) (hn : (activeArm p T).labels.Nodup) :
    prefixLaterChargeDifference D h ht p H (T.rename endExchange) = prefixLaterChargeDifference D h ht p H T := by
  let U := activeArm p T
  have he : activeArm p (T.rename endExchange) = U.rename endExchange := rfl
  have hShare := CompactTree.shareLeaf_rename endExchange endExchange.injective U 5 4
  have hsplit := CompactTree.sharedLevel_rename endExchange endExchange.injective U 5 4
  have hCov₁ := sixNameScalarCovariance_renamed D h U endExchange hn 0 1 5 4
  have hCov₂ := sixNameScalarCovariance_renamed D h U endExchange hn 3 1 5 4
  change (U.rename endExchange).shareLeaf 4 5 ↔ U.shareLeaf 5 4 at hShare
  change (U.rename endExchange).sharedLevel 4 5 = U.sharedLevel 5 4 at hsplit
  change sixNameScalarCovariance D h (U.rename endExchange) 0 1 4 5 = sixNameScalarCovariance D h U 0 1 5 4 at hCov₁
  change sixNameScalarCovariance D h (U.rename endExchange) 3 1 4 5 = sixNameScalarCovariance D h U 3 1 5 4 at hCov₂
  simp only [prefixLaterChargeDifference,he,hShare,hsplit,hCov₁,hCov₂,sixNameScalarCovariance_swap_endpoints,
    CompactTree.shareLeaf_comm 5 4 U,CompactTree.sharedLevel_comm 5 4 U,prefixPhysicalNamedResponse_endExchange D ht p _ H U hn]
  rfl

theorem prefixLaterCharge_oldNew (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    {p q : Level} (hpq : p ≤ q) {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H)
    {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    prefixLaterChargeDifference D h ht p (H ∘ standardSKMarkedCompression) (oldThenNew 0 4 5 q) =
      thermalA D (thermalBeta D) p q * prefixOldNew D p q H := by
  let hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone
  simp only [prefixLaterChargeDifference,(activeOldNew_shareLevel p q).1,ite_false,(activeOldNew_shareLevel p q).2,
    prefixPhysical_oldNew_read D ht hpq hH hC hHb,sixNameScalarCovariance,restore_activeOldNew _ hpq,thermalA,
    scalarOldNew_covariance_sub (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s (hφ hpq)]

theorem prefixLaterCharge_parallel (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H)
    {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    prefixLaterChargeDifference D h ht p (H ∘ standardSKMarkedCompression) (laterOnOld 0 4 5 q u) =
      thermalC D (thermalBeta D) p q u * prefixParallel D p q u H := by
  let hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone
  simp only [prefixLaterChargeDifference,(activeParallel_shareLevel p q u).1,ite_false,(activeParallel_shareLevel p q u).2,
    prefixPhysical_parallel_read D ht hpq hqu hH hC hHb,sixNameScalarCovariance,restore_activeParallel _ hpq hqu,thermalC,
    scalarParallel_covariance_sub (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s (hφ hpq) (hφ hqu)]

theorem prefixLaterCharge_twig (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    {p t q : Level} (hpt : p ≤ t) (htq : t ≤ q) {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H)
    {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    prefixLaterChargeDifference D h ht p (H ∘ standardSKMarkedCompression) (laterOnNew 0 4 5 t q) =
      twigScalarWeight D (thermalBeta D) p t q * prefixTwig D p t q H := by
  let hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone
  simp only [prefixLaterChargeDifference,(activeTwig_shareLevel p t q).1,ite_false,(activeTwig_shareLevel p t q).2,
    prefixPhysical_twig_read D ht hpt htq hH hC hHb,sixNameScalarCovariance,restore_activeTwig _ hpt htq,twigScalarWeight,
    scalarTwig_covariance_sub (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s (hφ hpt) (hφ htq)]

theorem prefixLaterCharge_tie (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    {p q : Level} (hpq : p ≤ q) {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H)
    {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    prefixLaterChargeDifference D h ht p (H ∘ standardSKMarkedCompression) (newAtRetainedSplit 0 4 5 q) =
      thermalB D (thermalBeta D) p q * prefixParallel D p q q H := by
  let hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone
  simp only [prefixLaterChargeDifference,(activeTie_shareLevel p q).1,ite_false,(activeTie_shareLevel p q).2,
    prefixPhysical_tie_read D ht hpq hH hC hHb,sixNameScalarCovariance,restore_activeTie _ hpq,thermalB,
    scalarTie_covariance_sub (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s (hφ hpq)]

end
end SKSharp.Thermal
