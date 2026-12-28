module
public import WeakClock
public import ShortThermalOppositeArm
public import ShortThermalStemBalance

@[expose] public section

open MeasureTheory Set Multiset SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def earlyGeometry (p q : Level) (U : Option Level) : CompactTree FourNames :=
  CompactTree.branchAt p 4 (activeArm q (armAttachment 0 5 U))

def earlierChargeDifference (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p q : Level) (U : Option Level) : ℝ :=
  let T := earlyGeometry p q U
  (sixNameScalarCovariance D h T 0 1 4 5-sixNameScalarCovariance D h T 3 1 4 5) *
    physicalNamedResponse D ht p T

theorem earlyGeometry_shareLevel (p q : Level) (U : Option Level) :
    ¬(earlyGeometry p q U).shareLeaf 4 5 ∧ (earlyGeometry p q U).sharedLevel 4 5 = p := by
  cases U <;> simp [earlyGeometry,activeArm,armAttachment,CompactTree.twig,CompactTree.branchAt,
    CompactTree.shareLeaf,CompactTree.shareLeafForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.labels,CompactTree.forestLabels]

theorem earlyGeometry_nodup (p q : Level) (U : Option Level) :
    (earlyGeometry p q U).labels.Nodup := by
  cases U <;> simp [earlyGeometry,activeArm,armAttachment,CompactTree.twig,CompactTree.branchAt,
    CompactTree.labels,CompactTree.forestLabels,Multiset.nodup_cons]

theorem earlyGeometry_restore (φ : Level → Level) {p q : Level} (hpq : p ≤ q)
    (U : Option Level) (hU : ∀ u ∈ U, q ≤ u) :
    Rearranged.restore φ 0 (earlyGeometry p q U) = earlyGeometry (φ p) (φ q) (U.map φ) := by
  cases U with
  | none =>
    simp [earlyGeometry,activeArm,armAttachment,CompactTree.twig,CompactTree.branchAt,
      Rearranged.restore,Rearranged.restoreForest,max_eq_right hpq]
  | some u =>
    have hqu := hU u (by simp)
    simp [earlyGeometry,activeArm,armAttachment,CompactTree.twig,CompactTree.branchAt,
      Rearranged.restore,Rearranged.restoreForest,max_eq_right hpq,max_eq_right hqu]

theorem earlierCharge_old (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p q : Level} (hpq : p ≤ q) :
    earlierChargeDifference D h ht p q none =
      (thermalA D (thermalBeta D) p q-thermalB D (thermalBeta D) p q)*residualCovariance D p q q := by
  let φ := varianceMap D
  let hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone
  let β := thermalBeta D
  let μ := imageProfile D
  dsimp only [earlierChargeDifference,sixNameScalarCovariance]
  rw [earlyGeometry_restore _ hpq none (by simp),Option.map_none]
  have e : Rearranged (earlyGeometry (φ p) (φ q) none) (earlyArmTree false (φ p) (φ q) (φ q)) :=
    activeArm_early_realize (φ p) (φ q) (φ q) false (fun _ => rfl)
  have hn := earlyGeometry_nodup (φ p) (φ q) none
  rw [scalarThermalCovariance_rearranged β (thermalBeta_pos D h) μ D.s e hn,
    scalarThermalCovariance_rearranged β (thermalBeta_pos D h) μ D.s e hn,
    scalarStem_old_covariance_sub β (thermalBeta_pos D h) μ D.s (hφ hpq)]
  have hP := activeArm_early_read D hN ht hpq (le_refl (a := q)) false (fun _ => rfl)
  change (thermalA D β p q-thermalB D β p q)*physicalNamedResponse D ht p (earlyGeometry p q none) = _
  congr 1
  simpa only [earlyGeometry,Bool.false_eq_true,ite_false,sub_zero] using hP

theorem earlierCharge_fresh (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    earlierChargeDifference D h ht p q (some u) =
      thermalE D (thermalBeta D) p q u * (residualCovariance D p q q-residualCovariance D p q u) := by
  let φ := varianceMap D
  let hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone
  let β := thermalBeta D
  let μ := imageProfile D
  dsimp only [earlierChargeDifference,sixNameScalarCovariance]
  have hu : ∀ z ∈ (some u : Option Level), q ≤ z := by
    intro z hz
    have huz : u=z := Option.some.inj hz
    rwa [← huz]
  rw [earlyGeometry_restore _ hpq (some u) hu,Option.map_some]
  have e : Rearranged (earlyGeometry (φ p) (φ q) (some (φ u))) (earlyArmTree true (φ p) (φ q) (φ u)) :=
    activeArm_early_realize (φ p) (φ q) (φ u) true (by simp)
  have hn := earlyGeometry_nodup (φ p) (φ q) (some (φ u))
  rw [scalarThermalCovariance_rearranged β (thermalBeta_pos D h) μ D.s e hn,
    scalarThermalCovariance_rearranged β (thermalBeta_pos D h) μ D.s e hn,
    scalarStem_fresh_covariance_sub β (thermalBeta_pos D h) μ D.s (hφ hpq) (hφ hqu)]
  have hP := activeArm_early_read D hN ht hpq hqu true (by simp)
  change thermalE D β p q u*physicalNamedResponse D ht p (earlyGeometry p q (some u)) = _
  simp only [ite_true] at hP
  rw [earlyGeometry,hP]

theorem earlierSignedArm_read (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p q : Level} (hpq : p ≤ q) :
    -((earlierChargeDifference D h ht p q none) -
      ∫ u in Ioi q, earlierChargeDifference D h ht p q (some u) ∂freeMeasure D) =
      thermalEarlierPair D (thermalBeta D) p q := by
  rw [earlierCharge_old D h hN ht hpq]
  have e : (∫ u in Ioi q, earlierChargeDifference D h ht p q (some u) ∂freeMeasure D) =
      ∫ u in Ioi q, thermalE D (thermalBeta D) p q u*(residualCovariance D p q q-residualCovariance D p q u)
        ∂freeMeasure D := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    exact earlierCharge_fresh D h hN ht hpq hu.le
  rw [e]
  convert earlierResponse_signedStem D hN ht (thermalBeta D) (thermalBeta_pos D h).ne'
    (CompactRow.trialVarianceClock_properties D h).2.1 hpq using 1
  ring

end
end SKSharp.Thermal
