module
public import WeakClock
public import ShortThermalNormalized
public import ShortThermalResponseData

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)

def laterChargeDifference (p : Level) (T : CompactTree FourNames) : ℝ :=
  let U := activeArm p T
  if U.shareLeaf 4 5 then 0 else
    (sixNameScalarCovariance D h U 0 1 4 5-sixNameScalarCovariance D h U 3 1 4 5) *
      physicalNamedResponse D ht (U.sharedLevel 4 5) U

theorem restore_activeOldNew (φ : Level → Level) {p q : Level} (hpq : p ≤ q) :
    Rearranged.restore φ 0 (activeArm p (oldThenNew 0 4 5 q)) =
      activeArm (φ p) (oldThenNew 0 4 5 (φ q)) := by
  simp [activeArm,oldThenNew,twoMarks,CompactTree.branchAt,CompactTree.twig,Rearranged.restore,
    Rearranged.restoreForest,max_eq_right hpq]

theorem restore_activeParallel (φ : Level → Level) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    Rearranged.restore φ 0 (activeArm p (laterOnOld 0 4 5 q u)) =
      activeArm (φ p) (laterOnOld 0 4 5 (φ q) (φ u)) := by
  simp [activeArm,laterOnOld,CompactTree.branchAt,CompactTree.twig,Rearranged.restore,
    Rearranged.restoreForest,max_eq_right hpq,max_eq_right hqu]

theorem restore_activeTwig (φ : Level → Level) {p t q : Level} (hpt : p ≤ t) (htq : t ≤ q) :
    Rearranged.restore φ 0 (activeArm p (laterOnNew 0 4 5 t q)) =
      activeArm (φ p) (laterOnNew 0 4 5 (φ t) (φ q)) := by
  simp [activeArm,laterOnNew,CompactTree.branchAt,CompactTree.twig,Rearranged.restore,
    Rearranged.restoreForest,max_eq_right hpt,max_eq_right htq]

theorem restore_activeTie (φ : Level → Level) {p q : Level} (hpq : p ≤ q) :
    Rearranged.restore φ 0 (activeArm p (newAtRetainedSplit 0 4 5 q)) =
      activeArm (φ p) (newAtRetainedSplit 0 4 5 (φ q)) := by
  simp [activeArm,newAtRetainedSplit,CompactTree.twig,Rearranged.restore,
    Rearranged.restoreForest,max_eq_right hpq]

theorem activeOldNew_shareLevel (p q : Level) : ¬(activeArm p (oldThenNew 0 4 5 q)).shareLeaf 4 5 ∧
    (activeArm p (oldThenNew 0 4 5 q)).sharedLevel 4 5 = q := by
  simp [activeArm,oldThenNew,twoMarks,CompactTree.twig,CompactTree.branchAt,CompactTree.shareLeaf,
    CompactTree.shareLeafForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.labels,CompactTree.forestLabels]

theorem activeParallel_shareLevel (p q u : Level) : ¬(activeArm p (laterOnOld 0 4 5 q u)).shareLeaf 4 5 ∧
    (activeArm p (laterOnOld 0 4 5 q u)).sharedLevel 4 5 = q := by
  simp [activeArm,laterOnOld,CompactTree.twig,CompactTree.branchAt,CompactTree.shareLeaf,
    CompactTree.shareLeafForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.labels,CompactTree.forestLabels]

theorem activeTwig_shareLevel (p t q : Level) : ¬(activeArm p (laterOnNew 0 4 5 t q)).shareLeaf 4 5 ∧
    (activeArm p (laterOnNew 0 4 5 t q)).sharedLevel 4 5 = q := by
  simp [activeArm,laterOnNew,CompactTree.twig,CompactTree.branchAt,CompactTree.shareLeaf,
    CompactTree.shareLeafForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.labels,CompactTree.forestLabels]

theorem activeTie_shareLevel (p q : Level) : ¬(activeArm p (newAtRetainedSplit 0 4 5 q)).shareLeaf 4 5 ∧
    (activeArm p (newAtRetainedSplit 0 4 5 q)).sharedLevel 4 5 = q := by
  simp [activeArm,newAtRetainedSplit,CompactTree.twig,CompactTree.shareLeaf,
    CompactTree.shareLeafForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.labels,CompactTree.forestLabels]

theorem laterCharge_oldNew {p q : Level} (hpq : p ≤ q) :
    laterChargeDifference D h ht p (oldThenNew 0 4 5 q) =
      thermalA D (thermalBeta D) p q * laterOldNew D p q := by
  let hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone
  simp only [laterChargeDifference,(activeOldNew_shareLevel p q).1,ite_false,(activeOldNew_shareLevel p q).2,
    activeArm_oldNew_read D ht hpq,sixNameScalarCovariance,restore_activeOldNew _ hpq,thermalA,
    scalarOldNew_covariance_sub (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s (hφ hpq)]

theorem laterCharge_parallel (hN : 2 ≤ D.N) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    laterChargeDifference D h ht p (laterOnOld 0 4 5 q u) =
      thermalC D (thermalBeta D) p q u * laterTwoNew D p q u := by
  let hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone
  simp only [laterChargeDifference,(activeParallel_shareLevel p q u).1,ite_false,(activeParallel_shareLevel p q u).2,
    activeArm_parallel_read D hN ht hpq hqu,sixNameScalarCovariance,restore_activeParallel _ hpq hqu,thermalC,
    scalarParallel_covariance_sub (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s (hφ hpq) (hφ hqu)]

theorem laterCharge_twig (hN : 2 ≤ D.N) {p t q : Level} (hpt : p ≤ t) (htq : t ≤ q) :
    laterChargeDifference D h ht p (laterOnNew 0 4 5 t q) =
      twigScalarWeight D (thermalBeta D) p t q * laterTwig D p t q := by
  let hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone
  simp only [laterChargeDifference,(activeTwig_shareLevel p t q).1,ite_false,(activeTwig_shareLevel p t q).2,
    activeArm_twig_read D hN ht hpt htq,sixNameScalarCovariance,restore_activeTwig _ hpt htq,twigScalarWeight,
    scalarTwig_covariance_sub (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s (hφ hpt) (hφ htq)]

theorem laterCharge_tie (hN : 2 ≤ D.N) {p q : Level} (hpq : p ≤ q) :
    laterChargeDifference D h ht p (newAtRetainedSplit 0 4 5 q) =
      thermalB D (thermalBeta D) p q * centeredCovariance D p q := by
  let hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone
  simp only [laterChargeDifference,(activeTie_shareLevel p q).1,ite_false,(activeTie_shareLevel p q).2,
    activeArm_tie_read D hN ht hpq,sixNameScalarCovariance,restore_activeTie _ hpq,thermalB,
    scalarTie_covariance_sub (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s (hφ hpq)]

end
end SKSharp.Thermal
