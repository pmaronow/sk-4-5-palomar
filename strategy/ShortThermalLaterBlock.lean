module
public import WeakClock
public import ShortThermalGroupedAdmissible
public import ShortThermalAdmissible
public import ShortThermalOppositeArm
public import QuantitativeFollowup.SupportingPrintedFreeQuantile

@[expose] public section

open MeasureTheory Set Multiset SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem clippedPhysicalResponse_zero (D : Trial) (ht : 0 < D.ρ) (T : CompactTree FourNames)
    (hShare : T.shareLeaf 4 5) : clippedPhysicalResponse D ht T = 0 := by
  unfold clippedPhysicalResponse endpointValue
  dsimp only
  have hc : coincide (4:FourNames) 5 (shapeOf T).1 :=
    (shareLeaf_realize _ _ _ (shapeOf T).2).mp (by rwa [realize_shapeOf])
  simp only [physicalResponseObservable,hc,ite_true,integral_zero]

theorem clippedLaterChargeDifference_zero (D : Trial) (h : WeakClock D)
    (ht : 0 < D.ρ) (p : Level) (T : CompactTree FourNames) (hT : T.shareLeaf 4 5) :
    clippedLaterChargeDifference D h ht p T = 0 := by
  dsimp only [clippedLaterChargeDifference]
  rw [clippedPhysicalResponse_zero D ht]
  · ring
  · exact Or.inl hT

theorem activeOldNew_ordered {p q : Level} (hpq : p < q) :
    (activeArm p (oldThenNew 0 4 5 q)).orderedForks := by
  simp [activeArm,oldThenNew,CompactTree.branchAt,CompactTree.twig,twoMarks,
    CompactTree.orderedForks,CompactTree.orderedForest,hpq]

theorem activeNewOld_ordered {p q : Level} (hpq : p < q) :
    (activeArm p (newThenOld 0 4 5 q)).orderedForks := by
  simp [activeArm,newThenOld,CompactTree.twig,twoMarks,CompactTree.orderedForks,CompactTree.orderedForest,hpq]

theorem activeParallel_ordered {p q u : Level} (hpq : p < q) (hqu : q < u) :
    (activeArm p (laterOnOld 0 4 5 q u)).orderedForks := by
  simp [activeArm,laterOnOld,CompactTree.branchAt,CompactTree.twig,CompactTree.orderedForks,CompactTree.orderedForest,hpq,hqu]

theorem activeTwig_ordered {p t q : Level} (hpt : p < t) (htq : t < q) :
    (activeArm p (laterOnNew 0 4 5 t q)).orderedForks := by
  simp [activeArm,laterOnNew,CompactTree.branchAt,CompactTree.twig,CompactTree.orderedForks,CompactTree.orderedForest,hpt,htq]

theorem activeEarlyOnOld_ordered {p t q : Level} (hpt : p < t) (htq : t < q) :
    (activeArm p (earlierOnOld 0 4 5 q t)).orderedForks := by
  simp [activeArm,earlierOnOld,CompactTree.branchAt,CompactTree.twig,CompactTree.orderedForks,CompactTree.orderedForest,hpt,htq]

theorem activeTie_ordered {p q : Level} (hpq : p < q) :
    (activeArm p (newAtRetainedSplit 0 4 5 q)).orderedForks := by
  simp [activeArm,newAtRetainedSplit,CompactTree.twig,CompactTree.orderedForks,CompactTree.orderedForest,hpq]

def thermalLaterRaw (D : Trial) (p : Level) : ℝ :=
  let β := thermalBeta D
  let ν := freeMeasure D
  (-2)*(∫ q in Ioi p, thermalA D β p q*laterOldNew D p q ∂ν) +
    2*(∫ q in Ioi p, ∫ u in Ioi q, thermalC D β p q u*laterTwoNew D p q u ∂ν ∂ν) +
    (∫ t in Ioi p, ∫ q in Ioi t, twigScalarWeight D β p t q*laterTwig D p t q ∂ν ∂ν) +
    ∫ q in Ioi p, cdf D q*(thermalB D β p q*centeredCovariance D p q) ∂ν

set_option maxHeartbeats 850000 in
theorem clippedLaterCharge_run (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N)
    (ht : 0 < D.ρ) (νnoAtom : ∀ q, freeMeasure D {q} = 0) (p : Level) :
    CompactTree.run (.ofFree D.s (freeMeasure D)) p [4,5] (CompactTree.twig 0)
      (clippedLaterChargeDifference D h ht p) = thermalLaterRaw D p := by
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let f := clippedLaterChargeDifference D h ht p
  have hO (q : Level) (hq : q ∈ Ioc p 1) : f (newThenOld 0 4 5 q) = f (oldThenNew 0 4 5 q) := by
    rw [show f (newThenOld 0 4 5 q) = laterChargeDifference D h ht p (newThenOld 0 4 5 q)
        from clippedLaterChargeDifference_eq D h ht p _ (activeNewOld_ordered hq.1),
      show f (oldThenNew 0 4 5 q) = laterChargeDifference D h ht p (oldThenNew 0 4 5 q)
        from clippedLaterChargeDifference_eq D h ht p _ (activeOldNew_ordered hq.1)]
    have hn : (activeArm p (oldThenNew 0 4 5 q)).labels.Nodup := by
      simp [activeArm,oldThenNew,CompactTree.branchAt,CompactTree.twig,twoMarks,CompactTree.labels,
        CompactTree.forestLabels,Multiset.nodup_cons]
    exact laterChargeDifference_rename_endpoints D h ht p (oldThenNew 0 4 5 q) hn
  have hS (q u : Level) (hpu : p < u) (huq : u < q) : f (earlierOnOld 0 4 5 q u) = f (laterOnOld 0 4 5 u q) := by
    rw [show f (earlierOnOld 0 4 5 q u) = laterChargeDifference D h ht p (earlierOnOld 0 4 5 q u)
        from clippedLaterChargeDifference_eq D h ht p _ (activeEarlyOnOld_ordered hpu huq),
      show f (laterOnOld 0 4 5 u q) = laterChargeDifference D h ht p (laterOnOld 0 4 5 u q)
        from clippedLaterChargeDifference_eq D h ht p _ (activeParallel_ordered hpu huq)]
    have hn : (activeArm p (laterOnOld 0 4 5 u q)).labels.Nodup := by
      simp [activeArm,laterOnOld,CompactTree.branchAt,CompactTree.twig,CompactTree.labels,
        CompactTree.forestLabels,Multiset.nodup_cons]
    exact laterChargeDifference_rename_endpoints D h ht p (laterOnOld 0 4 5 u q) hn
  rw [twoChoices_oneBranch_grouped_admissible ν D.s p 0 4 5 f (clippedLaterChargeDifference_admissible D h ht p)
    (clippedLaterChargeDifference_zero D h ht p) hO hS]
  simp only [Ioc_top_eq_Ioi,thermalLaterRaw]
  have he₁ : (∫ q in Ioi p, f (oldThenNew 0 4 5 q) ∂ν) =
      ∫ q in Ioi p, thermalA D (thermalBeta D) p q*laterOldNew D p q ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    change clippedLaterChargeDifference D h ht p (oldThenNew 0 4 5 q) = _
    rw [clippedLaterChargeDifference_eq D h ht p _ (activeOldNew_ordered hq)]
    exact laterCharge_oldNew D h ht hq.le
  have he₂ : (∫ q in Ioi p, ∫ u in Ioi q, f (laterOnOld 0 4 5 q u) ∂ν ∂ν) =
      ∫ q in Ioi p, ∫ u in Ioi q, thermalC D (thermalBeta D) p q u*laterTwoNew D p q u ∂ν ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq =>
      setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    change clippedLaterChargeDifference D h ht p (laterOnOld 0 4 5 q u) = _
    rw [clippedLaterChargeDifference_eq D h ht p _ (activeParallel_ordered hq hu)]
    exact laterCharge_parallel D h ht hN hq.le hu.le
  have he₃ : (∫ q in Ioi p, ∫ u in Ioi q, f (laterOnNew 0 4 5 q u) ∂ν ∂ν) =
      ∫ t in Ioi p, ∫ q in Ioi t, twigScalarWeight D (thermalBeta D) p t q*laterTwig D p t q ∂ν ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq =>
      setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    change clippedLaterChargeDifference D h ht p (laterOnNew 0 4 5 q u) = _
    rw [clippedLaterChargeDifference_eq D h ht p _ (activeTwig_ordered hq hu)]
    exact laterCharge_twig D h ht hN hq.le hu.le
  have he₄ : (∫ q in Ioi p, (2*w.right q-w.left q)*f (newAtRetainedSplit 0 4 5 q) ∂ν) =
      ∫ q in Ioi p, cdf D q*(thermalB D (thermalBeta D) p q*centeredCovariance D p q) ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    change (2*w.right q-w.left q)*clippedLaterChargeDifference D h ht p (newAtRetainedSplit 0 4 5 q) = _
    rw [clippedLaterChargeDifference_eq D h ht p _ (activeTie_ordered hq),
      laterCharge_tie D h ht hN hq.le,
      show w.left = w.right from CompactWeights.ofFree_agree D.s ν νnoAtom]
    have he : w.right q = cdf D q := by
      change D.s+(freeMeasure D).real (Iic q) = cdf D q
      have he' : (freeMeasure D).real (Iic q) = cdf D q-D.s :=
        parisiFreeMeasure_real_cdf D.profile.val D.s q
          ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ D.profile.property q.property
      linarith only [he']
    rw [he]
    ring
  rw [he₁,he₂,he₃,he₄]

end
end SKSharp.Thermal
