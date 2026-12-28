module
public import WeakClock
public import ShortThermalPrefixAdmissible
public import ShortThermalPrefixLaterCharge

@[expose] public section

open MeasureTheory Set Multiset SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem clippedPrefixPhysical_eq_forward (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactForest FourNames) (hT : (CompactTree.fork p T).forward p) :
    clippedPrefixPhysical D ht p q H (.fork p T) = prefixPhysicalNamedResponse D ht p q H (.fork p T) := by
  let U := CompactTree.fork p T
  let t := (shapeOf U).1
  let c := (shapeOf U).2
  have hR := Rearranged.restore_realize id p t c
  have hq : clockOrdered p t c := hT
  rw [clip_eq _ _ _ hq,mapClocks_id,realize_shapeOf] at hR
  rw [clippedPrefixPhysical_fork_eq,hR]

theorem prefixFork_forward {X : Type} {p : Level} {T : CompactForest X}
    (hT : (CompactTree.fork p T).orderedForks) : (CompactTree.fork p T).forward p := by
  exact Sites.forward p (.fork p T) ⟨le_rfl,(Deletion.from_strict hT).2⟩

def clippedPrefixLaterDifference (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) : ℝ :=
  let U := activeArm p T
  if U.shareLeaf 4 5 then 0 else
    (sixNameScalarCovariance D h U 0 1 4 5-sixNameScalarCovariance D h U 3 1 4 5) *
      clippedPrefixPhysical D ht p (U.sharedLevel 4 5) H U

theorem clippedPrefixLaterDifference_admissible (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂trialNativeLaw D ht, ‖H z‖ ≤ C) :
    Sites.Admissible (clippedPrefixLaterDifference D h ht p H) := by
  let A := admissible_sub (sixNameScalarCovariance_admissible D h 0 1 4 5)
    (sixNameScalarCovariance_admissible D h 3 1 4 5)
  have E := admissible_activeArm (A.mul (clippedPrefixPhysical_admissible D ht p H hH hC hHb)) p
  rw [show clippedPrefixLaterDifference D h ht p H = (fun T => let U := activeArm p T
    (sixNameScalarCovariance D h U 0 1 4 5-sixNameScalarCovariance D h U 3 1 4 5) *
      (if U.shareLeaf 4 5 then 0 else clippedPrefixPhysical D ht p (U.sharedLevel 4 5) H U)) from funext fun T => by
    unfold clippedPrefixLaterDifference
    dsimp only
    split_ifs
    · exact (mul_zero _).symm
    · rfl]
  exact E

theorem clippedPrefixLaterDifference_eq (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) (hT : (activeArm p T).orderedForks) :
    clippedPrefixLaterDifference D h ht p H T = prefixLaterChargeDifference D h ht p H T := by
  unfold clippedPrefixLaterDifference prefixLaterChargeDifference
  dsimp only
  split_ifs
  · rfl
  · exact congrArg (_ * ·) (clippedPrefixPhysical_eq_forward D ht p _ H _ (prefixFork_forward hT))

theorem clippedPrefixLaterDifference_zero (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) (hT : T.shareLeaf 4 5) :
    clippedPrefixLaterDifference D h ht p H T = 0 := by
  unfold clippedPrefixLaterDifference
  rw [ite_eq_left]
  exact Or.inl hT

def thermalLaterWeighted (D : Trial) (p : Level) (H : Sample D → ℝ) : ℝ :=
  let β := thermalBeta D
  let ν := freeMeasure D
  (-2)*(∫ q in Ioi p, thermalA D β p q*prefixOldNew D p q H ∂ν) +
    2*(∫ q in Ioi p, ∫ u in Ioi q, thermalC D β p q u*prefixParallel D p q u H ∂ν ∂ν) +
    (∫ t in Ioi p, ∫ q in Ioi t, twigScalarWeight D β p t q*prefixTwig D p t q H ∂ν ∂ν) +
    ∫ q in Ioi p, cdf D q*(thermalB D β p q*prefixParallel D p q q H) ∂ν

theorem clippedPrefixLaterDifference_run (D : Trial) (h : WeakClock D)
    (ht : 0 < D.ρ) (νnoAtom : ∀ q, freeMeasure D {q} = 0) (p : Level)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    CompactTree.run (.ofFree D.s (freeMeasure D)) p [4,5] (CompactTree.twig 0)
      (clippedPrefixLaterDifference D h ht p (H ∘ standardSKMarkedCompression)) = thermalLaterWeighted D p H := by
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let K := H ∘ standardSKMarkedCompression
  let f := clippedPrefixLaterDifference D h ht p K
  have hK : Measurable K := (hH.mono (vectorSpinPast_le _ _) le_rfl).comp measurable_standardSKMarkedCompression
  have hKb : ∀ᵐ z ∂trialNativeLaw D ht, ‖K z‖ ≤ C := by
    have hMP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
      ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
    exact hMP.quasiMeasurePreserving.ae hHb
  have hO (q : Level) (hq : q ∈ Ioc p 1) : f (newThenOld 0 4 5 q) = f (oldThenNew 0 4 5 q) := by
    rw [show f (newThenOld 0 4 5 q) = prefixLaterChargeDifference D h ht p K (newThenOld 0 4 5 q)
        from clippedPrefixLaterDifference_eq D h ht p K _ (activeNewOld_ordered hq.1),
      show f (oldThenNew 0 4 5 q) = prefixLaterChargeDifference D h ht p K (oldThenNew 0 4 5 q)
        from clippedPrefixLaterDifference_eq D h ht p K _ (activeOldNew_ordered hq.1)]
    have hn : (activeArm p (oldThenNew 0 4 5 q)).labels.Nodup := by
      simp [activeArm,oldThenNew,CompactTree.branchAt,CompactTree.twig,twoMarks,CompactTree.labels,
        CompactTree.forestLabels,Multiset.nodup_cons]
    exact prefixLaterCharge_endExchange D h ht p K (oldThenNew 0 4 5 q) hn
  have hS (q u : Level) (hpu : p < u) (huq : u < q) : f (earlierOnOld 0 4 5 q u) = f (laterOnOld 0 4 5 u q) := by
    rw [show f (earlierOnOld 0 4 5 q u) = prefixLaterChargeDifference D h ht p K (earlierOnOld 0 4 5 q u)
        from clippedPrefixLaterDifference_eq D h ht p K _ (activeEarlyOnOld_ordered hpu huq),
      show f (laterOnOld 0 4 5 u q) = prefixLaterChargeDifference D h ht p K (laterOnOld 0 4 5 u q)
        from clippedPrefixLaterDifference_eq D h ht p K _ (activeParallel_ordered hpu huq)]
    have hn : (activeArm p (laterOnOld 0 4 5 u q)).labels.Nodup := by
      simp [activeArm,laterOnOld,CompactTree.branchAt,CompactTree.twig,CompactTree.labels,
        CompactTree.forestLabels,Multiset.nodup_cons]
    exact prefixLaterCharge_endExchange D h ht p K (laterOnOld 0 4 5 u q) hn
  rw [twoChoices_oneBranch_grouped_admissible ν D.s p 0 4 5 f (clippedPrefixLaterDifference_admissible D h ht p K hK hC hKb)
    (clippedPrefixLaterDifference_zero D h ht p K) hO hS]
  simp only [Ioc_top_eq_Ioi,thermalLaterWeighted]
  have he₁ : (∫ q in Ioi p, f (oldThenNew 0 4 5 q) ∂ν) =
      ∫ q in Ioi p, thermalA D (thermalBeta D) p q*prefixOldNew D p q H ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    change clippedPrefixLaterDifference D h ht p K (oldThenNew 0 4 5 q) = _
    rw [clippedPrefixLaterDifference_eq D h ht p K _ (activeOldNew_ordered hq)]
    exact prefixLaterCharge_oldNew D h ht hq.le hH hC hHb
  have he₂ : (∫ q in Ioi p, ∫ u in Ioi q, f (laterOnOld 0 4 5 q u) ∂ν ∂ν) =
      ∫ q in Ioi p, ∫ u in Ioi q, thermalC D (thermalBeta D) p q u*prefixParallel D p q u H ∂ν ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq =>
      setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    change clippedPrefixLaterDifference D h ht p K (laterOnOld 0 4 5 q u) = _
    rw [clippedPrefixLaterDifference_eq D h ht p K _ (activeParallel_ordered hq hu)]
    exact prefixLaterCharge_parallel D h ht hq.le hu.le hH hC hHb
  have he₃ : (∫ q in Ioi p, ∫ u in Ioi q, f (laterOnNew 0 4 5 q u) ∂ν ∂ν) =
      ∫ t in Ioi p, ∫ q in Ioi t, twigScalarWeight D (thermalBeta D) p t q*prefixTwig D p t q H ∂ν ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq =>
      setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    change clippedPrefixLaterDifference D h ht p K (laterOnNew 0 4 5 q u) = _
    rw [clippedPrefixLaterDifference_eq D h ht p K _ (activeTwig_ordered hq hu)]
    exact prefixLaterCharge_twig D h ht hq.le hu.le hH hC hHb
  have he₄ : (∫ q in Ioi p, (2*w.right q-w.left q)*f (newAtRetainedSplit 0 4 5 q) ∂ν) =
      ∫ q in Ioi p, cdf D q*(thermalB D (thermalBeta D) p q*prefixParallel D p q q H) ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    change (2*w.right q-w.left q)*clippedPrefixLaterDifference D h ht p K (newAtRetainedSplit 0 4 5 q) = _
    rw [clippedPrefixLaterDifference_eq D h ht p K _ (activeTie_ordered hq),
      prefixLaterCharge_tie D h ht hq.le hH hC hHb,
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
