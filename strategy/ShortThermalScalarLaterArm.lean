module
public import ShortThermalScalarOldArm
public import ShortThermalPhysicalGeometry2

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def laterArmNames (twig : Bool) : FourNames ≃ FourNames :=
  if twig then twigContinuationNames else continuationNames

def laterArmTree (twig : Bool) (p q u : Level) : CompactTree FourNames :=
  realize (rename (laterArmNames twig) parallelShape)
    (renameClocks (laterArmNames twig) parallelShape (parallelReadClocks p q u))

theorem parallelShape_nodup_named : (shapeLabels parallelShape).Nodup := by
  simp [parallelShape,leafSpineShape,threeSpineShape,twoSpineShape,leafSideForest,
    shapeLabels,forestShapeLabels,Multiset.nodup_cons]

theorem scalarLaterArm_named_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (twig : Bool) (p q u : Level) (keep : FourNames → Bool) :
    scalarNamedMoment β hβ μ s (laterArmTree twig p q u) keep =
      ∫ σ, tensor (selectedScalarFeature (keep ∘ laterArmNames twig)) parallelShape σ
        ∂spinLaw (scalarRestartSpinModel β hβ) μ s parallelShape (parallelReadClocks p q u) := by
  unfold laterArmTree
  have hc : ∀ x : FourNames, (shapeLabels parallelShape).count x ≤ 1 := by
    intro x
    exact Multiset.nodup_iff_count_le_one.mp parallelShape_nodup_named x
  rw [scalarNamedMoment_rename _ _ _ _ _ _ _ _ (by intro x; convert hc x using 2),
    scalarNamedMoment_eq_tensor _ _ _ _ _ _ parallelShape_nodup_named]

def nativeLaterArmMoment (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (twig : Bool) (p q u : Level) (b : Bool) : ℝ :=
  if twig then nativeTwigMoment β hβ μ s p q u b else nativeParallelMoment β hβ μ s p q u b

theorem scalarLaterArm_joint_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (twig : Bool) (p q u : Level) (b : Bool) :
    scalarNamedMoment β hβ μ s (laterArmTree twig p q u) (thermalJointKeep (if b then 0 else 3)) =
      nativeLaterArmMoment β hβ μ s twig p q u b := by
  rw [scalarLaterArm_named_eq]
  have hKeep : thermalJointKeep (if b then 0 else 3) ∘ laterArmNames twig =
      (if twig then twigSelection b else parallelSelection b) := by
    funext i
    cases twig <;> cases b <;> fin_cases i <;>
      simp [thermalJointKeep,laterArmNames,twigContinuationNames,continuationNames,twigSelection,parallelSelection]
  rw [hKeep]
  cases twig <;> rfl

set_option maxHeartbeats 800000 in
theorem scalarLaterArm_observed_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (twig : Bool) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) (b : Bool) :
    scalarNamedMoment β hβ μ s (laterArmTree twig p q u) (thermalOldKeep (if b then 0 else 3)) =
      ∫ ω, (scalarPathMagnetization β μ p ω)^2 ∂Paper.canonicalBrownianMeasure := by
  rw [scalarLaterArm_named_eq]
  let keep := thermalOldKeep (if b then 0 else 3) ∘ laterArmNames twig
  have h := nativeScalar_leafSpine_moment β hβ μ s keep (0:Fin 6) [2] [1] [3,4,5] p q u hpq hqu
  change (∫ σ, tensor (selectedScalarFeature keep) parallelShape σ ∂spinLaw
    (scalarRestartSpinModel β hβ) μ s parallelShape (parallelReadClocks p q u)) = _ at h
  have hP : (([3,4,5] : List (Fin 6)).filter keep).length = if b then 1 else 2 := by
    cases b <;> cases twig <;> simp [keep,thermalOldKeep,laterArmNames,twigContinuationNames,continuationNames]
  have hQ : (([1] : List (Fin 6)).filter keep).length = if b && twig then 1 else 0 := by
    cases b <;> cases twig <;> simp [keep,thermalOldKeep,laterArmNames,twigContinuationNames,continuationNames]
  have hU : (if keep 0 then 1 else 0) + (([2] : List (Fin 6)).filter keep).length =
      if b && !twig then 1 else 0 := by
    cases b <;> cases twig <;> simp [keep,thermalOldKeep,laterArmNames,twigContinuationNames,continuationNames]
  rw [hP,hQ,hU] at h
  refine h.trans ?_
  cases b
  · simp
  · cases twig
    · simpa using scalarPathMagnetization_mixed β hβ.ne' μ (hpq.trans hqu)
    · simpa using scalarPathMagnetization_mixed β hβ.ne' μ hpq

theorem scalarLaterArm_covariance_sub (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (twig : Bool) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    scalarThermalCovariance β hβ μ s (laterArmTree twig p q u) 0 1 4 5 -
      scalarThermalCovariance β hβ μ s (laterArmTree twig p q u) 3 1 4 5 =
      nativeLaterArmMoment β hβ μ s twig p q u true-nativeLaterArmMoment β hβ μ s twig p q u false := by
  unfold scalarThermalCovariance
  change scalarNamedMoment β hβ μ s _ (thermalJointKeep 0) -
    scalarNamedMoment β hβ μ s _ (thermalOldKeep 0) * _ -
    (scalarNamedMoment β hβ μ s _ (thermalJointKeep 3) -
      scalarNamedMoment β hβ μ s _ (thermalOldKeep 3) * _) = _
  have hA := scalarLaterArm_joint_eq β hβ μ s twig p q u true
  have hD := scalarLaterArm_joint_eq β hβ μ s twig p q u false
  have hA' := scalarLaterArm_observed_eq β hβ μ s twig hpq hqu true
  have hD' := scalarLaterArm_observed_eq β hβ μ s twig hpq hqu false
  simp only [Bool.false_eq_true,ite_true,ite_false] at hA hD hA' hD'
  rw [hA,hD,hA',hD',sub_sub_sub_cancel_right]

theorem scalarParallel_covariance_sub (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    scalarThermalCovariance β hβ μ s (activeArm p (laterOnOld 0 4 5 q u)) 0 1 4 5 -
      scalarThermalCovariance β hβ μ s (activeArm p (laterOnOld 0 4 5 q u)) 3 1 4 5 = coefficientC β μ p q u := by
  change scalarThermalCovariance β hβ μ s (laterArmTree false p q u) 0 1 4 5 -
    scalarThermalCovariance β hβ μ s (laterArmTree false p q u) 3 1 4 5 = _
  rw [scalarLaterArm_covariance_sub β hβ μ s false hpq hqu]
  exact nativeParallelMoment_sub_eq β hβ μ s p q u hpq hqu

theorem scalarThermalCovariance_rearranged (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    {T U : CompactTree FourNames} (e : Rearranged T U) (hn : T.labels.Nodup) (a b x y : FourNames) :
    scalarThermalCovariance β hβ μ s T a b x y = scalarThermalCovariance β hβ μ s U a b x y := by
  unfold scalarThermalCovariance
  simp only [scalarNamedMoment_rearranged β hβ μ s e hn]

theorem scalarTwig_covariance_sub (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    {p t q : Level} (hpt : p ≤ t) (htq : t ≤ q) :
    scalarThermalCovariance β hβ μ s (activeArm p (laterOnNew 0 4 5 t q)) 0 1 4 5 -
      scalarThermalCovariance β hβ μ s (activeArm p (laterOnNew 0 4 5 t q)) 3 1 4 5 = coefficientD β μ p t q := by
  have e : Rearranged (activeArm p (laterOnNew 0 4 5 t q)) (laterArmTree true p t q) :=
    activeArm_twig_realize p t q
  have hn : (activeArm p (laterOnNew 0 4 5 t q)).labels.Nodup := by
    simp [activeArm,laterOnNew,CompactTree.branchAt,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,Multiset.nodup_cons]
  rw [scalarThermalCovariance_rearranged β hβ μ s e hn,scalarThermalCovariance_rearranged β hβ μ s e hn,
    scalarLaterArm_covariance_sub β hβ μ s true hpt htq]
  exact nativeTwigMoment_sub_eq β hβ μ s p t q hpt htq

theorem scalarTie_covariance_sub (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    {p q : Level} (hpq : p ≤ q) :
    scalarThermalCovariance β hβ μ s (activeArm p (newAtRetainedSplit 0 4 5 q)) 0 1 4 5 -
      scalarThermalCovariance β hβ μ s (activeArm p (newAtRetainedSplit 0 4 5 q)) 3 1 4 5 = coefficientB β μ p q := by
  have e : Rearranged (activeArm p (newAtRetainedSplit 0 4 5 q)) (laterArmTree false p q q) :=
    activeArm_tie_realize p q
  have hn : (activeArm p (newAtRetainedSplit 0 4 5 q)).labels.Nodup := by
    simp [activeArm,newAtRetainedSplit,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,Multiset.nodup_cons]
  rw [scalarThermalCovariance_rearranged β hβ μ s e hn,scalarThermalCovariance_rearranged β hβ μ s e hn,
    scalarLaterArm_covariance_sub β hβ μ s false hpq le_rfl]
  exact nativeParallelMoment_sub_eq_same β hβ μ s p q hpq

end
end SKSharp.Thermal
