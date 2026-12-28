module
public import ShortThermalScalarRename
public import ShortThermalPhysicalGeometry
public import KScalarThermalReadout

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def oldNewParity (keep : FourNames → Bool) (i : Fin 5) : Bool :=
  ![xor (keep 0) (keep 4),keep 5,keep 1,keep 2,keep 3] i

theorem oldNewShape_nodup_named : (shapeLabels oldNewNamedShape).Nodup := by
  simp [oldNewNamedShape,oldNewNames,oldNewShape,decorateShape,decorateForestShape,shapeLabels,
    forestShapeLabels,twoSpineShape,oldNewSideQ,oldNewSideP,Multiset.nodup_cons]

theorem oldNewParity_feature (keep : FourNames → Bool) (i : Fin 5) (σ : Configuration 1) :
    ((oldNewNames i).map (fun y => selectedScalarFeature keep y σ)).prod =
      selectedScalarFeature (oldNewParity keep) i σ := by
  fin_cases i
  · cases h₀ : keep 0 <;> cases h₄ : keep 4 <;> cases hs : σ 0 <;>
      simp [oldNewNames,oldNewParity,selectedScalarFeature,h₀,h₄,hs,Paper.spinSign]
  · cases h : keep 5 <;> simp [oldNewNames,oldNewParity,selectedScalarFeature,h]
  · cases h : keep 1 <;> simp [oldNewNames,oldNewParity,selectedScalarFeature,h]
  · cases h : keep 2 <;> simp [oldNewNames,oldNewParity,selectedScalarFeature,h]
  · cases h : keep 3 <;> simp [oldNewNames,oldNewParity,selectedScalarFeature,h]

theorem scalarOldNew_named_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q : Level) (keep : FourNames → Bool) :
    scalarNamedMoment β hβ μ s (realize oldNewNamedShape (oldNewNamedClocks p q)) keep =
      ∫ σ, tensor (selectedScalarFeature (oldNewParity keep)) oldNewShape σ ∂
        oldNewNativeLaw (scalarRestartSpinModel β hβ) μ s p q := by
  change scalarNamedMoment β hβ μ s (realize (decorateShape oldNewNames oldNewShape)
    (decorateClocks oldNewNames oldNewShape (oldNewClocks p q))) keep = _
  rw [scalarNamedMoment_decorate_tensor _ _ _ _ _ _ _ _ oldNewShape_nodup_named]
  congr 1
  exact congrArg (fun G => tensor G oldNewShape) (funext fun i => funext fun σ => oldNewParity_feature keep i σ)

def thermalOldKeep (a : FourNames) (x : FourNames) : Bool := decide (x=a ∨ x=1)
def thermalJointKeep (a : FourNames) (x : FourNames) : Bool := decide (x=a ∨ x=1 ∨ x=4 ∨ x=5)

theorem scalarOldNew_joint_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q : Level) (b : Bool) :
    scalarNamedMoment β hβ μ s (realize oldNewNamedShape (oldNewNamedClocks p q))
      (thermalJointKeep (if b then 0 else 3)) = nativeOldNewMoment β hβ μ s p q b := by
  rw [scalarOldNew_named_eq,nativeOldNewMoment]
  have he : oldNewParity (thermalJointKeep (if b then 0 else 3)) = oldNewSelection b := by
    funext i
    cases b <;> fin_cases i <;> simp [thermalJointKeep,oldNewParity,oldNewSelection]
  rw [he]

theorem scalarOldNew_observed_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    {p q : Level} (hpq : p ≤ q) (b : Bool) :
    scalarNamedMoment β hβ μ s (realize oldNewNamedShape (oldNewNamedClocks p q))
      (thermalOldKeep (if b then 0 else 3)) =
      ∫ ω, (scalarPathMagnetization β μ p ω)^2 ∂Paper.canonicalBrownianMeasure := by
  rw [scalarOldNew_named_eq]
  let keep := oldNewParity (thermalOldKeep (if b then 0 else 3))
  change (∫ σ, tensor (selectedScalarFeature keep) oldNewShape σ ∂
    oldNewNativeLaw (scalarRestartSpinModel β hβ) μ s p q) = _
  have h := nativeScalar_leafTwoSpine_moment β hβ μ s keep (0:Fin 5) [1] [2,3,4] p q hpq
  change (∫ σ, tensor (selectedScalarFeature keep) oldNewShape σ ∂
    oldNewNativeLaw (scalarRestartSpinModel β hβ) μ s p q) = _ at h
  cases b
  · have hp : (([2,3,4] : List (Fin 5)).filter keep).length = 2 := by
      simp [keep,oldNewParity,thermalOldKeep]
    have hq : (if keep 0 then 1 else 0) + (([1] : List (Fin 5)).filter keep).length = 0 := by
      simp [keep,oldNewParity,thermalOldKeep]
    simpa only [hp,hq,pow_zero,mul_one] using h
  · have hp : (([2,3,4] : List (Fin 5)).filter keep).length = 1 := by
      simp [keep,oldNewParity,thermalOldKeep]
    have hq : (if keep 0 then 1 else 0) + (([1] : List (Fin 5)).filter keep).length = 1 := by
      simp [keep,oldNewParity,thermalOldKeep]
    simp only [hp,hq,pow_one] at h
    rw [h]
    exact scalarPathMagnetization_mixed β hβ.ne' μ hpq

theorem scalarOldNew_covariance_sub (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    {p q : Level} (hpq : p ≤ q) :
    scalarThermalCovariance β hβ μ s (activeArm p (oldThenNew 0 4 5 q)) 0 1 4 5 -
      scalarThermalCovariance β hβ μ s (activeArm p (oldThenNew 0 4 5 q)) 3 1 4 5 =
      coefficientA β μ p q := by
  rw [activeArm_oldNew_realize]
  unfold scalarThermalCovariance
  change scalarNamedMoment β hβ μ s _ (thermalJointKeep 0) -
    scalarNamedMoment β hβ μ s _ (thermalOldKeep 0) * _ -
    (scalarNamedMoment β hβ μ s _ (thermalJointKeep 3) -
      scalarNamedMoment β hβ μ s _ (thermalOldKeep 3) * _) = _
  have hA := scalarOldNew_joint_eq β hβ μ s p q true
  have hD := scalarOldNew_joint_eq β hβ μ s p q false
  have hA' := scalarOldNew_observed_eq β hβ μ s hpq true
  have hD' := scalarOldNew_observed_eq β hβ μ s hpq false
  simp only [Bool.false_eq_true,ite_true,ite_false] at hA hD hA' hD'
  rw [hA,hD,hA',hD']
  rw [sub_sub_sub_cancel_right]
  exact nativeOldNewMoment_sub_eq β hβ μ s p q hpq

end
end SKSharp.Thermal
