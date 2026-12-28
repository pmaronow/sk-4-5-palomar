module
public import ShortThermalScalarLaterArm
public import ShortThermalResponseData

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def earlyArmTree (isNew : Bool) (p q u : Level) : CompactTree FourNames :=
  realize (rename continuationNames (earlyNamedShape isNew))
    (renameClocks continuationNames _ (earlyNamedClocks isNew p q u))

def earlyArmKeep (isNew : Bool) (keep : FourNames → Bool) (i : Fin 6) : Bool :=
  if isNew = false ∧ i = 0 then xor (keep 0) (keep 5) else keep (continuationNames i)

theorem earlyNamedShape_nodup (isNew : Bool) : (shapeLabels (earlyNamedShape isNew)).Nodup := by
  cases isNew <;> simp [earlyNamedShape,earlyNames,earlyShape,leafSpineShape,threeSpineShape,twoSpineShape,
    leafSideForest,earlySide,decorateShape,decorateForestShape,shapeLabels,forestShapeLabels,Multiset.nodup_cons]

theorem earlyArmKeep_feature (isNew : Bool) (keep : FourNames → Bool) (i : Fin 6) (σ : Configuration 1) :
    ((earlyNames isNew i).map (fun y => selectedScalarFeature (keep ∘ continuationNames) y σ)).prod =
      selectedScalarFeature (earlyArmKeep isNew keep) i σ := by
  by_cases he : isNew = false ∧ i=0
  · obtain ⟨rfl,rfl⟩ := he
    cases h₀ : keep 0 <;> cases h₅ : keep 5 <;> cases hs : σ 0 <;>
      simp [earlyNames,earlyArmKeep,continuationNames,selectedScalarFeature,h₀,h₅,hs,Paper.spinSign]
  · unfold earlyNames earlyArmKeep
    simp only [ite_eq_right he,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,mul_one,
      selectedScalarFeature,Function.comp_apply]

theorem scalarStem_moment_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (isNew : Bool) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) (keep : FourNames → Bool) :
    let picked := earlyArmKeep isNew keep
    scalarNamedMoment β hβ μ s (earlyArmTree isNew p q u) keep =
      ∫ ω, (scalarPathMagnetization β μ p ω)^(([1] : List (Fin 6)).filter picked).length *
        (scalarPathMagnetization β μ q ω)^(([3,4,5] : List (Fin 6)).filter picked).length *
        (scalarPathMagnetization β μ u ω)^((if picked 0 then 1 else 0)+((earlySide isNew).filter picked).length)
        ∂Paper.canonicalBrownianMeasure := by
  intro picked
  have hn := earlyNamedShape_nodup isNew
  unfold earlyArmTree
  rw [scalarNamedMoment_rename _ _ _ _ _ _ _ _ (by intro i; convert (Multiset.nodup_iff_count_le_one.mp hn i) using 2)]
  let c : clocks (earlyShape isNew) := leafSpineClocks (0:Fin 6) (earlySide isNew) [3,4,5] [1] p q u
  change scalarNamedMoment β hβ μ s (realize (decorateShape (earlyNames isNew) (earlyShape isNew))
    (decorateClocks (earlyNames isNew) (earlyShape isNew) c)) (keep ∘ continuationNames) = _
  rw [scalarNamedMoment_decorate_tensor β hβ μ s (earlyNames isNew) (earlyShape isNew) c _ hn]
  have he : (fun i σ => ((earlyNames isNew i).map (fun y => selectedScalarFeature (keep ∘ continuationNames) y σ)).prod) =
      selectedScalarFeature picked := funext fun i => funext fun σ => earlyArmKeep_feature isNew keep i σ
  rw [he]
  exact nativeScalar_leafSpine_moment β hβ μ s picked (0:Fin 6) (earlySide isNew) [3,4,5] [1] p q u hpq hqu

theorem scalarStem_observed_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (isNew b : Bool) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    scalarNamedMoment β hβ μ s (earlyArmTree isNew p q u) (thermalOldKeep (if b then 0 else 3)) =
      ∫ ω, (scalarPathMagnetization β μ q ω)^2 ∂Paper.canonicalBrownianMeasure := by
  let picked := earlyArmKeep isNew (thermalOldKeep (if b then 0 else 3))
  have h := scalarStem_moment_eq β hβ μ s isNew hpq hqu (thermalOldKeep (if b then 0 else 3))
  have hP : (([1] : List (Fin 6)).filter picked).length = 0 := by
    cases b <;> cases isNew <;> simp [picked,earlyArmKeep,thermalOldKeep,continuationNames]
  have hQ : (([3,4,5] : List (Fin 6)).filter picked).length = if b then 1 else 2 := by
    cases b <;> cases isNew <;> simp [picked,earlyArmKeep,thermalOldKeep,continuationNames]
  have hU : (if picked 0 then 1 else 0)+((earlySide isNew).filter picked).length = if b then 1 else 0 := by
    cases b <;> cases isNew <;> simp [picked,earlyArmKeep,earlySide,thermalOldKeep,continuationNames]
  change _ = ∫ ω, (scalarPathMagnetization β μ p ω)^(([1] : List (Fin 6)).filter picked).length *
        (scalarPathMagnetization β μ q ω)^(([3,4,5] : List (Fin 6)).filter picked).length *
        (scalarPathMagnetization β μ u ω)^((if picked 0 then 1 else 0)+((earlySide isNew).filter picked).length)
        ∂Paper.canonicalBrownianMeasure at h
  rw [h,hP,hQ,hU]
  cases b
  · simp
  · simpa using scalarPathMagnetization_mixed β hβ.ne' μ hqu

theorem scalarStem_joint_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (isNew b : Bool) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    scalarNamedMoment β hβ μ s (earlyArmTree isNew p q u) (thermalJointKeep (if b then 0 else 3)) =
      ∫ ω, scalarPathMagnetization β μ p ω *
        (scalarPathMagnetization β μ q ω)^(if b then 1 else 2) *
        (scalarPathMagnetization β μ u ω)^(if b then (if isNew then 2 else 0) else 1)
        ∂Paper.canonicalBrownianMeasure := by
  let picked := earlyArmKeep isNew (thermalJointKeep (if b then 0 else 3))
  have h := scalarStem_moment_eq β hβ μ s isNew hpq hqu (thermalJointKeep (if b then 0 else 3))
  have hP : (([1] : List (Fin 6)).filter picked).length = 1 := by
    cases b <;> cases isNew <;> simp [picked,earlyArmKeep,thermalJointKeep,continuationNames]
  have hQ : (([3,4,5] : List (Fin 6)).filter picked).length = if b then 1 else 2 := by
    cases b <;> cases isNew <;> simp [picked,earlyArmKeep,thermalJointKeep,continuationNames]
  have hU : (if picked 0 then 1 else 0)+((earlySide isNew).filter picked).length =
      if b then (if isNew then 2 else 0) else 1 := by
    cases b <;> cases isNew <;> simp [picked,earlyArmKeep,earlySide,thermalJointKeep,continuationNames]
  change _ = ∫ ω, (scalarPathMagnetization β μ p ω)^(([1] : List (Fin 6)).filter picked).length *
        (scalarPathMagnetization β μ q ω)^(([3,4,5] : List (Fin 6)).filter picked).length *
        (scalarPathMagnetization β μ u ω)^((if picked 0 then 1 else 0)+((earlySide isNew).filter picked).length)
        ∂Paper.canonicalBrownianMeasure at h
  simp only [h,hP,hQ,hU,pow_one]

theorem scalarStem_covariance_sub (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (isNew : Bool) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    scalarThermalCovariance β hβ μ s (earlyArmTree isNew p q u) 0 1 4 5 -
      scalarThermalCovariance β hβ μ s (earlyArmTree isNew p q u) 3 1 4 5 =
        (∫ ω, scalarPathMagnetization β μ p ω * scalarPathMagnetization β μ q ω *
          (scalarPathMagnetization β μ u ω)^(if isNew then 2 else 0) ∂Paper.canonicalBrownianMeasure) -
        (∫ ω, scalarPathMagnetization β μ p ω * (scalarPathMagnetization β μ q ω)^3
          ∂Paper.canonicalBrownianMeasure) := by
  unfold scalarThermalCovariance
  change scalarNamedMoment β hβ μ s _ (thermalJointKeep 0) -
    scalarNamedMoment β hβ μ s _ (thermalOldKeep 0) * _ -
    (scalarNamedMoment β hβ μ s _ (thermalJointKeep 3) -
      scalarNamedMoment β hβ μ s _ (thermalOldKeep 3) * _) = _
  have hA := scalarStem_joint_eq β hβ μ s isNew true hpq hqu
  have hD := scalarStem_joint_eq β hβ μ s isNew false hpq hqu
  have hA' := scalarStem_observed_eq β hβ μ s isNew true hpq hqu
  have hD' := scalarStem_observed_eq β hβ μ s isNew false hpq hqu
  simp only [Bool.false_eq_true,ite_true,ite_false,pow_one] at hA hD hA' hD'
  rw [hA,hD,hA',hD',sub_sub_sub_cancel_right]
  exact congrArg (_ - ·) (by simpa using scalarPathPowers_merge_last_sign β hβ.ne' μ p q u hpq hqu 1 2)

end
end SKSharp.Thermal
