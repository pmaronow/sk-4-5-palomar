module
public import WeakClock
public import ShortThermalRetainedNativeScalar
public import ShortThermalRetainedPhysicalSections
public import ShortThermalRetainedRead

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def scalarRatePairTable {I : Type*} (C₂ : Option I → Option I → ℝ) (C₁ : Option I → ℝ) (C₀ : ℝ)
    (U V : Option I) : Fin 4 → Fin 4 → ℝ := ![
  ![0, C₂ U V, C₁ U, C₁ U],
  ![C₂ V U, 0, C₁ U, C₁ U],
  ![C₁ V, C₁ V, 0, C₀],
  ![C₁ V, C₁ V, C₀, 0]]

def scalarRateExtraTable {I : Type*} (C₁ : Option I → ℝ) (C₀ : ℝ) (U : Option I) : Fin 4 → ℝ :=
  ![C₁ U,C₁ U,C₀,C₀]

theorem twoRootOptions_map (φ : Level → Level) (a b k : Fin 5) (U V : Option Level) :
    (twoRootOptions a b U V k).map φ = twoRootOptions a b (U.map φ) (V.map φ) k := by
  unfold twoRootOptions
  split_ifs <;> rfl

theorem starArmDensity_pairTable (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level) (U V : Option Level)
    (i j : Fin 4) (hij : i ≠ j) (x : ℝ) :
    starArmDensity β μ p (twoRootOptions i.castSucc j.castSucc U V) i.castSucc j.castSucc (thermalJointKeep 0) x =
      scalarRatePairTable (fun u v => doubleScalarArm β μ p u x * doubleScalarArm β μ p v x)
        (fun u => doubleScalarArm β μ p u x*(singleScalarArm β μ p x)^2)
        ((singleScalarArm β μ p x)^2*(singleScalarArm β μ p x)^2) U V i j := by
  fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
    simp [starArmDensity,finFive_prod,liftStarKeep,finSix_exists,starSource,thermalJointKeep,scalarArmMoment,
      doubleScalarArm,singleScalarArm,pow_two,twoRootOptions,scalarRatePairTable,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem starArmDensity_extraTable (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level) (U : Option Level)
    (i : Fin 4) (x : ℝ) :
    starArmDensity β μ p (twoRootOptions i.castSucc 4 U none) i.castSucc 4 (thermalJointKeep 0) x =
      scalarRateExtraTable (fun u => doubleScalarArm β μ p u x*(singleScalarArm β μ p x)^2)
        ((singleScalarArm β μ p x)^2*(singleScalarArm β μ p x)^2) U i := by
  fin_cases i <;>
    simp [starArmDensity,finFive_prod,liftStarKeep,finSix_exists,starSource,thermalJointKeep,scalarArmMoment,
      doubleScalarArm,singleScalarArm,pow_two,twoRootOptions,scalarRateExtraTable,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem starScalarCoefficient_pairTable (D : Trial) (h : WeakClock D) (p : Level)
    (U V : Option Level) (i j : Fin 4) (hij : i ≠ j) :
    starScalarCoefficient D p (twoRootOptions i.castSucc j.castSucc U V) i.castSucc j.castSucc =
      scalarRatePairTable (retainedC₂ D p) (retainedC₁ D p) (retainedC₀ D p) U V i j := by
  unfold starScalarCoefficient
  dsimp only
  rw [show (fun k => (twoRootOptions i.castSucc j.castSucc U V k).map (varianceMap D)) =
      twoRootOptions i.castSucc j.castSucc (U.map (varianceMap D)) (V.map (varianceMap D)) from
    funext (fun k => twoRootOptions_map (varianceMap D) i.castSucc j.castSucc k U V)]
  rw [show starArmDensity (thermalBeta D) (imageProfile D) (varianceMap D p)
      (twoRootOptions i.castSucc j.castSucc (U.map (varianceMap D)) (V.map (varianceMap D))) i.castSucc j.castSucc
        (thermalJointKeep 0) = _ from
    funext (starArmDensity_pairTable _ _ _ _ _ _ _ hij)]
  have he := compactTransition_retainedLaw D h p ((retainedMag_measurable D p).pow_const 2)
  simp only [retainedMag] at he
  rw [he]
  fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim)
  all_goals
    simp only [scalarRatePairTable]
    unfold retainedC₂ retainedC₁ retainedC₀ scalarCenteredRead retainedScalarConstant
    rw [compactTransition_retainedLaw D h p (by first
      | exact (retainedDouble_measurable D h p _).mul (retainedDouble_measurable D h p _)
      | exact (retainedDouble_measurable D h p _).mul ((retainedMag_measurable D p).pow_const 2)
      | exact ((retainedMag_measurable D p).pow_const 2).mul ((retainedMag_measurable D p).pow_const 2))]
    rfl

theorem starScalarCoefficient_extraTable (D : Trial) (h : WeakClock D) (p : Level)
    (U : Option Level) (i : Fin 4) :
    starScalarCoefficient D p (twoRootOptions i.castSucc 4 U none) i.castSucc 4 =
      scalarRateExtraTable (retainedC₁ D p) (retainedC₀ D p) U i := by
  unfold starScalarCoefficient
  dsimp only
  rw [show (fun k => (twoRootOptions i.castSucc 4 U none k).map (varianceMap D)) =
      twoRootOptions i.castSucc 4 (U.map (varianceMap D)) none from
    funext (fun k => twoRootOptions_map (varianceMap D) i.castSucc 4 k U none)]
  rw [show starArmDensity (thermalBeta D) (imageProfile D) (varianceMap D p)
      (twoRootOptions i.castSucc 4 (U.map (varianceMap D)) none) i.castSucc 4 (thermalJointKeep 0) = _ from
    funext (starArmDensity_extraTable _ _ _ _ _)]
  have he := compactTransition_retainedLaw D h p ((retainedMag_measurable D p).pow_const 2)
  simp only [retainedMag] at he
  rw [he]
  fin_cases i
  all_goals
    simp only [scalarRateExtraTable]
    unfold retainedC₁ retainedC₀ scalarCenteredRead retainedScalarConstant
    rw [compactTransition_retainedLaw D h p (by first
      | exact (retainedDouble_measurable D h p _).mul ((retainedMag_measurable D p).pow_const 2)
      | exact ((retainedMag_measurable D p).pow_const 2).mul ((retainedMag_measurable D p).pow_const 2))]
    rfl

theorem starWeightedCharge_pairTable (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) (U V : Option Level) (hU : ∀ u ∈ U, p ≤ u) (hV : ∀ v ∈ V, p ≤ v)
    {H : Sample D → ℝ} (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C)
    (i j : Fin 4) (hij : i ≠ j) :
    starWeightedCharge D p (twoRootOptions i.castSucc j.castSucc U V) i.castSucc j.castSucc H =
      retainedPairTable (retainedC₂ D p) (retainedC₁ D p) (retainedLong D p H) (retainedC₀ D p)
        (retainedTrace D p H) U V i j := by
  let L U := fun z => H z*armLongitudinalRead D p U z
  let T U V := fun z => H z*armTraceRead D p U V z
  have hl (W : Option Level) (hW : ∀ u ∈ W, p ≤ u) : Integrable (L W) (physicalLaw D) := by
    simpa only [L,retainedClip_eq p W hW] using retainedLong_integrable D hN ht p W hH hC hHb
  have hw (W Z : Option Level) (hW : ∀ u ∈ W, p ≤ u) (hZ : ∀ v ∈ Z, p ≤ v) : Integrable (T W Z) (physicalLaw D) := by
    simpa only [T,retainedClip_eq p W hW,retainedClip_eq p Z hZ] using retainedTrace_integrable D hN ht p W Z hH hC hHb
  have hAdd (W Z : Option Level) (hW : ∀ w ∈ W, p ≤ w) (hZ : ∀ z ∈ Z, p ≤ z) :
      (∫ z, H z*(armLongitudinalRead D p W z+armTraceRead D p W Z z) ∂physicalLaw D) =
        (∫ z, H z*armLongitudinalRead D p W z ∂physicalLaw D) +
          (∫ z, H z*armTraceRead D p W Z z ∂physicalLaw D) := by
    simpa only [mul_add] using integral_add (hl W hW) (hw W Z hW hZ)
  have hSub (W Z : Option Level) (hW : ∀ w ∈ W, p ≤ w) (hZ : ∀ z ∈ Z, p ≤ z) :
      (∫ z, H z*armLongitudinalRead D p W z-H z*armLongitudinalRead D p Z z ∂physicalLaw D) =
        (∫ z, H z*armLongitudinalRead D p W z ∂physicalLaw D) -
          (∫ z, H z*armLongitudinalRead D p Z z ∂physicalLaw D) :=
    integral_sub (hl W hW) (hl Z hZ)
  have hNeg (W Z : Option Level) (hW : ∀ w ∈ W, p ≤ w) (hZ : ∀ z ∈ Z, p ≤ z) :
      (∫ z, H z*(-armLongitudinalRead D p W z + -armTraceRead D p W Z z) ∂physicalLaw D) =
        -((∫ z, H z*armLongitudinalRead D p W z ∂physicalLaw D) +
          (∫ z, H z*armTraceRead D p W Z z ∂physicalLaw D)) := by
    rw [show (fun z => H z*(-armLongitudinalRead D p W z + -armTraceRead D p W Z z)) =
        (fun z => -(H z*(armLongitudinalRead D p W z+armTraceRead D p W Z z))) from funext fun z => by ring,
      integral_neg,hAdd W Z hW hZ]
  unfold starWeightedCharge
  rw [starScalarCoefficient_pairTable D h p U V i j hij]
  simp_rw [starPhysicalResponse_fields]
  fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim)
  all_goals
    simp [retainedPairTable,scalarRatePairTable,ifSelected,twoRootOptions,retainedLong,retainedTrace,
      retainedClip_eq p U hU,retainedClip_eq p V hV,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
    all_goals
      first
      | exact Or.inl (hAdd U V hU hV)
      | exact Or.inl (hAdd V U hV hU)
      | left; simpa only [mul_sub] using hSub U V hU hV
      | left; simpa only [mul_sub] using hSub V U hV hU
      | rw [hNeg U V hU hV,mul_neg]
      | rw [hNeg V U hV hU,mul_neg]
      | simp only [mul_neg,integral_neg]

theorem starWeightedCharge_extraTable (D : Trial) (h : WeakClock D) (p : Level)
    (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) (H : Sample D → ℝ) (i : Fin 4) :
    starWeightedCharge D p (twoRootOptions i.castSucc 4 U none) i.castSucc 4 H =
      retainedExtraTable (retainedC₁ D p) (retainedLong D p H) (retainedC₀ D p) U i := by
  unfold starWeightedCharge
  rw [starScalarCoefficient_extraTable D h p U i]
  simp_rw [starPhysicalResponse_fields]
  fin_cases i <;>
    simp [retainedExtraTable,scalarRateExtraTable,ifSelected,twoRootOptions,retainedLong,
      retainedClip_eq p U hU,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
      integral_neg]

end
end SKSharp.Thermal
