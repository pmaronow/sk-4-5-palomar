module
public import UActualFarPoint
public import UActualCubeBudgets
import all SKUpper.Assemblies.III.SingleForkFarShellV2
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper SKUpper.Route
open scoped ENNReal Classical

namespace SKSharp
noncomputable section

open ActualRestoration (actualQuadraticCubeConstant)
open private integrable_farDisplacement measurableSet_farShell farShell_mass_le
  from SKUpper.Assemblies.III.SingleForkFarShellV2

theorem actualFarIntegral_majorant {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (B : SingleForkRestoredBindingV4 D) (htop : freeMeasure D {1} = 0)
    (K : Constants D.β) (hfar : 1 ≤ K.far) (i m : ℕ) {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hOdd : ∀ q : Level, q < 1 → SingleForkOddBlocksOnShellV4 B.source q L)
    (hThermal : ∀ q ∈ freeSupport D, physicalThermalSquare D q ≤
      H/(clockMass D.N D.β D.ρ*cdf D q^2)) :
    let η := (freeMeasure D).restrict (farShell D i m K.far)
    let v := bandValue D.s i
    let M := clockMass D.N D.β D.ρ
    let b := farRadius m
    let C₁ := (singleForkOccupiedRowBound:ℝ)*(384*|sourcePrefactor D false|)
    let C₂ := (D.β^4/8)*(18396*L+44736)
    let C₃ := actualMixedCauchyConstant D.β
    let C₄ := actualQuadraticCubeConstant D.β+2*actualRawCubeConstant D.β
    farShellDisplacement D i m K.far ≤
      2*C₁*(v*defect D) + C₂*(b*integratedVariance D η) + 2*C₂*H*(b/(M*v)) +
      Real.sqrt 2*C₃*(Real.sqrt v*defect D) +
      8*C₄*(∫ q, pairCubePrice D q ∂freeMeasure D) +
      80000*D.β^4/(D.N:ℝ) + 2*(D.ρ*∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η) := by
  let J := farShell D i m K.far
  let η := (freeMeasure D).restrict J
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let b := farRadius m
  let C₁ := (singleForkOccupiedRowBound:ℝ)*(384*|sourcePrefactor D false|)
  let C₂ := (D.β^4/8)*(18396*L+44736)
  let C₃ := actualMixedCauchyConstant D.β
  let C₄ := actualQuadraticCubeConstant D.β+2*actualRawCubeConstant D.β
  let E (q : Level) := |expectedSelfOverlap D q-(q:ℝ)|
  let Q := ∫ q, pairCubePrice D q ∂freeMeasure D
  let S := 80000*D.β^4/(D.N:ℝ)
  let : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let : IsFiniteMeasure η := by unfold η; infer_instance
  have hη : η ≤ freeMeasure D := Measure.restrict_le_self
  have hρ := clock.1.1
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hb : 0 ≤ b := by unfold b farRadius; positivity
  have hD : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
    (oldTime D) (oldTimeBound D)
  have h₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have h₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have h₃ : 0 ≤ C₃ := by unfold C₃ actualMixedCauchyConstant; positivity
  have h₄ : 0 ≤ C₄ := by
    unfold C₄ actualQuadraticCubeConstant actualRawCubeConstant SKSharp.RawTape.rawStepConstant
    positivity
  have hS : 0 ≤ S := by unfold S; positivity [D.positiveSize]
  obtain ⟨e,he⟩ := clock.2.2.2.1
  have hClock : Continuous (varianceMap D) := (funext he : (e : Level → Level) = varianceMap D) ▸ e.continuous
  have hJ : MeasurableSet J := measurableSet_farShell D i m K.far mass.2.2.2.1.measurable hClock.measurable
  have hMass : η.real univ ≤ 2*v := farShell_mass_le D i m K.far hJ
  have hMass' : η.real univ ≤ 1 := by
    have hTot : freeMeasure D univ ≤ 1 := by
      rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ D.floorRange.1.le)
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((hη univ).trans hTot)
  have hDisp : Integrable (fun q => |scalarDisplacement D (varianceMap D q)|) η :=
    (integrable_farDisplacement D clock.2.2.1 hClock J).abs
  have hE : Integrable E η := by
    have hm : Measurable E :=
      ((QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D)).measurable.sub measurable_subtype_coe).abs
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _),abs_le]
    have h := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
    change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at h
    change -1 ≤ expectedSelfOverlap D q - (q:ℝ) ∧ expectedSelfOverlap D q - (q:ℝ) ≤ 1
    exact ⟨by linarith only [h.1,q.property.2],by linarith only [h.2,q.property.1]⟩
  have hCube : Integrable (pairCubePrice D) (freeMeasure D) :=
    SKSharp.RawTape.bounded_integrable _ (pairCubePrice_measurable D)
      (fun q => (pairCubePrice_bounds D hN q).1) (fun q => (pairCubePrice_bounds D hN q).2)
  have hCube₀ (q : Level) := (pairCubePrice_bounds D hN q).1
  have hQI := integral_mono_measure hη (.of_forall hCube₀) hCube
  let T := H/(M*v^2)
  have hT : 0 ≤ T := div_nonneg hH (by positivity)
  have hTherm : ∀ᵐ q ∂η, physicalThermalSquare D q ≤ T := by
    have hSupp := ae_mono hη Measure.support_mem_ae
    filter_upwards [ae_restrict_mem hJ,hSupp] with q hq hs
    have hCDF : v ≤ cdf D q := hq.1.2.1
    exact (hThermal q hs).trans (div_le_div_of_nonneg_left hH (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hCDF 2) hM.le))
  have hTrace := physicalTraceDecompositionV3 D hρ
  have hV := hTrace.varianceIntegrable.mono_measure hη
  have hTInt : Integrable (physicalThermalSquare D) η := hTrace.thermalIntegrable.mono_measure hη
  have hTPrice := (integral_mono_ae hTInt (integrable_const T) hTherm).trans
    ((show (∫ _ : Level, T ∂η) = η.real univ*T by rw [integral_const,smul_eq_mul]).le.trans
      (mul_le_mul_of_nonneg_right hMass hT))
  have hReplica : Integrable (replicaVariance D) η := hV.add hTInt
  have hReplicaPrice : (∫ q, replicaVariance D q ∂η) ≤ integratedVariance D η+2*v*T := by
    have heq := integral_add hV hTInt
    change (∫ q, replicaVariance D q ∂η) = integratedVariance D η+_ at heq
    rw [heq]
    exact add_le_add_right hTPrice _
  obtain ⟨hRoot,hRootPrice⟩ := physicalVarianceRoot_integral D hρ hη
  have hRootPrice' : (∫ q, Real.sqrt (replicaVariance D q) ∂η) ≤
      Real.sqrt (defect D)*(Real.sqrt 2*Real.sqrt v) :=
    hRootPrice.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hMass).trans_eq
      (Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) v)) (Real.sqrt_nonneg _))
  have hFreshInt : Integrable (fun _ : Level => C₁*defect D) η := integrable_const _
  have hOldInt : Integrable (fun q => (C₂*b)*replicaVariance D q) η := hReplica.const_mul _
  have hMixInt : Integrable (fun q => (C₃*Real.sqrt (defect D))*Real.sqrt (replicaVariance D q)) η := hRoot.const_mul _
  have hCubeInt : Integrable (fun q => C₄*(2*pairCubePrice D q+6*Q)) η :=
    (((hCube.mono_measure hη).const_mul 2).add (integrable_const _)).const_mul _
  have hSiteInt : Integrable (fun _ : Level => S) η := integrable_const _
  have hMismatchInt : Integrable (fun q => (2*D.ρ)*E q) η := hE.const_mul _
  have hg := ((((hFreshInt.add hOldInt).add hMixInt).add hCubeInt).add hSiteInt).add hMismatchInt
  have hMajor := actualFarPoint_majorant hN clock mass B htop K hfar i m hL hOdd
  have hBound := integral_mono_ae hDisp hg hMajor
  have hSum := integral_add ((((hFreshInt.add hOldInt).add hMixInt).add hCubeInt).add hSiteInt) hMismatchInt
  have hSum₁ := integral_add (((hFreshInt.add hOldInt).add hMixInt).add hCubeInt) hSiteInt
  have hSum₂ := integral_add ((hFreshInt.add hOldInt).add hMixInt) hCubeInt
  have hSum₃ := integral_add (hFreshInt.add hOldInt) hMixInt
  have hSum₄ := integral_add hFreshInt hOldInt
  simp only [Pi.add_apply] at hSum hSum₁ hSum₂ hSum₃ hSum₄ hBound
  rw [hSum,hSum₁,hSum₂,hSum₃,hSum₄] at hBound
  simp only [integral_const,smul_eq_mul,integral_const_mul] at hBound
  have hFreshPrice := mul_le_mul_of_nonneg_right hMass (mul_nonneg h₁ hD)
  have hOldPrice := mul_le_mul_of_nonneg_left hReplicaPrice (mul_nonneg h₂ hb)
  have hMixPrice := mul_le_mul_of_nonneg_left hRootPrice' (mul_nonneg h₃ (Real.sqrt_nonneg (defect D)))
  have hCubePrice : (∫ q, 2*pairCubePrice D q+6*Q ∂η) ≤ 8*Q := by
    have heq := integral_add ((hCube.mono_measure hη).const_mul 2)
      (integrable_const (μ := η) (6*Q))
    simp only [integral_const_mul,integral_const,smul_eq_mul] at heq
    have hQ : 0 ≤ Q := integral_nonneg hCube₀
    have hTop := mul_le_of_le_one_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hQ) hMass'
    change ∫ q, 2*pairCubePrice D q+6*Q ∂η ≤ 8*Q
    rw [heq]
    linear_combination 2*hQI+hTop
  have hCubePrice' := mul_le_mul_of_nonneg_left hCubePrice h₄
  have hSitePrice := mul_le_of_le_one_left hS hMass'
  have hOldTerm : C₂*b*(2*v*T) = 2*C₂*H*(b/(M*v)) := by
    unfold T
    field_simp [hM.ne',hv.ne']
  have hMixTerm : (C₃*Real.sqrt (defect D))*(Real.sqrt (defect D)*(Real.sqrt 2*Real.sqrt v)) =
      Real.sqrt 2*C₃*(Real.sqrt v*defect D) := by
    rw [show (C₃*Real.sqrt (defect D))*(Real.sqrt (defect D)*(Real.sqrt 2*Real.sqrt v)) =
      Real.sqrt 2*C₃*(Real.sqrt v*(Real.sqrt (defect D))^2) by ring,Real.sq_sqrt hD]
  change farShellDisplacement D i m K.far ≤ 2*C₁*(v*defect D) +
    C₂*(b*integratedVariance D η) + 2*C₂*H*(b/(M*v)) + Real.sqrt 2*C₃*(Real.sqrt v*defect D) +
    8*C₄*Q+S+2*(D.ρ*∫ q, E q ∂η)
  rw [← hOldTerm,← hMixTerm]
  change farShellDisplacement D i m K.far ≤ _ at hBound
  linear_combination hBound+hFreshPrice+hOldPrice+hMixPrice+hCubePrice'+hSitePrice

end
end SKSharp
