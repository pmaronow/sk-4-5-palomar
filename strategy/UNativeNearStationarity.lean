module
public import UReleaseFar
public import UActualNearMean
import all SKUpper.Assemblies.III.SingleForkNearCurvatureV2
import all SKUpper.Assemblies.III.SingleForkFarShellV2
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper
open scoped ENNReal Classical

namespace SKSharp
noncomputable section

open private totalVariation_toSignedMeasure ae_prescribedOriginal_on_mask
  from SKUpper.Assemblies.III.SingleForkNearCurvatureV2
open private farShell_site_le farShell_logSize_ge_one farShell_comparisonWidth_nonneg
  from SKUpper.Assemblies.III.SingleForkFarShellV2

set_option maxHeartbeats 1600000

theorem nativeNearStationarity_priceOn {β : ℝ} (hβ : 1 < β) (K : Constants β)
    (tag : TrialClass) (hTag : tag ≠ .ordinary)
    (hScalar : ∀ (D : Trial) (hDB : D.β = β), SectionFive D (hDB.symm ▸ K) tag →
      ActualTaggedScalarOn D) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (hDB : D.β = β), N₀ ≤ D.N →
        SectionFive D (hDB.symm ▸ K) tag →
        ∃ P : Level → ℝ, Measurable P ∧
          (∀ w : Level, ENNReal.ofReal |P w| + eVariationOn P univ ≤
            ENNReal.ofReal (C*logSize D.N^k*paddedDefect D)) ∧
          ∀ (i : ℕ) (J : Set Level) (b : ℝ), MeasurableSet J → 0 ≤ b →
            J ⊆ hardNear D i K.far ∩ physicalInterior →
            (∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b) →
            let η := (freeMeasure D).restrict J
            let d := fun q => scalarDisplacement D (varianceMap D q)-P (varianceMap D q)
            let v := bandValue D.s i
            let M := clockMass D.N D.β D.ρ
            let Δ := comparisonWidth D tag 1 1
            Integrable d η ∧
              (∫ q, |d q| ∂η) ≤ C*logSize D.N^k*
                ((1+Δ/v)/M + b*integratedVariance D η +
                  D.ρ*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η)) := by
  let rel := nativeFarInputs
  obtain ⟨Cp,kp,hCp,hkp,Np,getP⟩ := rel.corrector β hβ
  obtain ⟨Cm,km,hCm,hkm,Nm,getMix⟩ := rel.mixed β hβ
  obtain ⟨Cs,hCs,getResponse⟩ := rel.response β hβ
  obtain ⟨B₄,hB₄,Nr,getFourth⟩ := rel.remainder.1 β 1 hβ le_rfl
  obtain ⟨Cr,hCr,getRem⟩ := rel.remainder.2 β 1 B₄ 1 hβ le_rfl hB₄ zero_lt_one
  obtain ⟨L,hL,getOdd⟩ := actualSingleForkOdd hβ
  obtain ⟨Ht,hHt,getThermal⟩ := closedMomentInputs.thermal.2 β (zero_lt_one.trans hβ)
  let Ct := (β^4/8)*(9198*L*K.far+22368)*Ht
  have hFar : 0 < K.far := K.positive.2.2.1
  have hCt : 0 ≤ Ct := by unfold Ct; positivity
  let k := max kp (max km (max Cr Ht))
  have hk : 0 ≤ k := hkp.trans (le_max_left _ _)
  let C := Cp+Cm+Cr+Ct+Cs*β^2+3
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,k,hC,hk,max Np (max Nm Nr),?_⟩
  intro D hDB hN hFive
  let K' : Constants D.β := hDB.symm ▸ K
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (hTag rfl).elim
    | hard => exact rel.transport D K' .hard hFive
    | middle => exact rel.transport D K' .middle hFive
  obtain ⟨B,P,hP,hRead,hBV⟩ := getP D K' tag hDB.symm (by omega) hTag hFive
  have hLog := farShell_logSize_ge_one D.N
  let ell := logSize D.N^k
  have hEll := Real.one_le_rpow hLog hk
  have hEll₀ := zero_le_one.trans hEll
  have hD : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val
    D.s D.β (oldTime D) (oldTimeBound D)
  have hPad : 0 ≤ paddedDefect D := add_nonneg hD (sq_nonneg _)
  have hKp : logSize D.N^kp ≤ ell := Real.rpow_le_rpow_of_exponent_le hLog (le_max_left _ _)
  have hKm : logSize D.N^km ≤ ell := Real.rpow_le_rpow_of_exponent_le hLog
    ((le_max_left _ _).trans (le_max_right _ _))
  have hKr : logSize D.N^Cr ≤ ell := Real.rpow_le_rpow_of_exponent_le hLog
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hKt : logSize D.N^Ht ≤ ell := Real.rpow_le_rpow_of_exponent_le hLog
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hLeftBound : Cp*logSize D.N^kp ≤ C*ell := by
    have hCp' : Cp ≤ C := by unfold C; linarith only [hCm,hCr,hCt,mul_nonneg hCs.le (sq_nonneg β)]
    exact mul_le_mul hCp' hKp (Real.rpow_nonneg (zero_le_one.trans hLog) _) hC.le
  refine ⟨P,hP,fun w => (hBV w).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hLeftBound hPad)),?_⟩
  intro i J b hJ hb hNear hCurv
  let η := (freeMeasure D).restrict J
  let v := bandValue D.s i
  let Δ := comparisonWidth D tag 1 1
  let M := clockMass D.N D.β D.ρ
  let T := (1+Δ/v)/M
  let V := b*integratedVariance D η
  let E := D.ρ*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η)
  let X := T+V+E
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) clock.1.1)
  have hΔ : 0 ≤ Δ := farShell_comparisonWidth_nonneg D tag le_rfl
  have hT : 0 ≤ T := div_nonneg (by positivity) hM.le
  have hInv : 1/M ≤ T := div_le_div_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hΔ hv.le)) hM.le
  have hV : 0 ≤ V := mul_nonneg hb (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  have hE : 0 ≤ E := mul_nonneg clock.1.1.le (integral_nonneg fun _ => abs_nonneg _)
  have hX : 0 ≤ X := add_nonneg (add_nonneg hT hV) hE
  have hTX : T ≤ X := by unfold X; linarith only [hV,hE]
  have hVX : V ≤ X := by unfold X; linarith only [hT,hE]
  have hEX : E ≤ X := by unfold X; linarith only [hT,hV]
  have hXell : X ≤ ell*X := le_mul_of_one_le_left hX hEll
  have hSub : J ⊆ cdfBand D i ∩ physicalInterior := fun q hq => ⟨(hNear hq).1.1,(hNear hq).2⟩
  have hMoment := singleForkMomentTrial_of_penalizedSlope native.slope.1 D K' tag hTag hFive
  have hTBound := (getThermal D hDB hMoment).2 v hv
  have hPhi (q : Level) (hq : q ∈ J) : (varianceMap D q : ℝ) ≤ K.far*v := (hNear hq).1.2
  have hOdd (q : Level) (hq : q < 1) :=
    getOdd D hDB hFive.2.1 clock mass B.source q hq
  obtain ⟨hTInt,hTPrice⟩ := actualNearThermal_price clock mass B i hJ hFar.le hL hSub hPhi hOdd hTBound
  obtain ⟨hMInt,hMPrice⟩ := getMix D K' tag hDB.symm (by omega) hTag hFive B.source i J hJ hSub
  have hDom : sourceTestDomain D K' tag := ⟨hFive.1,hFive.2.1,hFive⟩
  have hFourth := getFourth D K' tag hDB hDom (by omega) (Or.inl hTag)
  let : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let : IsFiniteMeasure η := by unfold η; infer_instance
  let Λ := η.toSignedMeasure
  have hΛ : Λ.totalVariation = η := totalVariation_toSignedMeasure η
  have hPres : ∀ᵐ p ∂Λ.totalVariation, prescribedOriginal D p := by
    rw [hΛ]
    exact ae_prescribedOriginal_on_mask hJ hSub
  have hBand : Λ.totalVariation ≤ ENNReal.ofReal 1 • TaylorBandRestriction D i := by
    rw [hΛ,ENNReal.ofReal_one,one_smul,TaylorBandRestriction]
    exact Measure.restrict_mono hSub le_rfl
  obtain ⟨hRInt,hRPrice,_⟩ := getRem D K' tag hDB hDom hFourth i Λ hPres hBand
  rw [hΛ] at hRInt hRPrice
  have hResponse (q : Level) (hq : prescribedOriginal D q) := (getResponse D K' tag hDB hDom q hq).2
  obtain ⟨hI,hPrice⟩ := actualNearMean_price hFive.2.1 clock mass B (hScalar D hDB hFive)
    hJ (fun q hq => (hSub hq).2) hb hCs.le P hP hRead hCurv hResponse hMInt hTInt hRInt
  refine ⟨hI,hPrice.trans ?_⟩
  have hPaid (a : ℝ) (ha : 0 ≤ a) (j : ℝ) (hj : logSize D.N^j ≤ ell) :
      a*logSize D.N^j/M ≤ a*ell*X := by
    have hj₀ : 0 ≤ logSize D.N^j := Real.rpow_nonneg (zero_le_one.trans hLog) _
    rw [div_eq_mul_inv,← one_div M]
    calc
      _ ≤ (a*ell)*(1/M) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj ha) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hInv.trans hTX) (mul_nonneg ha hEll₀)
  have hm := hMPrice.trans (hPaid Cm hCm.le km hKm)
  have ht : (∫ q, |B.source.bothOriginal q-B.source.taggedPrefix q| ∂η) ≤ Ct*ell*X := by
    refine hTPrice.trans ?_
    have hEq : (D.β^4/8)*(9198*L*K.far+22368)*(Ht*logSize D.N^Ht)/M =
        Ct*logSize D.N^Ht/M := by unfold Ct; rw [hDB]; ring
    rw [hEq]
    exact hPaid Ct hCt Ht hKt
  have hr : (∫ q, |signedHigherRemainder D .oneOriginal q q| ∂η) ≤ Cr*ell*X :=
    hRPrice.trans (by
      rw [show TaylorScalePrice D tag .oneOriginal i 1 = T by simp [TaylorScalePrice,T,v,Δ,M]]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hKr hCr.le) hTX hT (mul_nonneg hCr.le hEll₀))
  have hSite : Cs/(D.N:ℝ) ≤ (Cs*β^2)*ell*X := calc
    _ ≤ Cs*D.β^2*T := farShell_site_le D hCs.le hv.le hΔ hM
    _ ≤ _ := by
      rw [hDB]
      exact (mul_le_mul_of_nonneg_left (hTX.trans hXell) (mul_nonneg hCs.le (sq_nonneg β))).trans_eq
        (by ring)
  have hTagged : (b/2)*integratedVariance D η ≤ ell*X := by
    rw [show (b/2)*integratedVariance D η = V/2 by unfold V; ring]
    linarith only [hV,hVX,hXell]
  have hMis : (2*D.ρ)*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η) ≤ 2*ell*X := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hEX.trans hXell) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  change _ ≤ C*ell*X
  unfold C
  have hNn := mul_nonneg (mul_nonneg hCp.le hEll₀) hX
  linear_combination hm+ht+hr+hSite+hTagged+hMis+hNn

theorem nativeNearStationarity_price {β : ℝ} (hβ : 1 < β) (K : Constants β)
    (hScalar : ∀ (D : Trial) (hDB : D.β = β), SectionFive D (hDB.symm ▸ K) .middle →
      ActualTaggedScalarOn D) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (hDB : D.β = β), N₀ ≤ D.N →
        SectionFive D (hDB.symm ▸ K) .middle →
        ∃ P : Level → ℝ, Measurable P ∧
          (∀ w : Level, ENNReal.ofReal |P w| + eVariationOn P univ ≤
            ENNReal.ofReal (C*logSize D.N^k*paddedDefect D)) ∧
          ∀ (i : ℕ) (J : Set Level) (b : ℝ), MeasurableSet J → 0 ≤ b →
            J ⊆ hardNear D i K.far ∩ physicalInterior →
            (∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b) →
            let η := (freeMeasure D).restrict J
            let d := fun q => scalarDisplacement D (varianceMap D q)-P (varianceMap D q)
            let v := bandValue D.s i
            let M := clockMass D.N D.β D.ρ
            let Δ := comparisonWidth D .middle 1 1
            Integrable d η ∧
              (∫ q, |d q| ∂η) ≤ C*logSize D.N^k*
                ((1+Δ/v)/M + b*integratedVariance D η +
                  D.ρ*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η)) :=
  nativeNearStationarity_priceOn hβ K .middle (by intro h; cases h) hScalar

end
end SKSharp
