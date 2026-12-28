module
public import UActualEarlyFarGeometry
public import UActualFarIntegral
public import UReleaseCurvature
import all SKUpper.Assemblies.III.SingleForkFarShellV2
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper SKUpper.Route
open scoped ENNReal Classical

namespace SKSharp
noncomputable section

open ActualRestoration (actualQuadraticCubeConstant)
open private farShell_radius_le farShell_logSize_ge_one from SKUpper.Assemblies.III.SingleForkFarShellV2
open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4

set_option maxHeartbeats 2200000

private theorem freeMass_le_one (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  rw [measureReal_def,freeMeasure,QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith only [D.floorRange.2])]
  linarith only [D.floorRange.1]

private theorem inverseSize_le_betaSq_over_clock (D : Trial) (hρ : 0 < D.ρ) :
    (D.N:ℝ)⁻¹ ≤ D.β^2/clockMass D.N D.β D.ρ := by
  have hN : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hM : 0 < clockMass D.N D.β D.ρ :=
    mul_pos hN (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)
  rw [inv_eq_one_div,div_le_div_iff₀ hN hM,one_mul]
  unfold clockMass fieldSpeed
  nlinarith only [mul_nonneg (mul_nonneg hN.le (sq_nonneg D.β)) (sub_nonneg.mpr D.timeRange.2)]

private theorem pairCubePrice_full_pad (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {X : ℝ} (hX : (∫ q, momentPower D q .overlap 3 ∂freeMeasure D) ≤ X) :
    (∫ q, pairCubePrice D q ∂freeMeasure D) ≤ X+8*D.β^2/clockMass D.N D.β D.ρ := by
  let : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let s := (2/(D.N:ℝ))^3
  have hs : 0 ≤ s := by unfold s; positivity
  have hpair : Integrable (pairCubePrice D) (freeMeasure D) :=
    SKSharp.RawTape.bounded_integrable _ (pairCubePrice_measurable D)
      (fun q => (pairCubePrice_bounds D hN q).1) (fun q => (pairCubePrice_bounds D hN q).2)
  have hInt : Integrable (fun q => momentPower D q .overlap 3) (freeMeasure D) := by
    have heq (q : Level) : momentPower D q .overlap 3 = pairCubePrice D q-s := by unfold pairCubePrice s; ring
    simp_rw [heq]
    exact hpair.sub (integrable_const s)
  have hN₁ : (1:ℝ) ≤ D.N := by exact_mod_cast (show 1 ≤ D.N by omega)
  have hN₀ : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have h0 : 0 ≤ (D.N:ℝ)⁻¹ := inv_nonneg.mpr hN₀.le
  have h1 : (D.N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN₁
  have hc : s ≤ 8*(D.N:ℝ)⁻¹ := calc
    _ = 8*((D.N:ℝ)⁻¹)^3 := by unfold s; rw [div_eq_mul_inv,mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((show (D.N:ℝ)⁻¹^3 = (D.N:ℝ)⁻¹^2*((D.N:ℝ)⁻¹) by ring).le.trans
        (mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1))) (by norm_num)
  have hpad : (freeMeasure D).real univ*s ≤ 8*D.β^2/clockMass D.N D.β D.ρ := (mul_le_of_le_one_left hs (freeMass_le_one D)).trans
    (hc.trans ((mul_le_mul_of_nonneg_left (inverseSize_le_betaSq_over_clock D hρ)
      (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by rw [mul_div_assoc])))
  unfold pairCubePrice
  change (∫ q, momentPower D q .overlap 3+s ∂freeMeasure D) ≤ _
  rw [integral_add hInt (integrable_const s),integral_const,smul_eq_mul]
  exact add_le_add hX hpad

theorem actualEarlyFarStationarity {β : ℝ} (hβ : 1 < β) {W : ℝ} (hW : 1 ≤ W) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
        let D := atProfile O μ
        ∀ K : Constants D.β, 1 ≤ K.far →
          ScalarFarStationarityWithEarlyCubesOn D K.far (W*pressureWidth D) C k := by
  obtain ⟨L,hL,getOdd⟩ := actualSingleForkOdd hβ
  obtain ⟨Ht,hHt,getThermal⟩ := closedMomentInputs.thermal.2 β (zero_lt_one.trans hβ)
  obtain ⟨W₀,B,hW₀,hB,getWidth⟩ := trialCenterCDFEnvelope hβ
  obtain ⟨Wc,Cc,hWc,hCc,getCube⟩ := trialCenterFullCube hβ
  let k := max Ht Cc
  have hk : 0 ≤ k := hHt.le.trans (le_max_left _ _)
  let C₁ := (singleForkOccupiedRowBound:ℝ)*(384*(β^4/8))
  let C₂ := (β^4/8)*(18396*L+44736)
  let C₃ := actualMixedCauchyConstant β
  let C₄ := actualQuadraticCubeConstant β+2*actualRawCubeConstant β
  have h₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have h₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have h₃ : 0 ≤ C₃ := by unfold C₃ actualMixedCauchyConstant; positivity
  have h₄ : 0 ≤ C₄ := by
    unfold C₄ actualQuadraticCubeConstant actualRawCubeConstant SKSharp.RawTape.rawStepConstant
    positivity
  let C := 2*C₁ + C₂ + 4*C₂*Ht*B*W₀ + Real.sqrt 2*C₃ +
    8*C₄*(Cc*Wc+8*β^2) + 80000*β^6 + 2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,k,hC,hk,?_⟩
  filter_upwards [getCube,eventually_ge_atTop 2] with n hCube hn
  intro ρ hρ hρ' O hO hOrd μ hPen D K hFar i m _
  let η := (freeMeasure D).restrict (farShell D i m K.far)
  have hN : 2 ≤ D.N := hO.1.symm ▸ hn
  have hN' : D.N = n := hO.1
  have hβ' : D.β = β := hO.2.1
  have hρD : hardStart D.N ≤ D.ρ := hO.1.symm ▸ hO.2.2.1.symm ▸ hρ
  have hρD' : D.ρ ≤ 1/2 := hO.2.2.1.symm ▸ hρ'
  obtain ⟨clock,mass⟩ := trialCenterClock O D hρD hN hρD' hPen
  have hTop : freeMeasure D {1} = 0 := trialCenterAtomless O D hρD hPen 1
  obtain ⟨Bind⟩ := actualSingleForkBinding D clock mass
  have hMoment : MomentTrial D :=
    ⟨hN,hβ'.symm ▸ hβ,clock.1.1,(native.slope.1 D (trialCenter O) hPen).2⟩
  have hTh := (getThermal D hβ' hMoment).1
  have hLog := farShell_logSize_ge_one D.N
  let ell := logSize D.N^k
  have hEll : 1 ≤ ell := Real.one_le_rpow hLog hk
  have hLogTh : logSize D.N^Ht ≤ ell := Real.rpow_le_rpow_of_exponent_le hLog (le_max_left _ _)
  have hLogCu : logSize D.N^Cc ≤ ell := Real.rpow_le_rpow_of_exponent_le hLog (le_max_right _ _)
  let H := Ht*logSize D.N^Ht
  have hH : 0 ≤ H := mul_nonneg hHt.le (Real.rpow_nonneg (zero_le_one.trans hLog) _)
  have hTh' (q : Level) (hq : q ∈ freeSupport D) :
      physicalThermalSquare D q ≤ H/(clockMass D.N D.β D.ρ*cdf D q^2) :=
    (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans (hTh q hq)
  have hOdd := getOdd D hβ' hN clock mass Bind.source
  have hMajor := actualFarIntegral_majorant hN clock mass Bind hTop K hFar i m hL hH hOdd hTh'
  let v := bandValue D.s i
  let b := farRadius m
  let M := clockMass D.N D.β D.ρ
  let P := pressureWidth D
  let Δ := W*P
  let T := (1+Δ/v)/M
  let X := farShellError D i m K.far Δ + Real.sqrt v*paddedDefect D+Δ/(M*D.s)+
    b*integratedVariance D η
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) clock.1.1)
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hD := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
    (oldTime D) (oldTimeBound D)
  have hPad : 0 ≤ paddedDefect D := add_nonneg hD (sq_nonneg _)
  have hPad' : defect D ≤ paddedDefect D := le_add_of_nonneg_right (sq_nonneg _)
  have hP : 0 ≤ P := by
    unfold P pressureWidth pressureBudget
    positivity [clock.1.1]
  have hΔ : 0 ≤ Δ := mul_nonneg (zero_le_one.trans hW) hP
  have hb : 0 ≤ b := by unfold b farRadius; positivity
  have hE : 0 ≤ D.ρ * ∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η :=
    mul_nonneg D.timeRange.1 (integral_nonneg fun _ => abs_nonneg _)
  have hV : 0 ≤ b*integratedVariance D η :=
    mul_nonneg hb (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  have hT : 0 ≤ T := div_nonneg (by positivity) hM.le
  have hY : 0 ≤ Δ/(M*D.s) := div_nonneg hΔ (mul_nonneg hM.le D.floorRange.1.le)
  have hS : 0 ≤ Real.sqrt v*paddedDefect D := mul_nonneg (Real.sqrt_nonneg v) hPad
  have hXEq : X = v*paddedDefect D+T+D.ρ*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η)+
      Real.sqrt v*paddedDefect D+Δ/(M*D.s)+b*integratedVariance D η := rfl
  have hVP : 0 ≤ v*paddedDefect D := mul_nonneg hv.le hPad
  have hX : 0 ≤ X := by linarith only [hXEq,hVP,hT,hE,hS,hY,hV]
  have hXT : T ≤ X := by linarith only [hXEq,hVP,hE,hS,hY,hV]
  have hXE : D.ρ * ∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η ≤ X := by
    linarith only [hXEq,hVP,hT,hS,hY,hV]
  have hXV : b*integratedVariance D η ≤ X := by linarith only [hXEq,hVP,hT,hE,hS,hY]
  have hXVP : v*defect D ≤ X := (mul_le_mul_of_nonneg_left hPad' hv.le).trans
    (by linarith only [hXEq,hT,hE,hS,hY,hV])
  have hXRoot : Real.sqrt v*defect D ≤ X := (mul_le_mul_of_nonneg_left hPad' (Real.sqrt_nonneg _)).trans
    (by linarith only [hXEq,hVP,hT,hE,hY,hV])
  have hTY : 1/M+Δ/(M*D.s) ≤ X := by
    have hOne : 1/M ≤ T := div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg hΔ hv.le)) hM.le
    linarith only [hXEq,hVP,hE,hS,hV,hOne]
  have hXM : 1/M ≤ X := (le_add_of_nonneg_right hY).trans hTY
  have hXell : X ≤ ell*X := le_mul_of_one_le_left hX hEll
  change farShellDisplacement D i m K.far ≤ C*ell*X
  by_cases hJ : (farShell D i m K.far).Nonempty
  · obtain ⟨q,hq⟩ := hJ
    obtain ⟨_,hWidths⟩ := getWidth n hn ρ hρ hρ' O hO hOrd μ hPen
    have hRadius := farShell_radius_le D i m K.far (W₀*P) B mass hWidths (zero_le_one.trans hB) hq
    have hWidth₀ : W₀*P ≤ W₀*Δ := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP hW) (zero_le_one.trans hW₀)
    have hBv : 2*v ≤ W₀*(2*v) := le_mul_of_one_le_left (by positivity) hW₀
    have hRadius' : b ≤ 2*B*W₀*(v+Δ) := hRadius.trans (by
      have hAdd : 2*v+W₀*P ≤ 2*W₀*(v+Δ) := by
        nlinarith only [hWidth₀,hBv,mul_nonneg (zero_le_one.trans hW₀) hΔ]
      exact (mul_le_mul_of_nonneg_left hAdd (zero_le_one.trans hB)).trans_eq (by ring))
    have hRadiusT : b/(M*v) ≤ 2*B*W₀*T := (div_le_div_of_nonneg_right hRadius' (mul_pos hM hv).le).trans_eq
      (by unfold T; field_simp [hM.ne',hv.ne'])
    have hCT : 2*C₂*H*(b/(M*v)) ≤ (4*C₂*Ht*B*W₀)*(ell*X) := by
      calc
        _ ≤ 2*C₂*H*(2*B*W₀*X) := mul_le_mul_of_nonneg_left
          (hRadiusT.trans (mul_le_mul_of_nonneg_left hXT (by positivity))) (by positivity)
        _ ≤ 2*C₂*(Ht*ell)*(2*B*W₀*X) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hLogTh hHt.le) (by positivity)) (by positivity)
        _ = _ := by ring
    have hCwidth : Wc*P ≤ Wc*Δ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hP hW) (zero_le_one.trans hWc)
    have hCwidth' : (1+Wc*P/D.s)/M ≤ Wc*(1/M+Δ/(M*D.s)) := by
      have h := div_le_div_of_nonneg_right hCwidth D.floorRange.1.le
      have hh : 1+Wc*P/D.s ≤ Wc*(1+Δ/D.s) := by
        rw [mul_add,mul_one,← mul_div_assoc]
        linarith only [h,hWc]
      exact (div_le_div_of_nonneg_right hh hM.le).trans_eq
        (by field_simp [hM.ne',D.floorRange.1.ne'])
    have hCfull := (hCube ρ hρ hρ' O hO hOrd μ hPen .overlap).1
    rw [← hN'] at hCfull
    have hCfull' : (∫ q, momentPower D q .overlap 3 ∂freeMeasure D) ≤ (Cc*Wc)*(ell*X) := by
      calc
        _ ≤ Cc*logSize D.N^Cc*((1+Wc*P/D.s)/M) := hCfull.trans_eq (by ring)
        _ ≤ Cc*logSize D.N^Cc*(Wc*X) := mul_le_mul_of_nonneg_left
          (hCwidth'.trans (mul_le_mul_of_nonneg_left hTY (zero_le_one.trans hWc))) (by positivity)
        _ ≤ Cc*ell*(Wc*X) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLogCu hCc.le) (by positivity)
        _ = _ := by ring
    have hβSq : 8*D.β^2/M ≤ (8*β^2)*(ell*X) := by
      rw [hβ',div_eq_mul_inv,← one_div M]
      exact mul_le_mul_of_nonneg_left (hXM.trans hXell) (by positivity)
    have hCpad := pairCubePrice_full_pad D hN clock.1.1 hCfull'
    have hCU : 8*C₄*(∫ q, pairCubePrice D q ∂freeMeasure D) ≤ 8*C₄*(Cc*Wc+8*β^2)*(ell*X) := by
      have hh := mul_le_mul_of_nonneg_left (hCpad.trans (add_le_add_right hβSq _))
        (show 0 ≤ 8*C₄ by positivity)
      exact hh.trans_eq (by ring)
    have hCS : 80000*D.β^4/(D.N:ℝ) ≤ 80000*β^6*(ell*X) := by
      rw [div_eq_mul_inv,hβ']
      have hh := (inverseSize_le_betaSq_over_clock D clock.1.1)
      change (D.N:ℝ)⁻¹ ≤ D.β^2/M at hh
      rw [hβ',div_eq_mul_inv,← one_div M] at hh
      calc
        _ ≤ 80000*β^4*(β^2*(1/M)) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ ≤ 80000*β^4*(β^2*(ell*X)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hXM.trans hXell) (sq_nonneg _)) (by positivity)
        _ = _ := by ring
    have hCF := mul_le_mul_of_nonneg_left (hXVP.trans hXell) (show 0 ≤ 2*C₁ by positivity)
    have hCV := mul_le_mul_of_nonneg_left (hXV.trans hXell) h₂
    have hCM := mul_le_mul_of_nonneg_left (hXRoot.trans hXell) (show 0 ≤ Real.sqrt 2*C₃ by positivity)
    have hCE := mul_le_mul_of_nonneg_left (hXE.trans hXell) (show 0 ≤ (2:ℝ) by norm_num)
    have hSource : |sourcePrefactor D false| ≤ β^4/8 := by
      simpa only [hβ'] using sourcePrefactor_bound D
    dsimp only at hMajor
    change farShellDisplacement D i m K.far ≤
      2*((singleForkOccupiedRowBound:ℝ)*(384*|sourcePrefactor D false|))*(v*defect D) +
      ((D.β^4/8)*(18396*L+44736))*(b*integratedVariance D η) +
      2*((D.β^4/8)*(18396*L+44736))*H*(b/(M*v)) +
      Real.sqrt 2*actualMixedCauchyConstant D.β*(Real.sqrt v*defect D) +
      8*(actualQuadraticCubeConstant D.β+2*actualRawCubeConstant D.β)*
        (∫ q, pairCubePrice D q ∂freeMeasure D) +
      80000*D.β^4/(D.N:ℝ) + 2*(D.ρ*∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η) at hMajor
    have hFprice : 2*((singleForkOccupiedRowBound:ℝ)*(384*|sourcePrefactor D false|))*(v*defect D) ≤
        2*C₁*(v*defect D) := by
      unfold C₁
      gcongr
    have hC₂' : (D.β^4/8)*(18396*L+44736) = C₂ := by unfold C₂; rw [hβ']
    have hC₃' : actualMixedCauchyConstant D.β = C₃ := by unfold C₃; rw [hβ']
    have hC₄' : actualQuadraticCubeConstant D.β+2*actualRawCubeConstant D.β = C₄ := by unfold C₄; rw [hβ']
    rw [hC₂',hC₃',hC₄'] at hMajor
    change _ ≤ _ + C₂*(b*integratedVariance D η) + 2*C₂*H*(b/(M*v)) +
      Real.sqrt 2*C₃*(Real.sqrt v*defect D) +
      8*C₄*(∫ q, pairCubePrice D q ∂freeMeasure D) +
      80000*D.β^4/(D.N:ℝ) + 2*(D.ρ*∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η) at hMajor
    unfold C
    linear_combination hMajor+hFprice+hCF+hCV+hCT+hCM+hCU+hCS+hCE
  · rw [farShellDisplacement,not_nonempty_iff_eq_empty.mp hJ,Measure.restrict_empty,integral_zero_measure]
    positivity

theorem actualEarlyFar {β : ℝ} (hβ : 1 < β) :
    ∃ f : ℝ, 1 ≤ f ∧ ∀ K : Constants β, f ≤ K.far →
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ scheduledTilt n →
        ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)) →
        ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
        ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
          let D := atProfile O μ
          ρ*integratedVariance D ((freeMeasure D).restrict (farLevels D K.far)) ≤
            pressureBudget n*(ρ/hardStart n)^(-(1/10000:ℝ))*(defectRatio D)^(2/9:ℝ) := by
  obtain ⟨W,f,hW,hf,hRecv⟩ := actualFar_from_early_cubic_stationarity actualCurvature hβ
  obtain ⟨C,k,hC,hk,hSt⟩ := actualEarlyFarStationarity hβ hW
  let hT : Tendsto scheduledTilt atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4/25)).comp tendsto_natCast_atTop_atTop
  refine ⟨f,hf,?_⟩
  intro K hK
  filter_upwards [hRecv K hK C k hC hk,hSt,hT.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hr hs ht
  intro ρ hρ htρ hEarly O hO hOrd μ hp
  apply hr ρ hρ htρ hEarly O hO hOrd μ hp
  have hDB : O.β = β := hO.2.1
  subst β
  exact hs ρ hρ (htρ.trans ht.le) O hO hOrd μ hp K (hf.trans hK)

end
end SKSharp
