module
public import UFarGeometry
public import SKUpper.Assemblies.IV.FiniteIntervalFamilyPrice
public import SKUpper.W.K_IV_4_2b_eac6d5fc0e16.Main
public import SKUpper.W.K_IV_4_2c_db983c8d5c23.Main
import all UFarActual
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Filter Set SKUpper
open scoped BigOperators ENNReal Topology

namespace SKSharp
noncomputable section

open private radius_rpow farClockMass from UFarActual
open private bandMass lowRestrictedVariance from LowBands

private theorem nativeFarSpeed (D : Trial) (hn : 2 ≤ D.N) :
    scalarSpeed D ∈ Icc (D.β^2/2) (D.β^2) := by
  have hN : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hN2 : (2:ℝ) ≤ D.N := by exact_mod_cast hn
  have he : scalarSpeed D = D.β^2 * (1-(1-D.ρ)/(D.N:ℝ)) := by
    unfold scalarSpeed incidentVariance fieldSpeed oldTime
    field_simp [hN.ne']
    ring
  rw [he]
  have ht := D.timeRange
  have hHi : (1-D.ρ)/(D.N:ℝ) ≤ 1/2 := (div_le_iff₀ hN).2 (by linarith only [ht.1,hN2])
  have hLo : 0 ≤ (1-D.ρ)/(D.N:ℝ) := div_nonneg (sub_nonneg.mpr ht.2) hN.le
  exact ⟨by nlinarith only [mul_nonneg (sq_nonneg D.β) (sub_nonneg.mpr hHi)],
    by nlinarith only [mul_nonneg (sq_nonneg D.β) hLo]⟩

private theorem nativeFarBase (D : Trial) (hβ : 1 < D.β) (hρ : hardStart D.N ≤ D.ρ) :
    0 < baseDefect D.N D.β D.ρ ∧
      baseDefect D.N D.β D.ρ ≤ (radius D.N)^2 ∧
      pressureBudget D.N / D.ρ ≤ (radius D.N)^2 := by
  have hr := radius_pos D.positiveSize
  have hs : 0 < hardStart D.N := sq_pos_of_pos hr
  have hρ' := hs.trans_le hρ
  have hM := farClockMass D.positiveSize hβ hρ'
  have hM0 : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    have hn := Nat.cast_pos (α := ℝ).mpr D.positiveSize
    have hb := D.positiveBeta
    positivity
  have h : (radius D.N)^(-(3:ℝ)) ≤ clockMass D.N D.β D.ρ :=
    (le_mul_of_one_le_right (Real.rpow_nonneg hr.le _) ((one_le_div hs).2 hρ)).trans hM
  refine ⟨Real.rpow_pos_of_pos hM0 _, ?_, ?_⟩
  · unfold baseDefect
    exact (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr _) h (by norm_num)).trans_eq (by
      rw [← Real.rpow_mul hr.le]
      norm_num)
  · apply (div_le_iff₀ hρ').2
    change (radius D.N)^4 ≤ (radius D.N)^2 * D.ρ
    calc
      _ = (radius D.N)^2 * hardStart D.N := by change _ = (radius D.N)^2 * (radius D.N)^2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hρ (sq_nonneg _)

private theorem middleWidthBudget_eq (D : Trial) (K : Constants D.β) (hρ : 0 < D.ρ) :
    middleDefectBudget D K = K.defectFactor * (pressureBudget D.N / D.ρ + defect D) := by
  unfold middleDefectBudget defectRatio
  have hP : 0 < pressureBudget D.N := pow_pos (radius_pos D.positiveSize) 4
  field_simp

private theorem nativeRampBounds (D : Trial) (hρ : hardStart D.N ≤ D.ρ) :
    rampWeight D.N ≤ radius D.N * (D.ρ/hardStart D.N)^(-(253/250:ℝ)) ∧
    rampWeight D.N = (radius D.N)^(15:ℝ) := by
  have hn0 : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hn1 : 1 ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
  have hA := (centerScales D hρ)
  constructor
  · calc
      _ ≤ radius D.N * (D.N:ℝ)^(-(253/250:ℝ)) := by
        unfold radius rampWeight
        rw [← Real.rpow_add hn0]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (zero_lt_one.trans_le hA.1) hA.2.1 (by norm_num)) (radius_pos D.positiveSize).le
  · unfold rampWeight
    rw [radius_rpow D.positiveSize]
    norm_num

theorem nativeMiddleFar_of_estimates
    (hStat : SingleForkStationarityFarShellParityStatement)
    (hWidth : CommonRootWidthStatement) (hTransport : VarianceMapTransportStatement)
    (hCurv : ActualCurvatureV2Statement) (hTrial : MiddleTrialConstructionStatement)
    {β : ℝ} (hβ : 1 < β) :
    ∃ f b : ℝ, 1 ≤ f ∧ 0 < b ∧
      ∀ K : Constants β, f ≤ K.far → b ≤ K.defectFactor →
      ∀ᶠ n : ℕ in atTop, ∀ (D : Trial) (_hN : D.N = n) (hDB : D.β = β),
        SectionFive D (hDB.symm ▸ K) .middle →
        D.ρ * integratedVariance D ((freeMeasure D).restrict (farLevels D K.far)) ≤
          pressureBudget n * (D.ρ/hardStart n)^(-(1/10000:ℝ)) * (defectRatio D)^(2/9:ℝ) := by
  obtain ⟨CΔ,B,W,_,Bd,hCΔ,hB,hW,_,hBd,_,width⟩ := hWidth β hβ
  obtain ⟨f₀,hf₀,getStat⟩ := hStat β hβ
  obtain ⟨Cst,kst,hCst,hkst,Nst,station⟩ := getStat CΔ hCΔ
  obtain ⟨q,hq,_,c₀,C₀,hc₀,hC₀,lower⟩ := hCurv.2.2.2.1 β hβ
  obtain ⟨Cd,hCd,getDef⟩ := hTrial.2.1 β hβ
  let R := min (q/2) (1/(64*β^2))
  have hR : 0 < R := lt_min (by linarith only [hq.1]) (by positivity)
  have hR1 : R < 1 := (min_le_left ..).trans_lt (by linarith only [hq.2])
  let f := 2 + f₀ + 4*B + 6*C₀/c₀
  let b := Cd + Bd
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hfc₀ : 0 < 6*C₀/c₀ := div_pos (mul_pos (by norm_num) hC₀) hc₀
  refine ⟨f,b,by dsimp [f]; linarith only [hf₀,hB,hfc₀],
    add_pos hCd hBd, ?_⟩
  intro K hF hBudget
  have hF2 : 2 ≤ K.far := by
    refine le_trans ?_ hF
    dsimp [f]
    linarith only [hf₀,hB,hfc₀]
  have hFB : 4*B ≤ K.far := by
    refine le_trans ?_ hF
    dsimp [f]
    linarith only [hf₀,hfc₀]
  have hFC : 6*C₀ ≤ c₀*K.far := by
    rw [mul_comm c₀]
    exact (div_le_iff₀ hc₀).mp ((show 6*C₀/c₀ ≤ f by dsimp [f]; linarith only [hf₀,hB]).trans hF)
  have hFs : f₀ ≤ K.far := by
    refine le_trans ?_ hF
    dsimp [f]
    linarith only [hB,hfc₀]
  have hBdK : Bd ≤ K.defectFactor := (le_add_of_nonneg_left hCd.le).trans hBudget
  have hCdK : Cd ≤ K.defectFactor := (le_add_of_nonneg_right hBd.le).trans hBudget
  have hFamily := completeShellPriceFiniteIntervalFamily_of_deps lowRestrictedVariance native.slope hTransport
  obtain ⟨Ci,hCi,ki,hki,Ni,getInt⟩ := hFamily β K hβ
  have hBalancer := SKUpper.W.K_IV_4_2c_db983c8d5c23.main
    SKUpper.W.K_IV_4_2b_eac6d5fc0e16.main
  obtain ⟨Cbal,hCbal,kbal,hkbal,price⟩ :=
    hBalancer (c₀/6) Ci ki Cst kst (by positivity) hCi hki hCst hkst
  let Cw := CΔ*W*(K.defectFactor)^(1/5:ℝ)
  have hCw : 0 < Cw := by
    dsimp [Cw]
    have hK : 0 < K.defectFactor := K.positive.2.2.2.2.2.2.2.2.1
    positivity
  let c := 1 + β + 2*B*Cw
  have hc : 1 ≤ c := by dsimp [c]; nlinarith only [hβ,mul_pos hB' hCw]
  have hcβ : β ≤ c := by dsimp [c]; nlinarith only [mul_pos hB' hCw]
  have hcW : 2*B*Cw ≤ c := by dsimp [c]; linarith only [hβ]
  let A₀ := 2*B*Cw*(1+Cd)^(1/5:ℝ)
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  obtain ⟨Nsmall,small⟩ := native.decay CΔ (2/25) (R/A₀)
    (zero_le_one.trans hCΔ) (by norm_num) (div_pos hR hA₀)
  let F := 7*Cbal*c^3
  have hF0 : 0 < F := by dsimp [F]; positivity
  filter_upwards [eventually_ge_atTop (max Nsmall (max Ni Nst)),
    farVariance_sum_eventually hF0 (add_nonneg hkbal (zero_le_one.trans hCΔ))]
    with n hn hSum
  intro D hND hDB hFive
  subst n
  subst β
  have hSt : Standing K D.N := hFive.2.2.1
  have hWin := hFive.2.2.2.1
  have hs : D.s = scheduledFloor D.N D.β := hFive.2.2.2.2.1
  have hρ0 : hardStart D.N ≤ D.ρ := hSt.2.2.2.1.le.trans hWin.1
  have hρ : 0 < D.ρ := (sq_pos_of_pos (radius_pos D.positiveSize)).trans_le hρ0
  have hρ1 : D.ρ ≤ 1 := hWin.2.trans (hSt.2.2.2.2.2.1.trans (by norm_num))
  have hsN : (D.N:ℝ)⁻¹ ≤ D.s := hs.symm ▸ hSt.2.2.2.2.2.2.2.2.2.2.2
  have hn1 : 1 ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
  have ht : D.ρ ≤ scheduledTilt D.N :=
    hWin.2.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  let Δ := comparisonWidth D .middle CΔ CΔ
  let L := logSize D.N ^ CΔ
  have hL : 1 ≤ L := Real.one_le_rpow
    (le_add_of_nonneg_right (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) D.N])))
    (zero_le_one.trans hCΔ)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  obtain ⟨hΔinv,hCDFWidth,_,hWidthMiddle,_⟩ := width D K rfl .middle hFive
  have hΔ : 0 ≤ Δ := (inv_nonneg.mpr (Nat.cast_nonneg _)).trans hΔinv
  have hScale : Δ ≤ Cw*L*pressureWidth D := by
    have hU := (hWidthMiddle rfl).2 hBdK
    change CΔ*L*uninflatedWidth D ≤ _
    refine (mul_le_mul_of_nonneg_left hU (by positivity)).trans_eq ?_
    rw [middleWidthBudget_eq D K hρ, Real.mul_rpow K.positive.2.2.2.2.2.2.2.2.1.le]
    · unfold Cw pressureWidth
      ring
    · have hDef := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
        D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
      have hP : 0 ≤ pressureBudget D.N := by unfold pressureBudget; positivity
      exact add_nonneg (div_nonneg hP hρ.le) hDef
  obtain ⟨hBase,hBaseLe,hPLe⟩ := nativeFarBase D hβ hρ0
  have hMiddleWindow : MiddleWindow D K := ⟨hSt,hs,hWin⟩
  have hDefPair := (getDef D K rfl hCdK hMiddleWindow hFive.2.2.2.2).2.1
  have hPosEx : 0 ≤ scalarExcess D.β D.profile.val := by
    rw [scalarExcess, ← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal _ _ _)
  have hDefLe : defect D ≤ Cd * (radius D.N)^2 :=
    (by linarith only [hDefPair,hPosEx] : defect D ≤ Cd * baseDefect D.N D.β D.ρ).trans
      (mul_le_mul_of_nonneg_left hBaseLe hCd.le)
  have hDef0 := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hP : 0 ≤ pressureBudget D.N := by unfold pressureBudget; positivity
  have hCoarse : pressureWidth D ≤ (1+Cd)^(1/5:ℝ)*(D.N:ℝ)^(-(2/25:ℝ)) := by
    unfold pressureWidth
    have he : (radius D.N)^2 + Cd*(radius D.N)^2 = (1+Cd)*(radius D.N)^2 := by ring
    refine (Real.rpow_le_rpow (add_nonneg (div_nonneg hP hρ.le) hDef0)
      ((add_le_add hPLe hDefLe).trans_eq he) (by norm_num : (0:ℝ) ≤ 1/5)).trans_eq ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 1+Cd) (sq_nonneg _), ← Real.rpow_natCast,
      radius_rpow D.positiveSize, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hLocal : 2*B*Δ ≤ R := by
    have hSm := (small D.N (by omega)).2
    calc
      _ ≤ 2*B*(Cw*L*pressureWidth D) := mul_le_mul_of_nonneg_left hScale (by positivity)
      _ ≤ 2*B*(Cw*L*((1+Cd)^(1/5:ℝ)*(D.N:ℝ)^(-(2/25:ℝ)))) := by gcongr
      _ = A₀ * (L*(D.N:ℝ)^(-(2/25:ℝ))) := by dsimp [A₀]; ring
      _ ≤ R := (mul_le_mul_of_nonneg_left hSm hA₀.le).trans_eq (mul_div_cancel₀ _ hA₀.ne')
  obtain ⟨hClock,hMass⟩ := hTransport D K .middle hFive
  obtain ⟨_,_,_,⟨clock,hclock⟩,hMon,_,hTop,_⟩ := hClock
  have hEq : (clock : Level → Level) = varianceMap D := funext hclock
  have hCont : Continuous (varianceMap D) := hEq ▸ clock.continuous
  have hOnto : Function.Surjective (varianceMap D) := hEq ▸ clock.surjective
  have hCDF (q : Level) : scalarFullCDF D (varianceMap D q) = cdf D q := (hMass.1 q).1
  have hSpeed := nativeFarSpeed D hFive.2.1
  have hCalculus := farScalarCalculus_of_actual D hβ hSpeed hMass.2.2.2.2.1 hCurv
  have hRoot : ∀ p : Level, (p:ℝ) ≤ R →
      c₀*(p:ℝ)-C₀*scalarFullCDF D p ≤ rightCurvature D p :=
    lower (scalarSpeed D) hSpeed (imageProfile D)
  have hNative := station D K .middle rfl (by omega) hFs (by intro h; cases h) hFive
  have hStOn : ScalarFarStationarityOn D K.far Δ Cst kst := by
    intro i m hm
    have h := (hNative i m hm).2.2
    change farShellDisplacement D i m K.far ≤ _ at h
    convert h using 1
    simp only [farShellError,singleForkFarCost,farRadius,Δ]
    ring
  obtain ⟨μ,ho,hp⟩ := hFive.2.2.2.2.2
  have hFixed := (hTrial.1.2.2 D K μ hβ hMiddleWindow ho hp).1
  have hMis := hFixed.2.2.2.1
  have hRamp := nativeRampBounds D hρ0
  apply hSum D rfl (by linarith only [hF2]) hρ hρ0 hρ1 hsN hMon
  intro i _ m hShell
  have hm : 1 ≤ m := by obtain ⟨p,hp'⟩ := hShell; exact hp'.2.1
  obtain ⟨hGeom,hRadius⟩ := farGeometry_of_actual D K i m hCalculus hMon hOnto hTop hCDF
    (bandMass D i) Δ B R c₀ C₀ hB hc₀ hC₀.le hΔ hR1 hLocal hF2 hFB hFC hCDFWidth.2.1 hRoot
    hBase (hNative i m hm).2.1
  have hInt := getInt D rfl .middle (Or.inr rfl) (by omega) hFive i
  have hPrice := (price D i m K.far Δ R _ hm hρ hΔ (add_nonneg hDef0 (sq_nonneg _))
    hInt hStOn hGeom hCont).2
  have hWidth' : Δ ≤ L*c*pressureWidth D := hScale.trans (by
    have h₁ : Cw ≤ c := (le_mul_of_one_le_left hCw.le (by linarith only [hB])).trans hcW
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hL0)
      (show 0 ≤ pressureWidth D from Real.rpow_nonneg (add_nonneg (div_nonneg hP hρ.le) hDef0) _)])
  have hRadius' : farRadius m ≤ L*c*pressureWidth D := (hRadius hShell).trans
    ((mul_le_mul_of_nonneg_left hScale (by positivity)).trans (by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcW hL0)
        (show 0 ≤ pressureWidth D from Real.rpow_nonneg (add_nonneg (div_nonneg hP hρ.le) hDef0) _)
      nlinarith only [hh]))
  have hNode : AtTimeSumNode D.N D.β D.ρ D := ⟨rfl,rfl,rfl,hs⟩
  have hOut := farShellActualPrice hFive.2.1 hβ hc hcβ hρ0 ht hρ1 D hNode hΔ
    (show 0 ≤ rampWeight D.N by unfold rampWeight; positivity)
    (mul_nonneg hCbal.le (Real.rpow_nonneg (zero_le_one.trans
      (le_add_of_nonneg_right (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) D.N])))) _))
    hL hWidth' hRadius' hMis
    (fun _ => hRamp.1.trans (by
      have hDs : 0 ≤ hardStart D.N := sq_nonneg (radius D.N)
      have hh := le_mul_of_one_le_left
        (mul_nonneg (radius_pos D.positiveSize).le
          (Real.rpow_nonneg (div_nonneg hρ.le hDs) (-(253/250:ℝ)))) hc
      simpa only [mul_assoc] using hh))
    (fun _ => hRamp.2.le.trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (radius_pos D.positiveSize).le _) hc))
    hPrice
  change _ ≤ 7*(Cbal*logSize D.N ^ kbal*L)*c^3*
    (pressureBudget D.N*(radius D.N)^(1/100:ℝ)*(defectRatio D)^(2/9:ℝ)) at hOut
  refine hOut.trans_eq ?_
  have hLog : 0 < logSize D.N := add_pos_of_pos_of_nonneg zero_lt_one
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) D.N]))
  dsimp only [F,L]
  rw [Real.rpow_add hLog]
  ring

end
end SKSharp
