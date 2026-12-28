module
public import UNativeFarGeometry
public import UTrialIntervals
public import UFarMixedPrice
import all UNativeFarGeometry
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Filter Set MeasureTheory SKUpper
open scoped ENNReal

namespace SKSharp
noncomputable section

open private nativeFarSpeed nativeFarBase nativeRampBounds from UNativeFarGeometry
open private bandMass from LowBands

def farMixedAllowance (D : Trial) (i : ℕ) : ℝ :=
  if D.ρ/hardStart D.N ≤ (radius D.N)^(-(7/20:ℝ))
  then Real.sqrt (bandValue D.s i) * paddedDefect D else 0

def ScalarFarStationarityWithEarlyMixedOn (D : Trial) (far Δ C k : ℝ) : Prop :=
  ∀ (i m : ℕ), 1 ≤ m →
    farShellDisplacement D i m far ≤ C * logSize D.N ^ k *
      (farShellError D i m far Δ + farMixedAllowance D i +
        farRadius m * integratedVariance D ((freeMeasure D).restrict (farShell D i m far)))

theorem actualFar_from_mixed_stationarity (hCurv : ActualCurvatureV2Statement)
    {β : ℝ} (hβ : 1 < β) :
    ∃ Cw f : ℝ, 1 ≤ Cw ∧ 1 ≤ f ∧
      ∀ K : Constants β, f ≤ K.far →
      ∀ C k : ℝ, 0 < C → 0 ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ scheduledTilt n →
        ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
        ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
          let D := atProfile O μ
          ScalarFarStationarityWithEarlyMixedOn D K.far (Cw*pressureWidth D) C k →
          ρ * integratedVariance D ((freeMeasure D).restrict (farLevels D K.far)) ≤
            pressureBudget n * (ρ/hardStart n)^(-(1/10000:ℝ)) * (defectRatio D)^(2/9:ℝ) := by
  obtain ⟨Cw,B,hCw,hB,getWidth⟩ := trialCenterCDFEnvelope hβ
  obtain ⟨q,hq,_,c₀,C₀,hc₀,hC₀,lower⟩ := hCurv.2.2.2.1 β hβ
  obtain ⟨Cd,hCd,hCoarse⟩ := middleCoarseDefect hβ
  obtain ⟨Ci,ki,hCi,hki,getInt⟩ := trialCenterIntervalFamily hβ
  let R := min (q/2) (1/(64*β^2))
  have hR : 0 < R := lt_min (by linarith only [hq.1]) (by positivity)
  have hR1 : R < 1 := (min_le_left ..).trans_lt (by linarith only [hq.2])
  let f := 2 + 4*B + 6*C₀/c₀
  have hfc₀ : 0 < 6*C₀/c₀ := div_pos (mul_pos (by norm_num) hC₀) hc₀
  refine ⟨Cw,f,hCw,by dsimp [f]; linarith only [hB,hfc₀],?_⟩
  intro K hF C k hC hk
  have hF2 : 2 ≤ K.far := by
    refine le_trans ?_ hF
    dsimp [f]
    linarith only [hB,hfc₀]
  have hFB : 4*B ≤ K.far := by
    refine le_trans ?_ hF
    dsimp [f]
    linarith only [hfc₀]
  have hFC : 6*C₀ ≤ c₀*K.far := by
    rw [mul_comm c₀]
    exact (div_le_iff₀ hc₀).mp ((show 6*C₀/c₀ ≤ f by dsimp [f]; linarith only [hB]).trans hF)
  have hBalancer := farShellBalance_of_error
  obtain ⟨Cb,hCb,kb,hkb,getPrice⟩ :=
    hBalancer (c₀/6) Ci ki C k (by positivity) hCi hki hC hk
  let c := 1 + β + 2*B*Cw + Real.sqrt 1018
  have hc : 1 ≤ c := by
    dsimp [c]
    have hBC : 0 ≤ 2*B*Cw := by positivity
    linarith only [hβ,hBC,Real.sqrt_nonneg 1018]
  have hcβ : β ≤ c := by
    dsimp [c]
    have hBC : 0 ≤ 2*B*Cw := by positivity
    linarith only [hBC,Real.sqrt_nonneg 1018]
  have hcB : 2*B*Cw ≤ c := by dsimp [c]; linarith only [hβ,Real.sqrt_nonneg 1018]
  have hcW : Cw ≤ c := (le_mul_of_one_le_left (zero_le_one.trans hCw)
    (by linarith only [hB])).trans hcB
  have hcRoot : Real.sqrt 1018 ≤ c := by
    dsimp [c]
    have hBC : 0 ≤ 2*B*Cw := by positivity
    linarith only [hβ,hBC]
  let A₀ := 2*B*Cw*(1+Cd)^(1/5:ℝ)
  have hA₀ : 0 < A₀ := by
    dsimp [A₀]
    have hB' := zero_lt_one.trans_le hB
    have hW' := zero_lt_one.trans_le hCw
    positivity
  obtain ⟨Nsmall,small⟩ := native.decay 0 (2/25) (R/A₀) le_rfl (by norm_num) (div_pos hR hA₀)
  obtain ⟨NSt,hSt⟩ := standingSize_of_portable
    SKPortable.W.K_S_StandingSizeStatement_6eb867ff26b8.main β K hβ
  have hTends : Tendsto scheduledTilt atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 4/25)).comp tendsto_natCast_atTop_atTop
  let F := 8*Cb*c^3
  have hF0 : 0 < F := by dsimp [F]; positivity
  filter_upwards [eventually_ge_atTop (max Nsmall NSt), hTends.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hCoarse, farVariance_sum_eventually hF0 hkb] with n hn ht hCoarse hSum
  intro ρ hρ htρ O hO ho μ hPen
  obtain ⟨hN,hDB,hTime,hFloor⟩ := hO
  subst n
  subst β
  subst ρ
  let D := atProfile O μ
  let Δ := Cw*pressureWidth D
  have hSN : Standing K O.N := hSt O.N (by omega)
  have hn2 : 2 ≤ O.N := hSN.1
  have htHalf : O.ρ ≤ 1/2 := htρ.trans ht.le
  have hsN : (D.N:ℝ)⁻¹ ≤ D.s := hFloor.symm ▸ hSN.2.2.2.2.2.2.2.2.2.2.2
  have hρ' : 0 < O.ρ := (sq_pos_of_pos (radius_pos O.positiveSize)).trans_le hρ
  have ht1 : O.ρ < 1 := htHalf.trans_lt (by norm_num)
  have hNode : AtTimeSumNode O.N O.β O.ρ O := ⟨rfl,rfl,rfl,hFloor⟩
  obtain ⟨hΔinv,hCDFWidth⟩ := getWidth O.N hn2 O.ρ hρ htHalf O hNode ho μ hPen
  have hΔ : 0 ≤ Δ := (inv_nonneg.mpr (Nat.cast_nonneg _)).trans hΔinv
  obtain ⟨hBase,_,hPLe⟩ := nativeFarBase D hβ hρ
  have hDef := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hP : 0 ≤ pressureBudget D.N := by unfold pressureBudget; positivity
  have hRad : 0 ≤ pressureWidth D :=
    Real.rpow_nonneg (add_nonneg (div_nonneg hP hρ'.le) hDef) _
  have hA : 1 ≤ O.ρ/hardStart O.N := (centerScales O hρ).1
  have hA0 : 0 < O.ρ/hardStart O.N := zero_lt_one.trans_le hA
  have hDefLe : defect D ≤ Cd*(radius D.N)^2 := by
    apply (le_of_mul_le_mul_left ?_ hρ')
    have hCo := hCoarse O.ρ hρ ht1 O hNode ho μ hPen
    have hρA : (radius O.N)^2*(O.ρ/hardStart O.N) = O.ρ :=
      mul_div_cancel₀ _ (pow_ne_zero 2 (radius_pos O.positiveSize).ne')
    calc
      O.ρ * defect D ≤ Cd*(pressureBudget O.N * (O.ρ/hardStart O.N)^(1/3:ℝ)) := hCo
      _ ≤ Cd*(pressureBudget O.N * (O.ρ/hardStart O.N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_self_of_one_le hA (by norm_num)) hP) hCd.le
      _ = Cd*((radius O.N)^2*((radius O.N)^2*(O.ρ/hardStart O.N))) := by
        change Cd*((radius O.N)^4*(O.ρ/hardStart O.N)) = _
        ring
      _ = O.ρ*(Cd*(radius D.N)^2) := by rw [hρA]; change _ = O.ρ*(Cd*(radius O.N)^2); ring
  have hWidth : pressureWidth D ≤ (1+Cd)^(1/5:ℝ)*(O.N:ℝ)^(-(2/25:ℝ)) := by
    unfold pressureWidth
    have he : (radius D.N)^2 + Cd*(radius D.N)^2 = (1+Cd)*(radius D.N)^2 := by ring
    refine (Real.rpow_le_rpow (add_nonneg (div_nonneg hP hρ'.le) hDef)
      ((add_le_add hPLe hDefLe).trans_eq he) (by norm_num : (0:ℝ) ≤ 1/5)).trans_eq ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 1+Cd) (sq_nonneg _), ← Real.rpow_natCast]
    change (1+Cd)^(1/5:ℝ) * ((radius O.N)^((2:ℕ):ℝ))^(1/5:ℝ) = _
    unfold radius
    rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hLocal : 2*B*Δ ≤ R := by
    have hSm : (O.N:ℝ)^(-(2/25:ℝ)) ≤ R/A₀ := by simpa using (small O.N (by omega)).2
    calc
      _ ≤ 2*B*(Cw*((1+Cd)^(1/5:ℝ)*(O.N:ℝ)^(-(2/25:ℝ)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hWidth (zero_le_one.trans hCw)) (by positivity)
      _ = A₀ * (O.N:ℝ)^(-(2/25:ℝ)) := by dsimp [A₀]; ring
      _ ≤ R := (mul_le_mul_of_nonneg_left hSm hA₀.le).trans_eq (mul_div_cancel₀ _ hA₀.ne')
  obtain ⟨hClock,hMass⟩ := trialCenterClock O D hρ hn2 htHalf hPen
  obtain ⟨_,_,_,⟨clock,hclock⟩,hMon,_,hTop,_⟩ := hClock
  have hEq : (clock : Level → Level) = varianceMap D := funext hclock
  have hCont : Continuous (varianceMap D) := hEq ▸ clock.continuous
  have hOnto : Function.Surjective (varianceMap D) := hEq ▸ clock.surjective
  have hCDF (p : Level) : scalarFullCDF D (varianceMap D p) = cdf D p := (hMass.1 p).1
  have hSpeed := nativeFarSpeed D hn2
  have hCalculus := farScalarCalculus_of_actual D hβ hSpeed hMass.2.2.2.2.1 hCurv
  have hRoot : ∀ p : Level, (p:ℝ) ≤ R →
      c₀*(p:ℝ)-C₀*scalarFullCDF D p ≤ rightCurvature D p :=
    lower (scalarSpeed D) hSpeed (imageProfile D)
  have hContDisp : Continuous (fun q => scalarDisplacement D (varianceMap D q)) :=
    (continuousOn_iff_continuous_domRestrict.1 hCalculus.displacement).comp hCont
  let : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  have hDisp : Integrable (fun q => scalarDisplacement D (varianceMap D q)) (freeMeasure D) :=
    hContDisp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let b := Real.sqrt (rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b^2 = rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hMis := trialCenterMismatch O μ ho hPen
  rw [← hb2] at hMis
  have hEarly : O.ρ/hardStart O.N ≤ (radius O.N)^(-(7/20:ℝ)) →
      b ≤ c*radius O.N*(O.ρ/hardStart O.N)^(-(253/250:ℝ)) := by
    intro _
    have hRHS : 0 ≤ Real.sqrt 1018 * radius O.N * (O.ρ/hardStart O.N)^(-(253/250:ℝ)) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (radius_pos O.positiveSize).le) (Real.rpow_nonneg hA0.le _)
    have hh : b ≤ Real.sqrt 1018 * radius O.N * (O.ρ/hardStart O.N)^(-(253/250:ℝ)) := by
      apply (sq_le_sq₀ hb hRHS).mp
      rw [hb2, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1018),
        ← Real.rpow_mul_natCast hA0.le]
      have hCenter := centerPrice O hρ
      change rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) ≤
        1018*((radius O.N)^2 * (O.ρ/hardStart O.N)^(-(253/125:ℝ))) at hCenter
      exact hCenter.trans_eq (by norm_num [mul_assoc])
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcRoot
      (radius_pos O.positiveSize).le) (Real.rpow_nonneg hA0.le _))
  have hLate : (radius O.N)^(-(7/20:ℝ)) < O.ρ/hardStart O.N →
      b ≤ c*(radius O.N)^(15:ℝ) := by
    intro h
    have hramp : 0 ≤ rampWeight O.N := by unfold rampWeight; positivity
    have h' := (sq_le_sq₀ hb hramp).mp ((hb2.le).trans (centerLate O h))
    exact h'.trans ((nativeRampBounds O hρ).2.le.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (radius_pos O.positiveSize).le _) hc))
  dsimp only
  intro hStOn
  apply hSum D rfl (by linarith only [hF2]) hρ' hρ ht1.le hsN hMon
  intro i _ m hShell
  have hm : 1 ≤ m := by obtain ⟨p,hp⟩ := hShell; exact hp.2.1
  obtain ⟨hGeom,hRadius⟩ := farGeometry_of_actual D K i m hCalculus hMon hOnto hTop hCDF
    (bandMass D i) Δ B R c₀ C₀ hB hc₀ hC₀.le hΔ hR1 hLocal hF2 hFB hFC hCDFWidth.2.1 hRoot
    hBase hDisp.restrict
  have hInt := getInt O D rfl hρ hn2 htHalf hPen i
  let E := farShellError D i m K.far Δ
  have hPad : 0 ≤ paddedDefect D := add_nonneg hDef (sq_nonneg _)
  have hE : 0 ≤ E := farShellError_nonneg D i m K.far Δ hΔ hPad
  have hMixed : 0 ≤ farMixedAllowance D i := by
    unfold farMixedAllowance
    split_ifs
    · exact mul_nonneg (Real.sqrt_nonneg _) hPad
    · rfl
  have hPrice := (getPrice D i m K.far Δ R _ (E+farMixedAllowance D i) hm hρ'
    (add_nonneg hE hMixed) hInt (hStOn i m hm) hGeom hCont).2
  have hWidth' : Δ ≤ 1*c*pressureWidth D := by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right hcW hRad
  have hRadius' : farRadius m ≤ 1*c*pressureWidth D := (hRadius hShell).trans (by
    unfold Δ
    rw [one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcB hRad)
  have hDNode : AtTimeSumNode O.N O.β O.ρ D := ⟨rfl,rfl,rfl,hFloor⟩
  have hLog : 0 < logSize O.N := add_pos_of_pos_of_nonneg zero_lt_one
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) O.N]))
  let G := Cb * logSize O.N ^ kb
  have hG : 0 ≤ G := mul_nonneg hCb.le (Real.rpow_nonneg hLog.le _)
  have hFinal : 8*(G*1)*c^3*(pressureBudget O.N *
      (radius O.N)^(1/100:ℝ)*(defectRatio D)^(2/9:ℝ)) =
      F * logSize O.N ^ kb *
        (pressureBudget O.N * (radius O.N)^(1/100:ℝ) * (defectRatio D)^(2/9:ℝ)) := by
    dsimp [F,G]
    ring
  by_cases hCut : O.ρ/hardStart O.N ≤ (radius O.N)^(-(7/20:ℝ))
  · have hCut' : D.ρ/hardStart D.N ≤ (radius D.N)^(-(7/20:ℝ)) := hCut
    simp only [farMixedAllowance,ite_eq_left hCut'] at hPrice
    have hOut := farShellActualMixedPrice hn2 hβ hc hcβ hρ htρ ht1.le D hDNode hΔ hb hG
      le_rfl hWidth' hRadius' hMis hEarly hLate hCut hPrice
    exact hOut.trans_eq hFinal
  · have hCut' : ¬D.ρ/hardStart D.N ≤ (radius D.N)^(-(7/20:ℝ)) := hCut
    simp only [farMixedAllowance,ite_eq_right hCut',add_zero] at hPrice
    have hOut := farShellActualPrice hn2 hβ hc hcβ hρ htρ ht1.le D hDNode hΔ hb hG
      le_rfl hWidth' hRadius' hMis hEarly hLate hPrice
    have hX : 0 ≤ defectRatio D := by
      unfold defectRatio
      exact add_nonneg zero_le_one (div_nonneg (mul_nonneg D.timeRange.1 hDef)
        (by unfold pressureBudget; positivity))
    have hL : 7*(G*1)*c^3*(pressureBudget O.N *
      (radius O.N)^(1/100:ℝ)*(defectRatio D)^(2/9:ℝ)) ≤
      8*(G*1)*c^3*(pressureBudget O.N *
        (radius O.N)^(1/100:ℝ)*(defectRatio D)^(2/9:ℝ)) := by
      have hR0 := (radius_pos O.positiveSize).le
      have hPrice0 : 0 ≤ pressureBudget O.N * (radius O.N)^(1/100:ℝ) *
        (defectRatio D)^(2/9:ℝ) := mul_nonneg
          (mul_nonneg (by unfold pressureBudget; positivity) (Real.rpow_nonneg hR0 _))
          (Real.rpow_nonneg hX _)
      gcongr
      norm_num
    exact hOut.trans (hL.trans_eq hFinal)

theorem actualFar_from_stationarity (hCurv : ActualCurvatureV2Statement)
    {β : ℝ} (hβ : 1 < β) :
    ∃ Cw f : ℝ, 1 ≤ Cw ∧ 1 ≤ f ∧
      ∀ K : Constants β, f ≤ K.far →
      ∀ C k : ℝ, 0 < C → 0 ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ scheduledTilt n →
        ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
        ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
          let D := atProfile O μ
          ScalarFarStationarityOn D K.far (Cw*pressureWidth D) C k →
          ρ * integratedVariance D ((freeMeasure D).restrict (farLevels D K.far)) ≤
            pressureBudget n * (ρ/hardStart n)^(-(1/10000:ℝ)) * (defectRatio D)^(2/9:ℝ) := by
  obtain ⟨Cw,f,hCw,hf,hAll⟩ := actualFar_from_mixed_stationarity hCurv hβ
  refine ⟨Cw,f,hCw,hf,?_⟩
  intro K hK C k hC hk
  filter_upwards [hAll K hK C k hC hk] with n hn
  intro ρ hρ ht O hO ho μ hPen
  dsimp only
  intro hSt
  apply hn ρ hρ ht O hO ho μ hPen
  intro i m hm
  let D := atProfile O μ
  have hPad : 0 ≤ paddedDefect D := add_nonneg
    (QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
      (oldTime D) (oldTimeBound D)) (sq_nonneg _)
  have hMixed : 0 ≤ farMixedAllowance D i := by
    unfold farMixedAllowance
    split_ifs
    · exact mul_nonneg (Real.sqrt_nonneg _) hPad
    · rfl
  have hLog : 0 ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N] : (1:ℝ) ≤ 2 + D.N)]
  refine (hSt i m hm).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (Real.rpow_nonneg hLog _)))
  exact add_le_add (le_add_of_nonneg_right hMixed) le_rfl

end
end SKSharp
