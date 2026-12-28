module
public import UReleaseTagged
public import UNativeMiddleBudget
public import USecondRangePrices
public import UNearMaskPrice
public import UTrialIntervals
import all UFarActual
import all UNativeFarGeometry
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp
noncomputable section

open private radius_rpow farScaleA farClockMass from UFarActual
open private nativeRampBounds from UNativeFarGeometry

theorem upperLogSize_ge_one (n : ℕ) : 1 ≤ logSize n := by
  unfold logSize
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))

theorem nativeMiddleRelative_large {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, middleStart n c ≤ ρ →
      (radius n)^(-(1/4:ℝ)) ≤ ρ/hardStart n := by
  obtain ⟨N,hN⟩ := native.decay 0 (1/60) c (by norm_num) (by norm_num) hc
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  intro ρ hρ
  have hn₀ : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hcp : (n:ℝ)^(-(1/60:ℝ)) ≤ c := by
    have h := (hN n (by omega)).2
    simpa only [Real.rpow_zero,one_mul] using h
  have hHard : 0 < hardStart n := sq_pos_of_pos (radius_pos hn₀)
  apply (le_div_iff₀ hHard).2
  calc
    _ = (n:ℝ)^(-(1/60:ℝ))*(n:ℝ)^(-(1/3:ℝ)) := by
      change (radius n)^(-(1/4:ℝ))*(radius n)^2 = _
      rw [← Real.rpow_natCast _ 2, radius_rpow hn₀, radius_rpow hn₀, ← Real.rpow_add hnR,
        ← Real.rpow_add hnR]
      norm_num
    _ ≤ middleStart n c := mul_le_mul_of_nonneg_right hcp (Real.rpow_nonneg hnR.le _)
    _ ≤ _ := hρ

theorem nativeMiddleNearData {β : ℝ} (hβ : 1 < β) :
    ∃ B : ℝ, 0 < B ∧ ∀ K : Constants β, B ≤ K.defectFactor →
      ∃ Cv C₀ k₀ C k : ℝ, 0 < Cv ∧ 0 < C₀ ∧ 0 ≤ k₀ ∧ 1 ≤ C ∧ 0 ≤ k ∧
      ∃ N₀ : ℕ, ∀ (D : Trial) (hDB : D.β = β), N₀ ≤ D.N →
        SectionFive D (hDB.symm ▸ K) .middle →
        ∀ i : ℕ, (D.ρ/hardStart D.N)^(-(501/500:ℝ)) ≤ bandValue D.s i →
          ScalarNearBandOn D i K.far Cv ∧
          HeightBandGeometryOn D (scalarNearBand D i K.far) (bandValue D.s i) Cv ∧
          IntervalFamilyPriceOn D i C₀ k₀ ∧
          ∃ P : Level → ℝ, NearStationarityData D i K.far (C*logSize D.N^k) P := by
  obtain ⟨B,hB,budget⟩ := nativeMiddleBudget hβ
  refine ⟨B,hB,?_⟩
  intro K hK
  obtain ⟨Cb,hCb,hBudget⟩ := budget K hK
  obtain ⟨Cv,hCv,getGeometry⟩ := actualNearGeometry nativeFarInputs.curvature hβ K
  obtain ⟨C₀,k₀,hC₀,hk₀,getFamily⟩ := trialIntervalFamily (zero_lt_one.trans hβ)
  obtain ⟨Cs,ks,hCs,hks,N₀,getP⟩ := closedNativeNearStationarity hβ K
  let C := 1+Cs*(3+Cb)
  let k := ks+1
  have hC : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg hCs.le (by linarith only [hCb]))
  have hk : 0 ≤ k := add_nonneg hks zero_le_one
  refine ⟨Cv,C₀,k₀,C,k,hCv,hC₀,hk₀,hC,hk,N₀,?_⟩
  intro D hDB hN hD i hv
  let K' : Constants D.β := hDB.symm ▸ K
  have hβD := hD.1
  have hN' := hD.2.1
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  let Δ := comparisonWidth D .middle 1 1
  have hr := radius_pos D.positiveSize
  have hNreal : 1 ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
  have hSt : Standing K' D.N := hD.2.2.1
  have hρ := hSt.2.2.2.1.le.trans hD.2.2.2.1.1
  have hρ' := (sq_pos_of_pos hr).trans_le hρ
  have hρ₁ := hD.2.2.2.1.2.trans hSt.2.2.2.2.2.1
  have hρT : D.ρ ≤ scheduledTilt D.N := hD.2.2.2.1.2.trans
    (Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num))
  obtain ⟨hA,hAmax⟩ := farScaleA D.positiveSize hρ hρT
  have hA₀ := zero_lt_one.trans_le hA
  have hM := farClockMass D.positiveSize hβD hρ'
  have hM₀ : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hρ')
  have hL : 1 ≤ L := upperLogSize_ge_one D.N
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hClock,hTransport⟩ := nativeFarInputs.transport D K' .middle hD
  obtain ⟨μ,_,hPen⟩ := hD.2.2.2.2.2
  have hPreamble := (native.slope.1 D _ hPen)
  have hMoment : MomentTrial D := ⟨hN',hβD,hρ',hPreamble.2⟩
  obtain ⟨hNear,hGeo⟩ := getGeometry D hDB hN' hClock hTransport (actualFree_atomless hClock hTransport) i
  have hFamily := getFamily D hDB hMoment hClock i
  obtain ⟨hDef,hWidth,hMismatch⟩ := hBudget D hDB hD
  obtain ⟨P,hP,hBV,hE⟩ := getP D hDB hN hD
  have hDpad : 0 ≤ paddedDefect D := add_nonneg
    (QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
      (oldTime D) (oldTimeBound D)) (sq_nonneg _)
  have hLs : 0 ≤ L^ks := Real.rpow_nonneg hL₀.le _
  have hFactor : Cs*L^ks ≤ C*L^k := by
    dsimp only [k,C]
    rw [Real.rpow_add hL₀,Real.rpow_one]
    have hCoeff : Cs ≤ 1+Cs*(3+Cb) := by nlinarith only [hCs,hCb,mul_nonneg hCs.le (show 0 ≤ Cb-1 by linarith only [hCb])]
    exact (mul_le_mul_of_nonneg_right hCoeff hLs).trans
      (by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hL)
  have hFactor' : Cs*L^ks*(3+Cb*L) ≤ C*L^k := by
    have hCoeff : 3+Cb*L ≤ (3+Cb)*L := by nlinarith only [hL]
    calc
      _ ≤ Cs*L^ks*((3+Cb)*L) := mul_le_mul_of_nonneg_left hCoeff (mul_nonneg hCs.le hLs)
      _ = Cs*(3+Cb)*L^k := by dsimp only [k]; rw [Real.rpow_add hL₀,Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg hL₀.le _)
  have hFactorDef : Cs*L^ks*Cb ≤ C*L^k := by
    have hCbL : Cb ≤ 3+Cb*L := (le_mul_of_one_le_right (zero_le_one.trans hCb) hL).trans
      (le_add_of_nonneg_left (by norm_num))
    exact (mul_le_mul_of_nonneg_left hCbL (mul_nonneg hCs.le hLs)).trans hFactor'
  obtain ⟨hPb,hPv,hBV'⟩ := scalarPrimitiveBV_control (by positivity : 0 ≤ Cs*L^ks*paddedDefect D) hBV
  refine ⟨hNear,hGeo,hFamily,P,hP,hPb,hPv,?_,?_⟩
  · exact hBV'.trans ((mul_le_mul_of_nonneg_left hDef (mul_nonneg hCs.le hLs)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hFactorDef (Real.rpow_nonneg hM₀.le _)))
  · intro J b hJ hb hSub hPoint
    obtain ⟨hPre,hPreSub,hDom,hMass⟩ := physicalTest_receipt hNear hJ hSub
    let E := varianceMap D ⁻¹' J ∩ physicalInterior
    let η := scalarTestMeasure D J
    let S := integratedVariance D η
    let e := scalarPrimitiveError D P J
    have hBound : ∀ᵐ q ∂η, |rightCurvature D (varianceMap D q)| ≤ b := by
      filter_upwards [ae_restrict_mem hPre] with q hq
      exact hPoint _ hq.1
    obtain ⟨hInt,hPrice⟩ := hE i E b hPre hb hPreSub hBound
    refine ⟨hInt.abs,?_⟩
    have hS : 0 ≤ S := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hMass' : η.real univ ≤ 1 := by
      have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
      refine (ENNReal.toReal_mono (measure_ne_top _ _) (hDom univ)).trans ?_
      rw [freeMeasure,QuantitativeFollowup.parisiFreeMeasure_univ,
        ENNReal.toReal_ofReal (by linarith only [D.floorRange.2])]
      linarith only [D.floorRange.1]
    have hSqrt : Real.sqrt (η.real univ) ≤ 1 := (Real.sqrt_le_sqrt hMass').trans_eq Real.sqrt_one
    have hRamp : rampWeight D.N ≤ r^3*A^(-(10:ℝ)) := by
      rw [(nativeRampBounds D hρ).2]
      have h := Real.rpow_le_rpow_of_nonpos hA₀ hAmax (by norm_num : -(10:ℝ) ≤ 0)
      rw [← Real.rpow_mul hr.le,show (-(6/5:ℝ))*(-10) = 12 by norm_num] at h
      calc
        _ = r^3*r^(12:ℝ) := by rw [← Real.rpow_natCast r 3,← Real.rpow_add hr]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le _)
    have hMis : D.ρ*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η) ≤ r^3*A^(-(10:ℝ)) := by
      refine (hMismatch η hDom).trans ?_
      have hrp : 0 ≤ rampWeight D.N := Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact (mul_le_of_le_one_right (mul_nonneg hρ'.le hrp) hSqrt).trans
        ((mul_le_of_le_one_left hrp (hρ₁.trans (by norm_num))).trans hRamp)
    have hTaylor := nearTaylorScale_price hr hA hAmax hM hv (by positivity : 0 ≤ Cb*L) hWidth
    have showPow (a : ℝ) (ha : a ≤ -(7/1000:ℝ)) : A^a ≤ A^(-(7/1000:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hA ha
    let p := r^3*A^(-(7/1000:ℝ))
    have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
    have hTaylor' : (1+Δ/bandValue D.s i)/M ≤ (1+Cb*L)*p := by
      refine hTaylor.trans ?_
      dsimp only [p]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (showPow (-(23/50:ℝ)) (by norm_num)) (by positivity)
    have hMis' := hMis.trans (mul_le_mul_of_nonneg_left (showPow (-(10:ℝ)) (by norm_num)) (pow_nonneg hr.le 3))
    change e ≤ C*L^k*(p+b*S)
    calc
      _ ≤ Cs*L^ks*(((1+Cb*L)+1)*p+b*S) := by
        refine hPrice.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCs.le hLs))
        change (1+Δ/bandValue D.s i)/M+b*S+
          D.ρ*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η) ≤ _
        linarith only [hTaylor',hMis']
      _ ≤ Cs*L^ks*(3+Cb*L)*(p+b*S) := by
        conv_rhs => rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCs.le hLs)
        nlinarith only [hp₀,mul_nonneg hb hS,
          mul_nonneg (show 0 ≤ 2+Cb*L by positivity) (mul_nonneg hb hS)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hFactor' (add_nonneg hp₀ (mul_nonneg hb hS))

end
end SKSharp
