module
public import UFarPowers
public import UNativeMiddle
public import SKUpper.Definitions.Local.IV.CompleteShellPrice
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Filter Set SKUpper
open scoped BigOperators ENNReal

namespace SKSharp
noncomputable section

open private bandMass from LowBands

private theorem radius_rpow {n : ℕ} (_hn : 0 < n) (p : ℝ) :
    (radius n)^p = (n:ℝ)^(-(1/5:ℝ)*p) := by
  unfold radius
  exact (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm

private theorem farScaleA {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : hardStart n ≤ ρ)
    (ht : ρ ≤ scheduledTilt n) :
    let a := ρ / hardStart n
    1 ≤ a ∧ a ≤ (radius n)^(-(6/5:ℝ)) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr := radius_pos hn
  let a := ρ / hardStart n
  refine ⟨(one_le_div (pow_pos hr 2)).mpr hρ,
    (div_le_div_of_nonneg_right ht (pow_pos hr 2).le).trans_eq ?_⟩
  rw [scheduledTilt, ← Real.rpow_natCast (radius n) 2, radius_rpow hn, radius_rpow hn,
    ← Real.rpow_sub hn']
  norm_num

private theorem farClockMass {n : ℕ} (hn : 0 < n) {β ρ : ℝ} (hβ : 1 < β) (hρ : 0 < ρ) :
    (radius n)^(-(3:ℝ))*(ρ/hardStart n) ≤ clockMass n β ρ := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr := radius_pos hn
  have he : (radius n)^(-(3:ℝ))*(ρ/hardStart n) = (n:ℝ)*ρ := by
    change (radius n)^(-(3:ℝ))*(ρ/(radius n)^2) = _
    rw [← Real.rpow_natCast (radius n) 2]
    have he' : (radius n)^(-(3:ℝ)) / (radius n)^((2:ℕ):ℝ) = n := by
      rw [← Real.rpow_sub hr, radius_rpow hn]
      norm_num
    linear_combination mul_comm ρ ((radius n)^(-(3:ℝ)) / (radius n)^((2:ℕ):ℝ)) +
      ρ * he'
  rw [he,clockMass,fieldSpeed]
  have hSq : 1 ≤ β^2 := one_le_pow₀ hβ.le
  nlinarith only [mul_le_mul_of_nonneg_right hSq (mul_nonneg hn'.le hρ.le)]

private theorem farScaleWidth (D : Trial) {n : ℕ} (hn : 0 < n)
    {ρ : ℝ} (hρ : 0 < ρ) (hDN : D.N = n) (hDT : D.ρ = ρ) :
    pressureWidth D = ((radius n)^2/(ρ/hardStart n) * defectRatio D)^(1/5:ℝ) := by
  unfold pressureWidth defectRatio
  rw [hDN,hDT]
  congr 1
  have hs : (radius n)^2 = hardStart n := rfl
  have hB : pressureBudget n = (hardStart n)^2 := by
    unfold pressureBudget hardStart
    ring
  have ht : 0 < hardStart n := pow_pos (radius_pos hn) 2
  rw [hs,hB]
  field_simp

private theorem pad_le_widthBudget (D : Trial) {n : ℕ} (hn : 0 < n)
    {ρ : ℝ} (hρ : 0 < ρ) (ht : ρ ≤ 1) (hDN : D.N = n) (hDT : D.ρ = ρ) :
    paddedDefect D ≤ (radius n)^2/(ρ/hardStart n) * defectRatio D := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := radius_pos hn
  have hs : 0 < hardStart n := pow_pos hr 2
  have he : (radius n)^2/(ρ/hardStart n) * defectRatio D = pressureBudget n / ρ + defect D := by
    unfold defectRatio
    rw [hDN,hDT]
    change hardStart n/(ρ/hardStart n) * _ = _
    rw [show pressureBudget n = (hardStart n)^2 by unfold pressureBudget hardStart; ring]
    field_simp
  rw [he,paddedDefect,hDN]
  have hPow : (n:ℝ)⁻¹^2 ≤ pressureBudget n := by
    change (n:ℝ)⁻¹^2 ≤ (radius n)^4
    rw [radius_four, ← Real.rpow_neg_one, ← Real.rpow_mul_natCast hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hPd := hPow.trans ((le_div_iff₀ hρ).2
    (mul_le_of_le_one_right (by unfold pressureBudget; positivity) ht))
  linarith only [hPd]

theorem shell_mismatch (D : Trial) (k : ℝ) (i m : ℕ) (b : ℝ)
    (hρ : 0 < D.ρ) (hb : 0 ≤ b)
    (hAll : (∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D) ≤ b^2) :
    D.ρ * (∫ q : Level, |expectedSelfOverlap D q - (q:ℝ)| ∂(freeMeasure D).restrict (farShell D i m k)) ≤
      D.ρ*b*Real.sqrt (2*bandValue D.s i) := by
  let η := (freeMeasure D).restrict (farShell D i m k)
  let f (q : Level) := |expectedSelfOverlap D q - (q:ℝ)|
  let : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let : IsFiniteMeasure η := by unfold η; infer_instance
  have hf0 : ∀ q, 0 ≤ f q := fun _ => abs_nonneg _
  have hInt : Integrable (fun q => f q^2) (freeMeasure D) := by
    simpa only [f,sq_abs] using (physicalTraceDecompositionV3 D hρ).mismatchIntegrable
  have hIη := hInt.mono_measure (show η ≤ freeMeasure D from Measure.restrict_le_self)
  have hfMeas : Measurable f :=
    ((QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).measurable.sub measurable_subtype_coe).abs
  have hm : η.real univ ≤ 2*bandValue D.s i := by
    refine le_trans ?_ (bandMass D i)
    exact ENNReal.toReal_mono (measure_ne_top _ _) <|
      (Measure.restrict_mono (show farShell D i m k ⊆ cdfBand D i from inter_subset_left) le_rfl) univ
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := η) Real.HolderConjugate.two_two
    (f := f) (g := fun _ => (1:ℝ)) (.of_forall hf0) (.of_forall fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat] using
      (memLp_two_iff_integrable_sq hfMeas.aestronglyMeasurable).mpr hIη)
    (by exact memLp_const _)
  have hRoot : Real.sqrt (∫ q, f q^2 ∂η) ≤ b := by
    refine (Real.sqrt_le_sqrt ((integral_mono_measure (μ := η) (ν := freeMeasure D)
      Measure.restrict_le_self (.of_forall fun q => sq_nonneg (f q)) hInt).trans ?_)).trans_eq
      (Real.sqrt_sq hb)
    simpa only [f,sq_abs] using hAll
  simp only [mul_one,Real.rpow_two,one_pow,integral_const,smul_eq_mul,← Real.sqrt_eq_rpow] at h
  have hFinal := h.trans (mul_le_mul hRoot (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _) hb)
  exact (mul_le_mul_of_nonneg_left hFinal hρ.le).trans_eq (by ring)

theorem farShellActualPrice_of_bound {n : ℕ} {β ρ c F L S : ℝ} (hn : 2 ≤ n) (hβ : 1 < β)
    (hc : 1 ≤ c) (hcβ : β ≤ c) (hρ : hardStart n ≤ ρ) (ht : ρ ≤ scheduledTilt n) (ht' : ρ ≤ 1)
    (D : Trial) (hNode : AtTimeSumNode n β ρ D) {i m : ℕ} {k Δ b : ℝ}
    (hΔ : 0 ≤ Δ) (hb : 0 ≤ b) (hF : 0 ≤ F)
    (hL : 1 ≤ L)
    (hWidth : Δ ≤ L*c*pressureWidth D) (hRadius : farRadius m ≤ L*c*pressureWidth D)
    (hAll : (∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D) ≤ b^2)
    (hEarly : ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)) →
      b ≤ c*radius n*(ρ/hardStart n)^(-(253/250:ℝ)))
    (hLate : (radius n)^(-(7/20:ℝ)) < ρ/hardStart n → b ≤ c*(radius n)^(15:ℝ))
    (hPrice : S ≤
      F*((clockMass D.N D.β D.ρ * bandValue D.s i)⁻¹ +
        (clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) * (bandValue D.s i)^(-(5/9:ℝ)) *
          (farShellError D i m k Δ)^(2/9:ℝ) +
        (clockMass D.N D.β D.ρ)^(-(6/7:ℝ)) * (bandValue D.s i)^(-(5/7:ℝ)) *
          (farRadius m)^(2/7:ℝ))) :
    ρ * S ≤
      7*(F*L)*c^3*(pressureBudget n * (radius n)^(1/100:ℝ) * (defectRatio D)^(2/9:ℝ)) := by
  obtain ⟨hN,hTemp,hTime,hFloor⟩ := hNode
  let r := radius n
  let A := ρ / hardStart n
  let v := bandValue D.s i
  let E := ρ * (∫ q, |expectedSelfOverlap D q - (q:ℝ)|
    ∂(freeMeasure D).restrict (farShell D i m k))
  have hn0 : 0 < n := by omega
  have hr : 0 < r := radius_pos hn0
  have hρ' : 0 < ρ := (pow_pos hr 2).trans_le hρ
  have hDef : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hZ : 1 ≤ defectRatio D := by
    unfold defectRatio
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg D.timeRange.1 hDef)
      (by unfold pressureBudget; positivity))
  have hv : r^(4/5:ℝ)/c ≤ v := by
    have he : r^(4/5:ℝ) = scheduledTilt n := by
      unfold r scheduledTilt
      rw [radius_rpow hn0]
      norm_num
    rw [he]
    have h : scheduledTilt n / c ≤ scheduledTilt n / β :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (zero_lt_one.trans hβ) hcβ
    exact h.trans ((show scheduledFloor n β ≤ v by
      rw [← hFloor]
      exact le_mul_of_one_le_left D.floorRange.1.le (one_le_pow₀ (by norm_num))))
  have hMass := farClockMass hn0 hβ hρ'
  have hW := farScaleWidth D hn0 hρ' hN hTime
  have hp := pad_le_widthBudget D hn0 hρ' ht' hN hTime
  have hE : 0 ≤ E := mul_nonneg hρ'.le (integral_nonneg fun _ => abs_nonneg _)
  have hMis := shell_mismatch D k i m b (hTime.symm ▸ hρ') hb hAll
  rw [hTime] at hMis
  have hρEq : r^2*A = ρ := mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')
  have hQ : ρ * b * Real.sqrt (2*v) = (r^2*A)*b*Real.sqrt (2*v) := by rw [hρEq]
  have hW' := hWidth
  have hR' := hRadius
  rw [hW] at hW' hR'
  have hDX : 0 ≤ (radius n)^2/(ρ/hardStart n) * defectRatio D :=
    (add_nonneg hDef (sq_nonneg _)).trans hp
  have hD' := hp.trans (le_mul_of_one_le_left hDX hc)
  have hPrice' := hPrice
  unfold farShellError at hPrice'
  rw [hN,hTemp,hTime] at hPrice'
  change S ≤
    F*((clockMass n β ρ*v)⁻¹ + (clockMass n β ρ)^(-(2/3:ℝ))*v^(-(5/9:ℝ))*
      (v*paddedDefect D + (1+Δ/v)/clockMass n β ρ + E)^(2/9:ℝ) +
      (clockMass n β ρ)^(-(6/7:ℝ))*v^(-(5/7:ℝ))*(farRadius m)^(2/7:ℝ)) at hPrice'
  have he : (1+Δ/v)/clockMass n β ρ = (clockMass n β ρ)⁻¹+Δ/(clockMass n β ρ*v) := by
    ring
  rw [he,← add_assoc (v*paddedDefect D)] at hPrice'
  have hResult := farShellPriceWithInflation hc hr (radius_le hn0) (farScaleA hn0 hρ ht).1 hZ
    (farScaleA hn0 hρ ht).2 hMass hv hΔ (by unfold farRadius; positivity) hb
    (add_nonneg hDef (sq_nonneg _)) hE hL hW' hR' hD' (hMis.trans_eq hQ) hEarly hLate hF hPrice'
  rw [hρEq] at hResult
  refine hResult.trans_eq ?_
  rw [Real.rpow_add hr,show r^(4:ℝ) = pressureBudget n by simp [r,radius,pressureBudget,endpointWidth]]

theorem farShellActualPrice {n : ℕ} {β ρ c F L : ℝ} (hn : 2 ≤ n) (hβ : 1 < β)
    (hc : 1 ≤ c) (hcβ : β ≤ c) (hρ : hardStart n ≤ ρ) (ht : ρ ≤ scheduledTilt n) (ht' : ρ ≤ 1)
    (D : Trial) (hNode : AtTimeSumNode n β ρ D) {i m : ℕ} {k Δ b : ℝ}
    (hΔ : 0 ≤ Δ) (hb : 0 ≤ b) (hF : 0 ≤ F)
    (hL : 1 ≤ L)
    (hWidth : Δ ≤ L*c*pressureWidth D) (hRadius : farRadius m ≤ L*c*pressureWidth D)
    (hAll : (∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D) ≤ b^2)
    (hEarly : ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)) →
      b ≤ c*radius n*(ρ/hardStart n)^(-(253/250:ℝ)))
    (hLate : (radius n)^(-(7/20:ℝ)) < ρ/hardStart n → b ≤ c*(radius n)^(15:ℝ))
    (hPrice : integratedVariance D ((freeMeasure D).restrict (farShell D i m k)) ≤
      F*((clockMass D.N D.β D.ρ * bandValue D.s i)⁻¹ +
        (clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) * (bandValue D.s i)^(-(5/9:ℝ)) *
          (farShellError D i m k Δ)^(2/9:ℝ) +
        (clockMass D.N D.β D.ρ)^(-(6/7:ℝ)) * (bandValue D.s i)^(-(5/7:ℝ)) *
          (farRadius m)^(2/7:ℝ))) :
    ρ * integratedVariance D ((freeMeasure D).restrict (farShell D i m k)) ≤
      7*(F*L)*c^3*(pressureBudget n * (radius n)^(1/100:ℝ) * (defectRatio D)^(2/9:ℝ)) :=
  farShellActualPrice_of_bound hn hβ hc hcβ hρ ht ht' D hNode hΔ hb hF hL
    hWidth hRadius hAll hEarly hLate hPrice

end
end SKSharp
