module
public import UEarlyCutFromRetained
public import UEarlyCutPhysical

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def shortMeanTestAt (D : Trial) (i : ℕ) (far : ℝ) (j : ℕ) (E : Set Level) : Prop :=
  E = varianceMap D ⁻¹' earlyCurvatureTest D i far j ∨
    j = 0 ∧ E = varianceMap D ⁻¹' earlyHeightTest D i far

structure ShortMeanSummableInput (D : Trial) (η : Measure Level) (i : ℕ) (far C k : ℝ)
    (P : Level → ℝ) (loss : ℕ → ℝ) : Prop where
  dominated : η ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior)
  primitive_measurable : Measurable P
  primitive_bounded : BddAbove (range fun p => |P p|)
  primitive_variation : eVariationOn P univ < ⊤
  primitive_price : scalarPrimitiveBV P ≤ C*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ))
  lossTotal : ∀ J : Finset ℕ, (∑ j ∈ J,loss j) ≤
    C*pressureBudget D.N*(D.ρ/hardStart D.N)^(-(1/2000:ℝ))
  mask_price : ∀ (j : ℕ) (E : Set Level) (b : ℝ), shortMeanTestAt D i far j E → MeasurableSet E → 0 ≤ b →
    b ≤ (9/4)*radius D.N*(D.ρ/hardStart D.N)^(49/50:ℝ)*(2:ℝ)^j →
    (∀ᵐ q ∂η.restrict E, |rightCurvature D (varianceMap D q)| ≤ b) →
    ∃ θ : Measure Level, θ ≤ η.restrict E ∧ D.ρ*integratedVariance D (η.restrict E-θ) ≤ loss j ∧
      Integrable (earlyCorrectedMean D P) θ ∧
      (∫ q, |earlyCorrectedMean D P q| ∂θ) ≤
        C*earlyMeanLog D true j k*(earlyMeanScale D true j+b*integratedVariance D θ)

theorem short_cut_test_primitive_summable (D : Trial) {i : ℕ} {far : ℝ}
    (hD : MomentTrial D) {P : Level → ℝ} {η : Measure Level} {j : ℕ} {C k : ℝ} {loss : ℕ → ℝ}
    (hC : 1 ≤ C) (hk : 0 ≤ k) (hInput : ShortMeanSummableInput D η i far C k P loss) :
    let A := D.ρ/hardStart D.N
    let r := radius D.N
    cutVariation P univ ≤ earlyCutStationarityFactor D true j C k*r^2*A^(-(2/3:ℝ)) := by
  intro A r
  have hr : 0 < r := radius_pos D.positiveSize
  have hAp : 0 < A := div_pos hD.2.2.1 (sq_pos_of_pos hr)
  have hK : cutVariation P univ ≤ scalarPrimitiveBV P := by
    unfold cutVariation scalarPrimitiveBV
    exact le_add_of_nonneg_left (Real.sSup_nonneg (by
      rintro _ ⟨p,rfl⟩; exact abs_nonneg _))
  have hM' := physical_clockMass (D := D) D.positiveSize rfl
  have hβ := le_of_lt hD.2.1
  have hM : r^(-(3:ℝ))*A ≤ clockMass D.N D.β D.ρ := by
    rw [hM',Real.rpow_neg hr.le,show r^(3:ℝ)=r^3 by norm_num]
    change (r^3)⁻¹*A ≤ D.β^2*A/r^3
    have hB := mul_le_mul_of_nonneg_right (one_le_pow₀ hβ : 1 ≤ D.β^2) hAp.le
    rw [one_mul] at hB
    exact (show (r^3)⁻¹*A = A/r^3 by ring).le.trans
      (div_le_div_of_nonneg_right hB (by positivity))
  have hPow : (clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) ≤ r^2*A^(-(2/3:ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hM (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hAp.le,← Real.rpow_mul hr.le]
    norm_num
  have hLog : 1 ≤ earlyMeanLog D true j k := earlyMeanLog_ge_one D true j hk
  have hL₀ := zero_le_one.trans hLog
  have hC₀ := zero_le_one.trans hC
  have hMap : 0 ≤ (clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) :=
    Real.rpow_nonneg ((show 0 ≤ r^(-(3:ℝ))*A by positivity).trans hM) _
  calc
    _ ≤ _ := hK
    _ ≤ _ := hInput.primitive_price
    _ ≤ C*earlyMeanLog D true j k*(r^2*A^(-(2/3:ℝ))) :=
      mul_le_mul (le_mul_of_one_le_right hC₀ hLog) hPow hMap (mul_nonneg hC₀ hL₀)
    _ ≤ _ := by
      unfold earlyCutStationarityFactor
      have hh : 0 ≤ C*earlyMeanLog D true j k*r^2*A^(-(2/3:ℝ)) := by positivity
      nlinarith only [hh]

set_option maxHeartbeats 1600000 in
theorem short_cut_test_recovery_summable (D : Trial) (hD : MomentTrial D)
    {η : Measure Level} {i : ℕ} {far C k : ℝ} {P : Level → ℝ} {loss : ℕ → ℝ}
    (hC : 1 ≤ C) (hk : 0 ≤ k) (hA : 1 ≤ D.ρ/hardStart D.N)
    (hInput : ShortMeanSummableInput D η i far C k P loss)
    (j : ℕ) (E : Set Level) (hTest : shortMeanTestAt D i far j E) (hE : MeasurableSet E) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ (9/4)*radius D.N*(D.ρ/hardStart D.N)^(49/50:ℝ)*(2:ℝ)^j)
    (hBand : ∀ᵐ q ∂η.restrict E, |rightCurvature D (varianceMap D q)| ≤ b)
    (hClock : ∀ θ : Measure Level, θ ≤ freeMeasure D →
      Integrable (nearClockMismatch D) θ ∧
        (∫ q, |nearClockMismatch D q| ∂θ) ≤ 64*(radius D.N)^3*(D.ρ/hardStart D.N)^(-(3/250:ℝ)))
    {K : ℝ}
    (hPay : ∀ θ : Measure Level, θ ≤ η.restrict E →
      let A := D.ρ/hardStart D.N
      let r := radius D.N
      let Z := (2:ℝ)^j
      let X := D.ρ*integratedVariance D θ/pressureBudget D.N
      Integrable (cutMeanError D P) θ →
      (∫ q, cutMeanError D P q ∂θ) ≤ earlyCutStationarityFactor D true j C k*r^3*
        (A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2) →
      D.ρ*integratedVariance D θ ≤
        2*(D.ρ*(∫ q, clipTailAt D (rankWidth r A) q ∂θ))+pressureBudget D.N*K) :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let H := rankWidth r A
    D.ρ*integratedVariance D (η.restrict E) ≤
      2*(D.ρ*(∫ q, clipTailAt D H q ∂η.restrict E))+pressureBudget D.N*K+loss j := by
  intro r A H
  let F := freeMeasure D
  let μ := η.restrict E
  let t := clipTailAt D H
  let Q := pressureBudget D.N
  have hρ := hD.2.2.1
  have hηF := hInput.dominated.trans Measure.restrict_le_self
  have hμF := (Measure.restrict_le_self (μ := η) (s := E)).trans hηF
  let : IsFiniteMeasure F := by unfold F freeMeasure; infer_instance
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le F hμF
  obtain ⟨θ,hθ,hLoss,hI,hCorr⟩ := hInput.mask_price j E b hTest hE hb hb' hBand
  let ν := μ-θ
  have hθF := hθ.trans hμF
  let : IsFiniteMeasure θ := isFiniteMeasure_of_le μ hθ
  have hId : ν+θ=μ := Measure.sub_add_cancel_of_le hθ
  have hν : ν ≤ μ := by rw [← hId]; exact Measure.le_add_right le_rfl
  have ⟨hEint,hPrice⟩ := early_cut_test_error (short:=true) D hD hC hk hA hb' hI hCorr (hClock θ hθF)
  have hS := hPay θ hθ hEint hPrice
  have hIt := clipTailAt_integrable D H μ
  have hTail := integral_mono_measure hθ (.of_forall (clipTailAt_nonneg D H)) hIt
  have hV := ((physicalTraceDecompositionV3 D hρ).varianceIntegrable).mono_measure hμF
  have hAdd := integral_add_measure (hV.mono_measure hν) (hV.mono_measure hθ)
  rw [hId] at hAdd
  change integratedVariance D μ = integratedVariance D ν+integratedVariance D θ at hAdd
  have hMulTail := mul_le_mul_of_nonneg_left hTail hρ.le
  change D.ρ*integratedVariance D μ ≤
    2*(D.ρ*(∫ q, t q ∂μ))+Q*K+loss j
  rw [hAdd,mul_add]
  change D.ρ*integratedVariance D ν ≤ loss j at hLoss
  change D.ρ*integratedVariance D θ ≤ 2*(D.ρ*(∫ q, t q ∂θ))+Q*K at hS
  linarith only [hLoss,hS,hMulTail]

end
end SKSharp.UpperFlank
