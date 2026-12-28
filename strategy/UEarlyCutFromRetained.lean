module
public import UEarlyCutSeries

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1600000 in
theorem early_cut_test_recovery (D : Trial) (hD : MomentTrial D)
    {η : Measure Level} {i : ℕ} {far C k : ℝ} {short : Bool} {P : Level → ℝ}
    (hC : 1 ≤ C) (hk : 0 ≤ k) (hA : 1 ≤ D.ρ/hardStart D.N)
    (hInput : EarlyNearMeanInput D η i far short C k P)
    (j : ℕ) (E : Set Level) (hE : MeasurableSet E) {b : ℝ}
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
      (∫ q, cutMeanError D P q ∂θ) ≤ earlyCutStationarityFactor D short j C k*r^3*
        (A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2) →
      D.ρ*integratedVariance D θ ≤
        2*(D.ρ*(∫ q, clipTailAt D (rankWidth r A) q ∂θ))+pressureBudget D.N*K) :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let H := rankWidth r A
    let Z := (2:ℝ)^j
    D.ρ*integratedVariance D (η.restrict E) ≤
      2*(D.ρ*(∫ q, clipTailAt D H q ∂η.restrict E))+
        pressureBudget D.N*(K+C*earlyMeanLog D short j k*(A^(-(1/500:ℝ))*Z^(-(1/9:ℝ)))) := by
  intro r A H Z
  let F := freeMeasure D
  let μ := η.restrict E
  let t := clipTailAt D H
  let Q := pressureBudget D.N
  have hρ := hD.2.2.1
  have hηF := hInput.dominated.trans Measure.restrict_le_self
  have hμF := (Measure.restrict_le_self (μ := η) (s := E)).trans hηF
  let : IsFiniteMeasure F := by unfold F freeMeasure; infer_instance
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le F hμF
  obtain ⟨θ,hθ,hLoss,hI,hCorr⟩ := hInput.mask_price j E b hE hb hb' hBand
  let ν := μ-θ
  have hθF := hθ.trans hμF
  let : IsFiniteMeasure θ := isFiniteMeasure_of_le μ hθ
  have hId : ν+θ=μ := Measure.sub_add_cancel_of_le hθ
  have hν : ν ≤ μ := by rw [← hId]; exact Measure.le_add_right le_rfl
  have ⟨hEint,hPrice⟩ := early_cut_test_error D hD hC hk hA hb' hI hCorr (hClock θ hθF)
  have hS := hPay θ hθ hEint hPrice
  have hIt := clipTailAt_integrable D H μ
  have hTail := integral_mono_measure hθ (.of_forall (clipTailAt_nonneg D H)) hIt
  have hV := ((physicalTraceDecompositionV3 D hρ).varianceIntegrable).mono_measure hμF
  have hAdd := integral_add_measure (hV.mono_measure hν) (hV.mono_measure hθ)
  rw [hId] at hAdd
  change integratedVariance D μ = integratedVariance D ν+integratedVariance D θ at hAdd
  have hMulTail := mul_le_mul_of_nonneg_left hTail hρ.le
  change D.ρ*integratedVariance D μ ≤
    2*(D.ρ*(∫ q, t q ∂μ))+Q*(K+C*earlyMeanLog D short j k*(A^(-(1/500:ℝ))*Z^(-(1/9:ℝ))))
  rw [hAdd,mul_add]
  change D.ρ*integratedVariance D ν ≤ C*earlyMeanLog D short j k*(Q*A^(-(1/500:ℝ))*Z^(-(1/9:ℝ))) at hLoss
  change D.ρ*integratedVariance D θ ≤ 2*(D.ρ*(∫ q, t q ∂θ))+Q*K at hS
  linarith only [hLoss,hS,hMulTail]

end
end SKSharp.UpperFlank
