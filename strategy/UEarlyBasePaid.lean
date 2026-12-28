module
public import UTopBand
public import UWideTail

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

private theorem early_root36 {n : ℕ} (hn : 0 < n) : (root n)^36 = (radius n)^(9/25:ℝ) := by
  rw [← root_pow n,← Real.rpow_natCast (root n) 100,← Real.rpow_mul (root_pos hn).le,
    show (100:ℕ)*(9/25:ℝ) = (36:ℕ) by norm_num,Real.rpow_natCast]

private theorem log_factor_cap {A : ℝ} (hA : 1 ≤ A) :
    (1+Real.log A)*A^(-(1/250:ℝ)) ≤ 501*A^(-(1/1000:ℝ)) := by
  have hAp := zero_lt_one.trans_le hA
  have hLog := Real.log_le_rpow_div hAp.le (by norm_num : (0:ℝ)<1/500)
  have hA' := Real.one_le_rpow hA (by norm_num : (0:ℝ)≤1/500)
  have hL : 1+Real.log A ≤ 501*A^(1/500:ℝ) := by linarith only [hLog,hA']
  calc
    _ ≤ (501*A^(1/500:ℝ))*A^(-(1/250:ℝ)) := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hAp.le _)
    _ = 501*A^(-(1/500:ℝ)) := by
      rw [mul_assoc,← Real.rpow_add hAp,show (1/500:ℝ)+ -(1/250)=-(1/500) by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by norm_num)

private theorem band_mean_range {D : Trial} {i : ℕ} {top C Δ : ℝ}
    (F : CDFControls D top C Δ) (hΔ : Δ ≤ bandValue D.s i)
    {G : ℝ → ℝ} (hD : Penalized D G) {η : Measure Level}
    (hη : η ≤ (freeMeasure D).restrict (cdfBand D i)) :
    ∀ᵐ q ∂η, expectedSelfOverlap D q ≤ (12*C)*bandValue D.s i := by
  let v := bandValue D.s i
  have hBorel : MeasurableSet (cdfBand D i) :=
    (show (cdfBand D i).OrdConnected from ⟨Geometry.cdfBand_interval D i⟩).measurableSet
  have hBand := ae_mono hη (ae_restrict_mem hBorel)
  have hSupp := ae_mono (hη.trans Measure.restrict_le_self) (Measure.support_mem_ae (μ:=freeMeasure D))
  obtain ⟨hZero,hSlope⟩ := native.slope.1 D G hD
  filter_upwards [hBand,hSupp] with q hq hqs
  have hCDF : cdf D q ≤ 2*v := by
    rcases hq.2.2 with ha | ⟨ha,he⟩
    · exact ha.le
    · rw [he]; exact ha.le
  have hqV := (F.growth q q.property).trans
    (mul_le_mul_of_nonneg_left (add_le_add hCDF hΔ) (zero_le_one.trans F.constant))
  have hs := hSlope q hqs 0
  change |expectedSelfOverlap D 0-expectedSelfOverlap D q| ≤ 4*|0-(q:ℝ)| at hs
  rw [hZero,zero_sub,zero_sub,abs_neg,abs_neg,abs_of_nonneg q.property.1,
    abs_of_nonneg (mean_bounds D q).1] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left hqV (by norm_num : (0:ℝ)≤4)).trans_eq (by ring))

set_option maxHeartbeats 2500000 in
theorem earlyBaseBand_paid {β : ℝ} (hβ : 1 < β) :
    ∃ top C Cw Q A₀ Cbase G : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ C ∧ 1 ≤ Cw ∧ 1 ≤ Q ∧
      1 ≤ A₀ ∧ 0 < Cbase ∧ 0 < G ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let r := radius n
      let A := ρ/hardStart n
      let Δ := Cw*pressureWidth D
      CDFControls D top C Δ ∧ Δ ≤ Q*(root n)^40 ∧
      (A₀ ≤ A → A ≤ r^(-(7/20:ℝ)) →
        ∀ i : ℕ, A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
          rankWidth r A ≤ bandValue D.s i ∧
          (∫ q, clipTailAt D (rankWidth r A) q ∂(freeMeasure D).restrict (cdfBand D i)) ≤
            G*(r^2*A^(-(1001/1000:ℝ))) ∧
          ∀ far : ℝ,
            D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D i far)) ≤
            D.ρ*integratedVariance D ((baseBand O D top A i).restrict (hardNear D i far))+
              Cbase*(pressureBudget n*A^(-(1/1000:ℝ)))) := by
  obtain ⟨top,C,Cw,Q,A₀,Ctop,hTop,hC,hCw,hQ,hA₀,hCtop,getTop⟩ := early_top_band_price hβ
  have hMean : 1 ≤ 12*C := by linarith only [hC]
  obtain ⟨G,hG,getTail⟩ := actual_capped_tail_costs hβ hMean
  let Ccap := 3072*(Real.log (1+β^2)+2)+4096+16*8146
  let Cbase := Ctop+501*Ccap+G
  have hLog : 0 ≤ Real.log (1+β^2) := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  have hCcap : 0 < Ccap := by unfold Ccap; positivity
  have hCbase : 0 < Cbase := by unfold Cbase; positivity
  refine ⟨top,C,Cw,Q,A₀,Cbase,G,hTop,hC,hCw,hQ,hA₀,hCbase,hG,?_⟩
  filter_upwards [getTop,getTail,root_small_multiple (A:=Q) (p:=4) (by decide),eventually_ge_atTop 2]
    with n hTopN hTail hQ₄ hn
  intro ρ hρ ht O hO hOrd μ hp D r A Δ
  obtain ⟨hCDF,hΔ,hTopPrice⟩ := hTopN ρ hρ ht O hO hOrd μ hp
  refine ⟨hCDF,hΔ,?_⟩
  intro hALo hSpan i hv hv₁
  have hn₀ : 0 < n := by omega
  have hr : 0 < r := radius_pos hn₀
  have hA : 1 ≤ A := hA₀.trans hALo
  have hAp := zero_lt_one.trans_le hA
  have hρ₀ := (sq_pos_of_pos hr).trans_le hρ
  have hND : D.N = n := hO.1
  have hDB : D.β = β := hO.2.1
  have hρD : D.ρ = ρ := hO.2.2.1
  have hAD : O.ρ/hardStart O.N = A := by rw [hO.1,hO.2.2.1]
  have hρO : hardStart O.N ≤ O.ρ := by rw [hO.1,hO.2.2.1]; exact hρ
  have hMom : MomentTrial D := ⟨hND.symm ▸ hn,hDB.symm ▸ hβ,hp.1,(native.slope.1 D (trialCenter O) hp).2⟩
  have hMatch : capBlockWidth O = rankWidth r A := by unfold capBlockWidth; rw [hAD,hO.1]
  obtain ⟨hRank,hH⟩ := cappedBand_scales hr (radius_le hn₀) hA hSpan hv
  have hΔv : Δ ≤ bandValue D.s i := by
    refine hΔ.trans ?_
    rw [show (40:ℕ)=4+36 by decide,pow_add,← mul_assoc]
    refine (mul_le_of_le_one_left (by positivity [root_pos hn₀]) hQ₄).trans ?_
    rw [early_root36 hn₀]
    exact hRank
  let ν := (freeMeasure D).restrict (cdfBand D i)
  have hTailBand := hTail ρ hρ ht O hO hOrd μ hp hSpan i hv hv₁ ν le_rfl
    (band_mean_range hCDF hΔv hp le_rfl)
  refine ⟨hH,hTailBand,?_⟩
  intro far
  obtain ⟨clock,mass⟩ := trialCenterClock O D hρO hMom.1 (hρD.symm ▸ ht) hp
  let H := rankWidth r A
  let η := capBandLaw O D i
  let P := pressureBudget n
  let p := P*A^(-(1/1000:ℝ))
  have hP : 0 ≤ P := pow_nonneg hr.le 4
  have hR : D.ρ = r^2*A := by rw [hρD]; exact (mul_div_cancel₀ _ (sq_pos_of_pos hr).ne').symm
  have hDom := earlyBaseBand_complement_on_near O D i top A far clock mass (by rw [hMatch]; unfold rankWidth; positivity)
  have hI := (physicalTraceDecompositionV3 D hMom.2.2.1).varianceIntegrable
  have hIcap := hI.mono_measure ((capBandLaw_le_band O D i).trans Measure.restrict_le_self)
  have hIbase : Integrable (varianceIntegrand D) ((baseBand O D top A i).restrict (hardNear D i far)) :=
    (hI.mono_measure ((baseBand_le O D top A i).2.trans Measure.restrict_le_self)).restrict
  have hItop : Integrable (varianceIntegrand D) (topBandLaw D i top A) := hI.restrict
  have hSum := integral_mono_measure hDom
    (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((hIbase.add_measure hItop).add_measure hIcap)
  change (∫ q, varianceIntegrand D q ∂(freeMeasure D).restrict (hardNear D i far)) ≤
    ∫ q, varianceIntegrand D q ∂((baseBand O D top A i).restrict (hardNear D i far)+
      topBandLaw D i top A+capBandLaw O D i) at hSum
  rw [integral_add_measure (hIbase.add_measure hItop) hIcap,integral_add_measure hIbase hItop] at hSum
  have hCap := cappedBand_price O hρO i μ hOrd hp hMom hv₁ (hMatch.symm ▸ hH)
  change D.ρ*integratedVariance D η ≤
    (3072*(Real.log (1+D.β^2)+2)+4096+16*8146)*(1+Real.log (O.ρ/hardStart O.N))*
      (pressureBudget D.N*(O.ρ/hardStart O.N)^(-(1/250:ℝ))) + D.ρ*(∫ q, clipTailAt D (capBlockWidth O) q ∂η) at hCap
  rw [hAD,hMatch,hND,hDB] at hCap
  have hTA := hTail ρ hρ ht O hO hOrd μ hp hSpan i hv hv₁ η (capBandLaw_le_band O D i)
    (band_mean_range hCDF hΔv hp (capBandLaw_le_band O D i))
  have hT := mul_le_mul_of_nonneg_left hTA hMom.2.2.1.le
  rw [hR] at hT
  have hAT : A*A^(-(1001/1000:ℝ)) = A^(-(1/1000:ℝ)) := by
    conv_lhs => lhs; rw [← Real.rpow_one A]
    rw [← Real.rpow_add hAp,show (1:ℝ)+ -(1001/1000)=-(1/1000) by norm_num]
  have hTPaid : D.ρ*(∫ q, clipTailAt D H q ∂η) ≤ G*p := by
    rw [hR]
    refine hT.trans_eq ?_
    change r^2*A*(G*(r^2*A^(-(1001/1000:ℝ)))) = G*(r^4*A^(-(1/1000:ℝ)))
    linear_combination G*r^4*hAT
  have hCapPaid : D.ρ*integratedVariance D η ≤ (501*Ccap+G)*p := by
    have hLog := mul_le_mul_of_nonneg_left (log_factor_cap hA) (mul_nonneg hCcap.le hP)
    exact hCap.trans (by unfold Ccap at hLog ⊢; unfold p at hTPaid ⊢; nlinarith only [hLog,hTPaid])
  have hTop := hTopPrice hALo hSpan i
  have hTopPaid : D.ρ*integratedVariance D (topBandLaw D i top A) ≤ Ctop*p :=
    hTop.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hP) hCtop.le)
  have hAll := mul_le_mul_of_nonneg_left hSum hMom.2.2.1.le
  change D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D i far)) ≤
    D.ρ*(integratedVariance D ((baseBand O D top A i).restrict (hardNear D i far))+
      integratedVariance D (topBandLaw D i top A)+integratedVariance D η) at hAll
  change _ ≤ D.ρ*integratedVariance D ((baseBand O D top A i).restrict (hardNear D i far))+Cbase*p
  unfold Cbase
  linear_combination (norm := ring_nf) hAll+hCapPaid+hTopPaid; norm_num

end
end SKSharp.UpperFlank
