module
public import ULongSignedPrice
public import ULongRecoveryScale
public import UPairCountScale
public import UNativeNearData
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical BigOperators ENNReal Topology

namespace SKSharp.UpperFlank
noncomputable section

open private farClockMass from UFarActual

theorem longGap_measurable (D : Trial) (clock : VarianceClockGeometry D) : Measurable (multiplierGap D) := by
  have hSpeed := clock.2.2.1
  obtain ⟨e,he⟩ := clock.2.2.2.1
  have hv : Continuous (varianceMap D) := (funext he) ▸ e.continuous
  have hEval : Continuous (fun q : Level => HexagonPaper.scalarVarianceK (scalarSpeed D)
      (imageProfile D) (q:ℝ)) := by
    simp_rw [HexagonPaper.scalarVarianceK_eq_GammaPrime _ hSpeed]
    exact (FRSB.continuousOn_GammaPrime _ (Real.sqrt_pos.mpr hSpeed).ne' _).comp_continuous
      continuous_subtype_val (fun q => q.property)
  exact (continuous_const.sub (continuous_const.mul (hEval.comp hv))).measurable

theorem orderedDifference_integrable {D : Trial} (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H)
    {π : Measure (Level × Level)} [IsFiniteMeasure π] {w : Level → ℝ} (hw : Measurable w)
    (hWeight : ∀ᵐ z ∂π, |w z.1| ≤ 2*D.ρ ∧ |w z.2| ≤ 2*D.ρ) :
    Integrable (shortCovarianceDifference D H w) π := by
  have hC := clippedCovarianceAt_measurable D hρ H
  have hDiag : Measurable (diagonalMap : Level × Level → Level × Level) := measurable_snd.prodMk measurable_snd
  have hm : Measurable (shortCovarianceDifference D H w) :=
    ((hw.comp measurable_snd).mul (hC.comp hDiag)).sub ((hw.comp measurable_fst).mul hC)
  refine Integrable.of_bound hm.aestronglyMeasurable (8*D.ρ*H) (hWeight.mono fun z hz => ?_)
  rw [Real.norm_eq_abs,shortCovarianceDifference,shortOrderedCovariance]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul hz.2 (clippedCovarianceAt_abs_le D hH z.2 z.2) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hz.1 (clippedCovarianceAt_abs_le D hH z.1 z.2) (abs_nonneg _) (by positivity)
  linarith only [h₁,h₂]

private theorem recovery_tail_from_mass {D : Trial} {η : Measure Level} [IsFiniteMeasure η]
    (hη : η ≤ freeMeasure D) {π : Measure (Level × Level)} {T : Measure Level} {A : ℝ}
    (hA : 1 ≤ A) (hEarly : π.map Prod.snd ≤ η) (hOwned : π.map Prod.snd+T = η)
    (hExact : T.real univ = η.real univ/(2:ℝ)^(recoveryDepth A)) :
    (η-π.map Prod.snd).real univ ≤ A^(-(20:ℝ)) := by
  let p := π.map Prod.snd
  let : IsFiniteMeasure p := isFiniteMeasure_of_le _ hEarly
  have hE : η-p = T := by conv_lhs => rw [← hOwned,add_comm,Measure.add_sub_cancel]
  have hTot : freeMeasure D univ ≤ 1 := by
    rw [freeMeasure,QuantitativeFollowup.parisiFreeMeasure_univ,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ D.floorRange.1.le)
  have hMass : η.real univ ≤ 1 := by
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((hη univ).trans hTot)
  change (η-p).real univ ≤ _
  rw [hE,hExact,div_eq_mul_inv]
  exact (mul_le_of_le_one_left (by positivity) hMass).trans (recoveryDepth_tail hA)

set_option maxHeartbeats 1800000 in

theorem longRecovery_of_generations {D : Trial} (hN : 3 ≤ D.N) (hβ : 1 < D.β)
    (hρ : hardStart D.N ≤ D.ρ) (hinv : (D.N:ℝ)⁻¹ ≤ D.ρ/4)
    (clock : VarianceClockGeometry D) {η : Measure Level} (hη : η ≤ freeMeasure D)
    {ι : Type*} [Fintype ι] (L : ι → Set Level) {W C k F : ℝ} {S : Set Level} :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let H := rankWidth r A
    let B := r*A^(49/50:ℝ)
    let π := orderedPairs η L (recoveryDepth A)
    let P := pressureBudget D.N
    0 ≤ C → 41*(1+Real.log A)*(C*logSize D.N^k) ≤ F →
    F ≤ A^(1/1000:ℝ) → 4 ≤ A^(3/200:ℝ) →
    (∀ q ∈ S, |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4) →
    (∀ j < recoveryDepth A, ActualOrderedGeometry D η S H W B (orderedGeneration η L j) ∧
      LongSignedPrice D η A H B C k (orderedGeneration η L j)) →
    ActualOrderedGeometry D η S H W B π →
    π.map Prod.snd+orderedRemainder η L (recoveryDepth A) = η →
    (orderedRemainder η L (recoveryDepth A)).real univ = η.real univ/(2:ℝ)^(recoveryDepth A) →
    |∫ z, shortOrderedCovariance D H (multiplierGap D) z ∂π| +
      4*D.ρ*(∫ q, physicalThermalSquare D q ∂η)+5*D.ρ*(∫ q, clipTailAt D H q ∂η) ≤
        D.ρ/16*integratedVariance D η + F*P*A^(-(3/1000:ℝ)) →
    D.ρ*integratedVariance D η ≤ 32*P*A^(-(1/500:ℝ)) := by
  intro r A H B π P hC hCount hLog hAbs hSurvive hGen hAll hOwned hMass hExtra
  let V := integratedVariance D η
  let M := clockMass D.N D.β D.ρ
  let T := 2*H/M+P*A^(-(3/100:ℝ))+P*A^(-(1/100:ℝ))+B*H*V
  have hr := radius_pos D.positiveSize
  have hR := (sq_pos_of_pos hr).trans_le hρ
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).2 hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hEq : r^2*A = D.ρ := mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')
  have hH : 0 < H := by dsimp [H,rankWidth]; positivity
  have hP : 0 < P := pow_pos hr _
  have hV : 0 ≤ V := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hM := farClockMass D.positiveSize hβ hR
  have hM₀ : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hR)
  have hT : 0 ≤ T := by dsimp only [T,B]; positivity
  have hF : 0 ≤ F := (mul_nonneg (by linarith only [Real.log_nonneg hA])
    (mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (upperLogSize_ge_one D.N)) k))).trans hCount
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ hη
  let : IsFiniteMeasure π := hAll.finite
  have hWeights {π' : Measure (Level × Level)} (h : ActualOrderedGeometry D η S H W B π') :
      ∀ᵐ z ∂π', D.ρ/2 ≤ multiplierGap D z.2 ∧ multiplierGap D z.2 ≤ 2*D.ρ ∧
        |multiplierGap D z.1| ≤ 2*D.ρ := h.pair.mono fun z hz => by
    have hl := actualNearWeight hN hR hinv _ (hSurvive _ hz.2.1)
    have hr' := actualNearWeight hN hR hinv _ (hSurvive _ hz.2.2.1)
    exact ⟨hr'.1,hr'.2,(abs_of_nonneg ((half_pos hR).le.trans hl.1)).trans_le hl.2⟩
  have hw := longGap_measurable D clock
  have hSigned : (∫ z, shortCovarianceDifference D H (multiplierGap D) z ∂π) ≤ F*T := by
    refine (sum_ordered_generation_price η L hA (show 0 ≤ C*logSize D.N^k*T by
      exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (upperLogSize_ge_one D.N)) _)) hT)
        (shortCovarianceDifference D H (multiplierGap D)) ?_).trans ?_
    · intro j hj
      obtain ⟨hGeom,hPrice⟩ := hGen j hj
      let : IsFiniteMeasure (orderedGeneration η L j) := hGeom.finite
      exact ⟨orderedDifference_integrable hR hH.le hw ((hWeights hGeom).mono (fun z hz =>
        ⟨hz.2.2,(abs_of_nonneg ((half_pos hR).le.trans hz.1)).trans_le hz.2.1⟩)),hPrice⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCount hT
  have hMiss := recovery_tail_from_mass hη hA hAll.earlier hOwned hMass
  have hRecover := survivor_variance_recovery D hR hH.le hη π hAll.earlier hw (hWeights hAll)
  dsimp only at hRecover
  have hMiss' := mul_le_mul_of_nonneg_left hMiss (show 0 ≤ D.ρ/2*H^2 by positivity)
  have hFull : D.ρ/2*V ≤ F*T+D.ρ/16*V+F*P*A^(-(3/1000:ℝ))+(D.ρ/2)*H^2*A^(-(20:ℝ)) := by
    linarith only [hRecover,hMiss',hSigned,hExtra]
  have h := long_recovery_scale hr hA hM hV hF hLog hAbs (by rw [hEq]; exact hFull)
  rw [hEq] at h
  exact h

end
end SKSharp.UpperFlank
