module
public import EnergyThermalUpperApply
public import EnergyThermalSignedGeometry
public import UCoarseBand

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Path SKSharp.Moving SKSharp.LowerTruncation SKSharp.UpperFlank
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 930000
set_option backward.isDefEq.respectTransparency false

theorem thermalTail_integrated_components (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (v B : ℝ) (h : (∫ p in cutoffBand v, physicalThermalSquare D p ∂freeMeasure D) ≤ B) :
    (∫ p in cutoffBand v, meanCovarianceSquare D p ∂freeMeasure D) ≤ B ∧
    (∫ p in cutoffBand v, SKUpper.longitudinal D p ∂freeMeasure D) ≤ B := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hEq (p : Level) : physicalThermalSquare D p = meanCovarianceSquare D p+2*SKUpper.longitudinal D p :=
    (native.thermal.1 D hN ht).2 p
  have hj : Integrable (SKUpper.longitudinal D) (freeMeasure D) :=
    Integrable.of_bound (native_longitudinal_continuous D hN ht).measurable.aestronglyMeasurable 4
      (.of_forall fun p => (Real.norm_of_nonneg (native_longitudinal_nonneg D p)).trans_le (native_longitudinal_le_four D p))
  have hi : IntegrableOn (physicalThermalSquare D) (cutoffBand v) (freeMeasure D) := by
    rw [show physicalThermalSquare D = fun p => meanCovarianceSquare D p+2*SKUpper.longitudinal D p from funext hEq]
    exact ((meanCovarianceSquare_integrable D hN ht).add (hj.const_mul 2)).integrableOn
  constructor
  · refine (setIntegral_mono_of_nonneg (fun p _ => (traceChain D hN ht p).2.1) ?_ hi).trans h
    intro p _
    rw [hEq]
    linarith only [native_longitudinal_nonneg D p]
  · refine (setIntegral_mono_of_nonneg (fun p _ => native_longitudinal_nonneg D p) ?_ hi).trans h
    intro p _
    rw [hEq]
    linarith only [native_longitudinal_nonneg D p,(traceChain D hN ht p).2.1]

theorem actualUpperWeightedData {β : ℝ} (hβ : 1 < β) :
    ∃ W A C d Q S K : ℝ, 0 < W ∧ 0 < A ∧ 0 ≤ C ∧ 0 < d ∧ 0 < Q ∧ 0 < S ∧ 0 < K ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 → ρ ≤ parameter n^32 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      ∀ v : ℝ, 2*radius n^(1/4000:ℝ) ≤ v → v ≤ 1 →
        W*pressureWidth (atProfile O μ) ≤ v^2 →
      let D := atProfile O μ
      SignedThermalData D β v A C d (Q/v^2) (S/v) K 0 ∧
      Continuous (fun p : Level => cdf D p) := by
  obtain ⟨W,C,d,hW,hC,hd,hGeo⟩ := actualUpperCutoffGeometry hβ
  obtain ⟨W₁,Q₀,hW₁,hQ₀,hTherm⟩ := actualUpperThermalTail hβ
  obtain ⟨K,hK,hVar⟩ := thermalImageVariation_uniform β (zero_lt_one.trans hβ)
  let W₂ := max W (4*W₁)
  let A := 1/(2*C)
  let Q := 4*Q₀
  let S := 128/A
  have hA : 0 < A := by unfold A; positivity
  refine ⟨W₂,A,2*C,d,Q,S,K,hW.trans_le (le_max_left _ _),hA,by positivity,hd,by positivity,by positivity,hK,?_⟩
  filter_upwards [hTherm,eventually_ge_atTop (2:ℕ)] with n hNTh hn
  intro ρ hρ hHalf hρδ O hNode hOrd μ hPen v hv₀ hv₁ hWidth
  dsimp only
  let D := atProfile O μ
  let M := clockMass D.N D.β D.ρ
  have hN : 2 ≤ D.N := hNode.1.symm ▸ hn
  have ht : 0 < D.ρ := hPen.1
  have hM := clockMass_pos D ht
  have hv : 0 < v := (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (radius_pos (by omega : 0 < n)) _)).trans_le hv₀
  have hβD : D.β = β := hNode.2.1
  have hHalfD : D.ρ ≤ 1/2 := hNode.2.2.1.symm ▸ hHalf
  have hPW : 0 ≤ pressureWidth D := by
    unfold pressureWidth
    exact Real.rpow_nonneg (add_nonneg
      (div_nonneg (pow_nonneg (radius_pos D.positiveSize).le _) ht.le)
      (vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β (oldTime D) (oldTimeBound D))) _
  have hW' := (mul_le_mul_of_nonneg_right (le_max_left W (4*W₁)) hPW).trans hWidth
  have hW₁' : W₁*pressureWidth D ≤ (v/2)^2 := by
    have h := (mul_le_mul_of_nonneg_right (le_max_right W (4*W₁)) hPW).trans hWidth
    nlinarith only [h]
  obtain ⟨clock,hν,hCdf,_,hGap⟩ := hGeo n hn ρ hρ hHalf O hNode hOrd μ hPen v ⟨hv,hv₁⟩ hW'
  have hOρ : hardStart O.N ≤ O.ρ := hNode.1.symm ▸ hNode.2.2.1.symm ▸ hρ
  have hAtom := trialCenterAtomless O D hOρ hPen
  have hMass := (trialCenterClock O D hOρ hN hHalfD hPen).2
  have hμ := hMass.2.2.2.1
  have hcont : Continuous (fun p : Level => cdf D p) := by
    rw [show (fun p : Level => cdf D p) = scalarFullCDF D ∘ varianceMap D from funext (fun p => (hMass.1 p).1.symm)]
    exact (hMass.2.2.2.2.1).comp (varianceMap_continuous clock)
  have hβB := thermalSpeed_bounds D hβD hN hHalfD
  have hα := hβB.2.2.trans hβB.2.1.2
  have hβS : (thermalBeta D)^2 ≤ β^2 := by
    rw [thermalBeta,Real.sq_sqrt clock.2.2.1.le]
    exact hβB.2.1.2
  have hβL : β^2/2 ≤ (thermalBeta D)^2 := by
    rw [thermalBeta,Real.sq_sqrt clock.2.2.1.le,← hβD]
    exact thermalSpeed_half_le D hN
  obtain ⟨ha,hb⟩ := hVar D clock hμ ⟨hβL,hβS⟩
  have hU := hNTh ρ hρ hρδ O hNode hOrd μ hPen (v/2) (by linarith only [hv₀])
    (by linarith only [hv₁]) hW₁'
  dsimp only at hU
  rw [show 2*(v/2)=v by ring] at hU
  have hlog : 1+Real.log (1/(v/2)) ≤ 2/v := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1/(v/2) by positivity)
    have he : 1/(v/2)=2/v := by field_simp
    linarith only [h,he]
  have hUB : (∫ p in cutoffBand v, physicalThermalSquare D p ∂freeMeasure D) ≤ (Q/v^2)/M :=
    hU.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hQ₀.le)
      (mul_nonneg hM.le (half_pos hv).le)).trans_eq (by unfold Q; ring))
  obtain ⟨hV,hJ⟩ := thermalTail_integrated_components D hN ht v _ hUB
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hBracket : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤ 16/M := by
    refine (integral_mono_ae (meanHessianSquare_integrable D hN ht) (integrable_const _)
      (meanHessianSquare_ae_le_of_clock D ht clock hAtom)).trans ?_
    rw [integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (freeReal_mass D le_rfl)
  have hCdf' (p : Level) (hp : p ∈ cutoffBand v) : A*(p:ℝ) ≤ cdf D p :=
    hCdf p ⟨(by linarith only [hv.le] : v/2 ≤ v).trans hp,p.property.2⟩
  have hB := bandScoreEnergy_of_integratedTrace D hN ht hv hA hCdf' hBracket
  have hScore := (thermalScoreRate_le_bandEnergy D hN ht v).trans (mul_le_mul_of_nonneg_left hB (by norm_num))
  have hScore' : (∫ p in cutoffBand v, Moving.scoreRate D p ∂freeMeasure D) ≤ (S/v)/M :=
    hScore.trans_eq (by unfold S; ring)
  refine ⟨⟨clock,hAtom,⟨ht,hHalfD.trans_lt (by norm_num)⟩,hα,hβS,hCdf,hν,hGap,?_,?_,
    hV,hJ,hScore',⟨_,thermalImageVariation_mass D clock hμ,ha,hb⟩⟩,hcont⟩
  · intro p q h
    rcases lt_or_eq_of_le h with hh|rfl
    · have hφ := clock.2.2.2.2.2.2.2.1 p q hh
      simpa only [add_zero] using hφ.2
    · simp
  · rw [mul_zero,mul_zero]
    positivity

end
end SKSharp.Energy
