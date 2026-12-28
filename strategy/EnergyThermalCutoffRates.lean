module
public import EnergyThermalScalePrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 840000
set_option backward.isDefEq.respectTransparency false

def thermalUnweightedConstant (β A C G d E L : ℝ) : ℝ :=
  16*C/A^2 + 32*((E+β^2*(thermalTraceConstant β A C+thermalFutureConstant β A C G))/d+
    ((L+β^2*thermalOrderedConstant β A C G)/d)^2)

theorem actualThermalTail_rate (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {β A C G v d E L : ℝ} (hv : 0 < v) (hv₁ : 2*v ≤ 1) (hd : 0 < d)
    (hA : 0 < A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hα : incidentVariance D ≤ β^2) (hβ : (thermalBeta D)^2 ≤ β^2)
    (hν : CutoffMassBound (freeMeasure D) v C)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p:ℝ) v)
    (hCDF : ∀ q ∈ Icc (v/2) 1, A*q ≤ cdf D q)
    (hGap : ∀ᵐ (p : Level) ∂(freeMeasure D).restrict (cutoffBand v),
      d*(p:ℝ)^2 ≤ 1-incidentVariance D*scalarDiagonalCoefficient (thermalBeta D) (imageProfile D)
        (varianceMap D p) (cdf D p))
    (hError : let M := clockMass D.N D.β D.ρ
      Moving.Majorant ((freeMeasure D).restrict (cutoffBand v))
        (fun p : Level => weight v p*|longitudinal D p-incidentVariance D/2*ordinaryRun D clock ht p|)
        (E/(M*v)+(L*√(1/(M*v)))*√(cutoffEnergy D (freeMeasure D) v))) :
    (∫ p in cutoffBand (2*v), physicalThermalSquare D p ∂freeMeasure D) ≤
      thermalUnweightedConstant β A C G d E L*(1+Real.log (1/v))/(clockMass D.N D.β D.ρ*v) := by
  let M := clockMass D.N D.β D.ρ
  let t := M*v
  let Λ := 1+Real.log (1/v)
  let T := thermalTraceConstant β A C+thermalFutureConstant β A C G
  let O := thermalOrderedConstant β A C G
  let e := (E+β^2*T)/d
  let l := (L+β^2*O)/d
  let I := cutoffEnergy D (freeMeasure D) v
  have hM : 0 < M := by unfold M clockMass fieldSpeed; positivity [D.positiveSize,D.positiveBeta,ht]
  have htv : 0 < t := mul_pos hM hv
  have hv1 : v ≤ 1 := by linarith only [hv.le,hv₁]
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div₀ hv).mpr hv1))
  have hΛ₀ := zero_le_one.trans hΛ
  have hΛt : 0 ≤ Λ/t := div_nonneg hΛ₀ htv.le
  have hT : 0 ≤ T := add_nonneg (thermalTraceConstant_nonneg β A C hA hC) (thermalFutureConstant_nonneg β A C G hG)
  have hO := thermalOrderedConstant_nonneg β A C G hC
  have he : 0 ≤ e := by unfold e; positivity
  have hl : 0 ≤ l := by unfold l; positivity
  have hCβ : 0 ≤ incidentVariance D := clock.2.1.le
  have hF := thermalTraceFutureCost_le D hβ ht hA hC hG hv
  have hD := thermalOrderedSlope_le D hβ ht hA hC hG hv hv1
  have hI := cutoffEnergy_le_of_actualRun D hN ht clock hAtom hv hv1 hd hA hC hG hν hMean hCDF hGap hError
  have hA₁ : (E/t+incidentVariance D*(thermalTraceCost D A C v+thermalFutureCost D A C G v))/d ≤ e*(Λ/t) := by
    have hF' := (mul_le_mul_of_nonneg_left hF hCβ).trans
      (mul_le_mul_of_nonneg_right hα (div_nonneg hT htv.le))
    have hQ := div_le_div_of_nonneg_right (add_le_add (le_refl (E/t)) hF') hd.le
    calc
      _ ≤ (E/t+β^2*(T/t))/d := hQ
      _ = e*(1/t) := by unfold e; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΛ htv.le) he
  have hL₀ : 0 ≤ L*√(1/t)+incidentVariance D*thermalOrderedSlope D A C G v := by
    unfold thermalOrderedSlope
    positivity [laterScalarConstant_nonneg (thermalBeta D),signedTripleConstant_nonneg (thermalBeta D)]
  have hL₁ : (L*√(1/t)+incidentVariance D*thermalOrderedSlope D A C G v)/d ≤ l*√(Λ/t) := by
    have hF' := (mul_le_mul_of_nonneg_left hD hCβ).trans
      (mul_le_mul_of_nonneg_right hα (mul_nonneg hO (Real.sqrt_nonneg _)))
    have hV := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hΛ htv.le)) hL
    exact (div_le_div_of_nonneg_right (add_le_add hV hF') hd.le).trans_eq (by unfold l; ring)
  have hL₂ := pow_le_pow_left₀ (div_nonneg hL₀ hd.le) hL₁ 2
  rw [mul_pow,Real.sq_sqrt hΛt] at hL₂
  have hI' : I ≤ 4*(e+l^2)*(Λ/t) := by
    exact (hI.trans (mul_le_mul_of_nonneg_left (add_le_add hA₁ hL₂) (by norm_num))).trans_eq (by ring)
  have hCDF' (p : Level) (hp : p ∈ cutoffBand (2*v)) : A*(p:ℝ) ≤ cdf D p :=
    hCDF p ⟨(show v/2 ≤ 2*v by linarith only [hv.le]).trans hp,p.property.2⟩
  have hTail₀ := actualThermalTail_le_cutoffEnergy D hN ht clock hAtom hv hv₁ hA hC hν hCDF'
  have hTail₁ : (16/M)/A^2*(C/v) ≤ (16*C/A^2)*(Λ/t) := by
    have hP : 0 ≤ 16*C/A^2 := by positivity
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΛ htv.le) hP
    exact (le_of_eq (by unfold t; ring : (16/M)/A^2*(C/v) = (16*C/A^2)*(1/t))).trans h
  exact (hTail₀.trans (add_le_add hTail₁ (mul_le_mul_of_nonneg_left hI' (by norm_num)))).trans_eq (by
    unfold thermalUnweightedConstant t Λ e l T O
    ring)

end
end SKSharp.Thermal
