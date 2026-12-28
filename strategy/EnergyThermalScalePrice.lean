module
public import EnergyThermalRankApply

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 865000
set_option backward.isDefEq.respectTransparency false

def thermalTraceConstant (β A C : ℝ) : ℝ := (4*scalarFieldSquareConstant β/A)*16*(2*C)
def thermalResolutionConstant (A G : ℝ) : ℝ := 34560*G/A^2
def thermalFutureConstant (β A C G : ℝ) : ℝ := (4*β^2)*(4*C^2*thermalResolutionConstant A G)
def thermalOrderedConstant (β A C G : ℝ) : ℝ :=
  (8*(laterScalarConstant β+signedTripleConstant β)*√((16/A)*C)+
    (4*(laterScalarConstant β+2*signedTripleConstant β))*(4*C*(1+C)*√(thermalResolutionConstant A G)))*√(2*C)+
      (16*β^2)*(6*C^2*√(thermalResolutionConstant A G))*√C

theorem scalarThermalConstants_mono {β β₀ : ℝ} (hβ : β^2 ≤ β₀^2) :
    scalarFieldSquareConstant β ≤ scalarFieldSquareConstant β₀ ∧
      laterScalarConstant β ≤ laterScalarConstant β₀ ∧ signedTripleConstant β ≤ signedTripleConstant β₀ := by
  have h₄ := pow_le_pow_left₀ (sq_nonneg β) hβ 2
  have h₈ := pow_le_pow_left₀ (sq_nonneg (β^2)) h₄ 2
  have hS : scalarFieldSquareConstant β ≤ scalarFieldSquareConstant β₀ := by
    unfold scalarFieldSquareConstant
    apply Real.sqrt_le_sqrt
    nlinarith only [h₄,h₈]
  have hE : Real.exp (β^2) ≤ Real.exp (β₀^2) := Real.exp_le_exp.mpr hβ
  have hB : 0 ≤ scalarFieldSquareConstant β := Real.sqrt_nonneg _
  refine ⟨hS,?_,?_⟩
  · unfold laterScalarConstant
    gcongr
  · unfold signedTripleConstant
    gcongr

theorem thermalTraceConstant_nonneg (β A C : ℝ) (hA : 0 < A) (hC : 0 ≤ C) :
    0 ≤ thermalTraceConstant β A C := by
  unfold thermalTraceConstant scalarFieldSquareConstant
  positivity

theorem thermalFutureConstant_nonneg (β A C G : ℝ) (hG : 0 ≤ G) :
    0 ≤ thermalFutureConstant β A C G := by
  unfold thermalFutureConstant thermalResolutionConstant
  positivity

theorem thermalOrderedConstant_nonneg (β A C G : ℝ) (hC : 0 ≤ C) :
    0 ≤ thermalOrderedConstant β A C G := by
  unfold thermalOrderedConstant
  positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]

theorem thermalTraceFutureCost_le (D : Trial) {β A C G v : ℝ} (hβ : (thermalBeta D)^2 ≤ β^2)
    (ht : 0 < D.ρ) (hA : 0 < A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hv : 0 < v) :
    thermalTraceCost D A C v+thermalFutureCost D A C G v ≤
      (thermalTraceConstant β A C+thermalFutureConstant β A C G)/(clockMass D.N D.β D.ρ*v) := by
  let M := clockMass D.N D.β D.ρ
  have hM : 0 < M := by unfold M clockMass fieldSpeed; positivity [D.positiveSize,D.positiveBeta,ht]
  have hS := (scalarThermalConstants_mono hβ).1
  unfold thermalTraceCost thermalFutureCost resolutionPrice
  change (4*scalarFieldSquareConstant (thermalBeta D)/A)*(16/M)*(2*C/v)+
    (4*(thermalBeta D)^2)*(4*C^2*(34560*G/(M*A^2))/v) ≤ _
  have hT : (4*scalarFieldSquareConstant (thermalBeta D)/A)*(16/M)*(2*C/v) ≤
      (4*scalarFieldSquareConstant β/A)*(16/M)*(2*C/v) := by gcongr
  have hF : (4*(thermalBeta D)^2)*(4*C^2*(34560*G/(M*A^2))/v) ≤
      (4*β^2)*(4*C^2*(34560*G/(M*A^2))/v) := by gcongr
  exact (add_le_add hT hF).trans_eq (by unfold thermalTraceConstant thermalFutureConstant thermalResolutionConstant; ring)

theorem thermalOrderedSlope_le (D : Trial) {β A C G v : ℝ} (hβ : (thermalBeta D)^2 ≤ β^2)
    (ht : 0 < D.ρ) (hA : 0 < A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hv : 0 < v) (hv₁ : v ≤ 1) :
    thermalOrderedSlope D A C G v ≤
      thermalOrderedConstant β A C G*√((1+Real.log (1/v))/(clockMass D.N D.β D.ρ*v)) := by
  let M := clockMass D.N D.β D.ρ
  let Λ := 1+Real.log (1/v)
  let U := (16/A)*C
  let R := thermalResolutionConstant A G
  let L₀ := laterScalarConstant (thermalBeta D)
  let S₀ := signedTripleConstant (thermalBeta D)
  have hM : 0 < M := by unfold M clockMass fieldSpeed; positivity [D.positiveSize,D.positiveBeta,ht]
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div₀ hv).mpr hv₁))
  have hΛ₀ := zero_le_one.trans hΛ
  have hΛr : 1 ≤ √Λ := (by norm_num : (1:ℝ) = √1).le.trans (Real.sqrt_le_sqrt hΛ)
  have hU : 0 ≤ U := by unfold U; positivity
  have hR : 0 ≤ R := by unfold R thermalResolutionConstant; positivity
  have hL₀ : 0 ≤ L₀ := laterScalarConstant_nonneg _
  have hS₀ : 0 ≤ S₀ := signedTripleConstant_nonneg _
  have hRa : resolutionPrice D A G = R/M := by unfold resolutionPrice R thermalResolutionConstant M; ring
  have hUa : (16/M)/A*C*Λ = (U*Λ)/M := by unfold U; ring
  have hLs : (L₀+S₀) ≤ laterScalarConstant β+signedTripleConstant β :=
    add_le_add (scalarThermalConstants_mono hβ).2.1 (scalarThermalConstants_mono hβ).2.2
  have hSs : L₀+2*S₀ ≤ laterScalarConstant β+2*signedTripleConstant β :=
    add_le_add (scalarThermalConstants_mono hβ).2.1 (mul_le_mul_of_nonneg_left (scalarThermalConstants_mono hβ).2.2 (by norm_num))
  unfold thermalOrderedSlope
  change (8*(L₀+S₀)*√((16/M)/A*C*Λ)+(4*(L₀+2*S₀))*(4*C*(1+C)*√(resolutionPrice D A G)))*√(2*C/v)
    +(16*(thermalBeta D)^2)*(6*C^2*√(resolutionPrice D A G)/√v)*√C ≤ _
  rw [hUa,hRa,Real.sqrt_div (mul_nonneg hU hΛ₀),Real.sqrt_mul hU,Real.sqrt_div hR,
    Real.sqrt_div (mul_nonneg (by norm_num) hC), Real.sqrt_div hΛ₀, Real.sqrt_mul hM.le]
  let P := 8*(laterScalarConstant β+signedTripleConstant β)*√U
  let Q := (4*(laterScalarConstant β+2*signedTripleConstant β))*(4*C*(1+C)*√R)
  let S := (16*β^2)*(6*C^2*√R)*√C
  have hP : 0 ≤ P := by unfold P; positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  have hQ : 0 ≤ Q := by unfold Q; positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  have hS : 0 ≤ S := by unfold S; positivity
  calc
    _ ≤ (P*√Λ/√M+Q/√M)*(√(2*C)/√v)+S/(√M*√v) := by
      have heP : 8*(L₀+S₀)*(√U*√Λ/√M) ≤ P*√Λ/√M := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLs (by norm_num)) (by positivity)).trans_eq ?_
        unfold P
        ring
      have heQ : 4*(L₀+2*S₀)*(4*C*(1+C)*(√R/√M)) ≤ Q/√M := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSs (by norm_num)) (by positivity)).trans_eq ?_
        unfold Q
        ring
      have heS : 16*(thermalBeta D)^2*(6*C^2*(√R/√M)/√v)*√C ≤ S/(√M*√v) := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by norm_num))
          (by positivity)) (Real.sqrt_nonneg _)).trans_eq ?_
        unfold S
        ring
      exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add heP heQ) (by positivity)) heS
    _ ≤ (P*√Λ/√M+Q*√Λ/√M)*(√(2*C)/√v)+S*√Λ/(√M*√v) := by
      have hq : Q ≤ Q*√Λ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hΛr hQ
      have hs : S ≤ S*√Λ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hΛr hS
      exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (div_le_div_of_nonneg_right hq (Real.sqrt_nonneg _))) (by positivity))
        (div_le_div_of_nonneg_right hs (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    _ = _ := by unfold thermalOrderedConstant P Q S; ring

end
end SKSharp.Thermal
