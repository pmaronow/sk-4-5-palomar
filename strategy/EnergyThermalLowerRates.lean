module
public import EnergyThermalLowerAbsorb
public import EnergyThermalScalePrice
public import EnergyThermalCutoffTail
public import EnergyThermalLowerRank

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 890000
set_option backward.isDefEq.respectTransparency false

def lowerThermalTraceConstant (β A C G v Z T : ℝ) : ℝ :=
  Z*scalarFieldSquareConstant β/A*(v^2)⁻¹*T+thermalFutureConstant β A C G/v

def lowerThermalOrderedConstant (β A C G v Z T : ℝ) : ℝ :=
  let P := 2*Z*(laterScalarConstant β+signedTripleConstant β)*√(T/(A*v))
  let R := thermalResolutionConstant A G
  (P+Z*(laterScalarConstant β+2*signedTripleConstant β)*(4*C*(1+C)*√R))*√(2*C/v) +
    (16*β^2)*(6*C^2*√R/√v)*√C

def lowerThermalConstant (β A C G v Z T d E L : ℝ) : ℝ :=
  T/(A*v)^2+32*((E/v+β^2*lowerThermalTraceConstant β A C G v Z T)/d+
    ((L/√v+β^2*lowerThermalOrderedConstant β A C G v Z T)/d)^2)

theorem lowerThermalTraceConstant_le (D : Trial) {β A C G v Z T : ℝ} (hβ : (thermalBeta D)^2 ≤ β^2)
    (ht : 0 < D.ρ) (hA : 0 < A) (_hC : 0 ≤ C) (hG : 0 ≤ G) (hv : 0 < v) (hZ : 0 ≤ Z) (hT : 0 ≤ T) :
    let M := clockMass D.N D.β D.ρ
    Z*scalarFieldSquareConstant (thermalBeta D)/A*(v^2)⁻¹*(T/M)+thermalFutureCost D A C G v ≤
      lowerThermalTraceConstant β A C G v Z T/M := by
  intro M
  have hM := Energy.clockMass_pos D ht
  have hS := (scalarThermalConstants_mono hβ).1
  unfold thermalFutureCost resolutionPrice
  change Z*scalarFieldSquareConstant (thermalBeta D)/A*(v^2)⁻¹*(T/M)+
    (4*(thermalBeta D)^2)*(4*C^2*(34560*G/(M*A^2))/v) ≤ _
  calc
    _ ≤ Z*scalarFieldSquareConstant β/A*(v^2)⁻¹*(T/M)+
      (4*β^2)*(4*C^2*(34560*G/(M*A^2))/v) := by gcongr
    _ = _ := by unfold lowerThermalTraceConstant thermalFutureConstant thermalResolutionConstant; ring

theorem lowerThermalOrderedConstant_le (D : Trial) {β A C G v Z T : ℝ} (hβ : (thermalBeta D)^2 ≤ β^2)
    (ht : 0 < D.ρ) (hA : 0 < A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hv : 0 < v) (hZ : 0 ≤ Z) (hT : 0 ≤ T) :
    let M := clockMass D.N D.β D.ρ
    lowerThermalOrderedSlope D A C G v Z (T/M) ≤ lowerThermalOrderedConstant β A C G v Z T/√M := by
  intro M
  have hM := Energy.clockMass_pos D ht
  obtain ⟨_,h₁,h₂⟩ := scalarThermalConstants_mono hβ
  let R := thermalResolutionConstant A G
  have hR : 0 ≤ R := by unfold R thermalResolutionConstant; positivity
  have hb : 0 ≤ T/(A*v) := by positivity
  have hRes : resolutionPrice D A G = R/M := by unfold resolutionPrice R thermalResolutionConstant M; ring
  have hT' : T/M/(A*v) = (T/(A*v))/M := by ring
  unfold lowerThermalOrderedSlope
  dsimp only
  rw [hRes,hT',Real.sqrt_div hR,Real.sqrt_div hb]
  calc
    _ ≤ (2*Z*(laterScalarConstant β+signedTripleConstant β)*(√(T/(A*v))/√M)+
        Z*(laterScalarConstant β+2*signedTripleConstant β)*(4*C*(1+C)*(√R/√M)))*√(2*C/v)+
        (16*β^2)*(6*C^2*(√R/√M)/√v)*√C := by
      gcongr
    _ = _ := by unfold lowerThermalOrderedConstant R; ring

theorem actualThermalTail_rate_of_span (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : WeakClock D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {β A C G v Z d E L T ε : ℝ} (hv : 0 < v) (hv₁ : 2*v ≤ 1) (hd : 0 < d)
    (hA : 0 < A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hZ : 0 ≤ Z) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hα : incidentVariance D ≤ β^2) (hβ : (thermalBeta D)^2 ≤ β^2)
    (hν : CutoffMassBound (freeMeasure D) v C)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p:ℝ) v)
    (hCDF : ∀ q ∈ Icc (v/2) 1, A*q ≤ cdf D q)
    (hGap : ∀ᵐ (p : Level) ∂(freeMeasure D).restrict (cutoffBand v),
      d*(p:ℝ)^2 ≤ 1-incidentVariance D*scalarDiagonalCoefficient (thermalBeta D) (imageProfile D)
        (varianceMap D p) (cdf D p))
    (hSize : ∀ p : Level, (varianceMap D p:ℝ) ≤ Z*max (p:ℝ) v)
    (hSpan : ∀ p u : Level, p ≤ u → (varianceMap D u:ℝ)-(varianceMap D p:ℝ) ≤ 4*((u:ℝ)-(p:ℝ)+ε))
    (hTrace : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤ T/clockMass D.N D.β D.ρ)
    (hSmall : β^2*(4*β^2*ε*(v^2)⁻¹+16*β^2*ε*(C^2/v^2)) ≤ d/2)
    (hL : 0 ≤ L)
    (hError : let M := clockMass D.N D.β D.ρ
      Moving.Majorant ((freeMeasure D).restrict (cutoffBand v))
        (fun p : Level => weight v p*|longitudinal D p-
          incidentVariance D/2*SKSharp.Heat.Sites.ordinaryRun D clock ht p|)
        (E/(M*v)+(L*√(1/(M*v)))*√(cutoffEnergy D (freeMeasure D) v))) :
    (∫ p in cutoffBand (2*v), physicalThermalSquare D p ∂freeMeasure D) ≤
      lowerThermalConstant β A C G v Z T d E L/clockMass D.N D.β D.ρ := by
  let M := clockMass D.N D.β D.ρ
  let α := incidentVariance D
  let β' := thermalBeta D
  let I := cutoffEnergy D (freeMeasure D) v
  let X := lowerThermalTraceConstant β A C G v Z T
  let Y := lowerThermalOrderedConstant β A C G v Z T
  have hM := Energy.clockMass_pos D ht
  have hα₀ : 0 ≤ α := clock.2.1.le
  have hv' : v ≤ 1 := by linarith only [hv₁,hv.le]
  have hAbs : α*(4*β'^2*ε*(v^2)⁻¹+16*β'^2*ε*(C^2/v^2)) ≤ d/2 := by
    have h : α*(4*β'^2*ε*(v^2)⁻¹+16*β'^2*ε*(C^2/v^2)) ≤ β^2*(4*β^2*ε*(v^2)⁻¹+16*β^2*ε*(C^2/v^2)) := by
      gcongr
    exact h.trans hSmall
  have h := cutoffEnergy_le_of_actualRun_span D hN ht clock hAtom hv hv' hd hA hC hG hν hMean hCDF
    hGap hZ hε hSize hSpan hTrace hAbs hError
  have hX := lowerThermalTraceConstant_le D hβ ht hA hC hG hv hZ hT
  have hY := lowerThermalOrderedConstant_le D hβ ht hA hC hG hv hZ hT
  have hY'₀ : 0 ≤ lowerThermalOrderedSlope D A C G v Z (T/M) := by
    unfold lowerThermalOrderedSlope
    positivity [laterScalarConstant_nonneg β',signedTripleConstant_nonneg β']
  have he := mul_le_mul hα hX (by unfold thermalFutureCost resolutionPrice; positivity [show 0 ≤ scalarFieldSquareConstant β' from Real.sqrt_nonneg _]) (sq_nonneg β)
  have hl := mul_le_mul hα hY hY'₀ (sq_nonneg β)
  have hSqrt : √(1/(M*v)) = 1/(√M*√v) := by
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_mul hM.le]
  have hScale : I ≤ 4*((E/v+β^2*X)/d+((L/√v+β^2*Y)/d)^2)/M := by
    refine h.trans ?_
    change 4*((E/(M*v)+α*(Z*scalarFieldSquareConstant β'/A*(v^2)⁻¹*(T/M)+thermalFutureCost D A C G v))/d+
      ((L*√(1/(M*v))+α*lowerThermalOrderedSlope D A C G v Z (T/M))/d)^2) ≤ _
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_right (add_le_add le_rfl he) hd.le)
      (pow_le_pow_left₀ (div_nonneg (add_nonneg (mul_nonneg hL (Real.sqrt_nonneg _))
        (mul_nonneg hα₀ hY'₀)) hd.le) (div_le_div_of_nonneg_right (add_le_add le_rfl hl) hd.le) 2))
      (by norm_num)).trans_eq ?_
    rw [hSqrt,div_pow, show (L*(1/(√M*√v))+β^2*(Y/√M))^2 =
      (L/√v+β^2*Y)^2/(√M)^2 by ring,Real.sq_sqrt hM.le]
    ring
  have hTrans := bandTransverse_of_integratedTrace D hN ht (show 0 < 2*v by positivity)
    (A:=A/2) (by positivity) (fun q hq => by
      have h := hCDF q ⟨(by linarith only [hv.le] : v/2 ≤ 2*v).trans hq,q.property.2⟩
      exact (mul_le_mul_of_nonneg_right (show A/2 ≤ A by linarith only [hA.le]) q.property.1).trans h) hTrace
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hTail := thermalTail_le_cutoffEnergy D hN ht hv
    (meanCovarianceSquare_integrable D hN ht (ν:=freeMeasure D)).integrableOn hTrans
  refine (hTail.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hScale (by norm_num)))).trans_eq ?_
  unfold lowerThermalConstant X Y
  ring

end
end SKSharp.Thermal
