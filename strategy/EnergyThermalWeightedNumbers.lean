module
public import EnergyThermalWeightedSpanControl
public import EnergyThermalScalePrice
public import MovingTrace

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 880000
set_option backward.isDefEq.respectTransparency false

def weightedThermalEConstant (β v A C B T : ℝ) : ℝ :=
  4*β^2*(17280*B/A^2)*(2*C/v)+scalarFieldSquareConstant β*T

def weightedThermalLConstant (β C E K R Q S ε : ℝ) : ℝ :=
  √(K^2*(24*Moving.payment C E R S ε)) +
    (K/2)*√((C+1)*(24*S)+16^2*E) +
    (1+4*signedTripleConstant β)*√((C+1)*Q+4*E)

theorem thermalScoreRate_le_bandEnergy (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (v : ℝ) :
    (∫ q in cutoffBand v, Moving.scoreRate D q ∂freeMeasure D) ≤ 8*bandScoreEnergy D v := by
  let ν := freeMeasure D
  have _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  unfold Moving.scoreRate bandScoreEnergy
  simp_rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact setIntegral_mono_of_nonneg
    (fun q _ => integral_nonneg (Path.innovation_nonneg D q))
    (fun q _ => Moving.energy_le_score D hN ht q)
    (scoreEnergy_integrable D hN ht).integrableOn

theorem weightedThermalInterior_rates (D : Trial) (ht : 0 < D.ρ) {β v A C B T Cw Ew K R Q S ε : ℝ}
    (hβ : (thermalBeta D)^2 ≤ β^2) (hv : 0 < v) (hA : 0 < A) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hCw : 0 ≤ Cw) (hEw : 0 ≤ Ew) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hS : 0 ≤ S) (hε : 0 ≤ ε)
    (hScore : (∫ q in cutoffBand v, Moving.scoreRate D q ∂freeMeasure D) ≤
      S/clockMass D.N D.β D.ρ) :
    let M := clockMass D.N D.β D.ρ
    thermalWeightedInteriorE D v A C B (T/M) ≤ weightedThermalEConstant β v A C B T/M ∧
    thermalWeightedInteriorL D v Cw (Ew/M) K R (Q/M) (ε/M) ≤
      weightedThermalLConstant β Cw Ew K R Q S ε/√M := by
  intro M
  let β' := thermalBeta D
  have hM := clockMass_pos D ht
  obtain ⟨hSβ,_,hSigned⟩ := scalarThermalConstants_mono hβ
  constructor
  · unfold thermalWeightedInteriorE
    change 4*β'^2*(17280*B/(M*A^2))*(2*C/v)+scalarFieldSquareConstant β'*(T/M) ≤ _
    calc
      _ ≤ 4*β^2*(17280*B/(M*A^2))*(2*C/v)+scalarFieldSquareConstant β*(T/M) := by gcongr
      _ = _ := by unfold weightedThermalEConstant; ring
  · let U := ∫ q in cutoffBand v, Moving.scoreRate D q ∂freeMeasure D
    let P := K^2*(24*Moving.payment Cw Ew R S ε)
    let W := (Cw+1)*(24*S)+16^2*Ew
    let Z := (Cw+1)*Q+4*Ew
    have hP : 0 ≤ P := by unfold P Moving.payment; positivity
    have hW : 0 ≤ W := by unfold W; positivity
    have hZ : 0 ≤ Z := by unfold Z; positivity
    have hPl : K^2*(24*Moving.payment Cw (Ew/M) R U (ε/M)) ≤ P/M := by
      calc
        _ ≤ K^2*(24*Moving.payment Cw (Ew/M) R (S/M) (ε/M)) := by unfold Moving.payment; gcongr
        _ = _ := by unfold P Moving.payment; ring
    have hTw : (Cw+1)*(24*U)+16^2*(Ew/M) ≤ W/M := by
      calc
        _ ≤ (Cw+1)*(24*(S/M))+16^2*(Ew/M) := by gcongr
        _ = _ := by unfold W; ring
    have hRes : weightedResidualCoeff D ≤ 1+4*signedTripleConstant β := by unfold weightedResidualCoeff; linarith
    have hZe : (Cw+1)*(Q/M)+4*(Ew/M)=Z/M := by unfold Z; ring
    unfold thermalWeightedInteriorL
    change √(K^2*(24*Moving.payment Cw (Ew/M) R U (ε/M))) +
      K/2*√((Cw+1)*(24*U)+16^2*(Ew/M)) + weightedResidualCoeff D*√((Cw+1)*(Q/M)+4*(Ew/M)) ≤ _
    rw [hZe]
    have hh := add_le_add (add_le_add (Real.sqrt_le_sqrt hPl)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTw) (by positivity : 0 ≤ K/2)))
      (mul_le_mul_of_nonneg_right hRes (Real.sqrt_nonneg (Z/M)))
    refine hh.trans_eq ?_
    rw [Real.sqrt_div hP,Real.sqrt_div hW,Real.sqrt_div hZ]
    unfold weightedThermalLConstant P W Z
    ring

theorem weightedThermalAbsorption_rates {M α v d e l E L E₂ L₂ : ℝ}
    (hM : 0 < M) (hv : 0 < v) (hd : 0 < d) (hα : 0 ≤ α)
    (hE : e ≤ E/M) (hL : l ≤ L/√M)
    (hL₂ : 0 ≤ L₂) (hl : 0 ≤ l) :
    2*((e+α*(E₂/M))/(d*v^2)+((l+α*(L₂/√M))/(d*v^2))^2)+1/M ≤
      (2*((E+α*E₂)/(d*v^2)+((L+α*L₂)/(d*v^2))^2)+1)/M := by
  have hz : 0 ≤ d*v^2 := by positivity
  have hX : 0 ≤ (l+α*(L₂/√M))/(d*v^2) := by positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (add_le_add hE (le_refl _)) hz)
    (pow_le_pow_left₀ hX (div_le_div_of_nonneg_right (add_le_add hL (le_refl _)) hz) 2))
    (by norm_num)) (le_refl _)).trans_eq ?_
  have he : ((L/√M+α*(L₂/√M))/(d*v^2))^2 = ((L+α*L₂)/(d*v^2))^2/M := by
    rw [show (L/√M+α*(L₂/√M))/(d*v^2) = ((L+α*L₂)/(d*v^2))/√M by ring,
      div_pow,Real.sq_sqrt hM.le]
  rw [he]
  ring

end
end SKSharp.Energy
