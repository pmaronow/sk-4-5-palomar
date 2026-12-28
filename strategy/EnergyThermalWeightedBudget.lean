module
public import EnergyThermalWeightedData
public import EnergyThermalWeightedFieldPrice
public import EnergyThermalWeightedResidualPrice
public import EnergyThermalWeightedAbsorption

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def thermalWeightedInteriorE (D : Trial) (v A C B T : ℝ) : ℝ :=
  4*(thermalBeta D)^2*(17280*B/(clockMass D.N D.β D.ρ*A^2))*(2*C/v) +
    scalarFieldSquareConstant (thermalBeta D)*T

def thermalWeightedInteriorL (D : Trial) (v C E K R Q ε : ℝ) : ℝ :=
  let S := ∫ q in cutoffBand v, Moving.scoreRate D q ∂freeMeasure D
  √(K^2*(24*Moving.payment C E R S ε)) +
    (K/2)*√((C+1)*(24*S)+16^2*E) +
    weightedResidualCoeff D*√((C+1)*Q+4*E)

variable {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]

theorem actualWeightedInterior_majorant (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (p q : X → Level) (w : ℝ) (j : ℕ)
    {v A C B T Cw Ew K R Q I ε : ℝ} {L : StieltjesFunction Level}
    (hv : 0 < v) (hA : 0 < A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hχ : χ.real univ ≤ 1) (hL : L.measure.real univ ≤ 1) (hK : 0 ≤ K)
    (hR : 1 ≤ R) (hε : 0 < ε) (hEnd : Moving.Endpoint χ p R)
    (hp : ∀ᵐ z ∂χ, p z ∈ cutoffBand v)
    (hν : CutoffMassBound (freeMeasure D) v C) (hCDF : ∀ z ∈ Icc (v/2) 1, A*z ≤ cdf D z)
    (hQ : (∫ q in cutoffBand v, longitudinal D q ∂freeMeasure D) ≤ Q)
    (hB₂ : ∀ᵐ z ∂χ, (∫ ω, Path.sidePair D (q z) w (2*j) ω ∂Path.law D) ≤ B^2)
    (hT : Moving.Majorant χ (fun z => ∫ ω : Path.Point D,
      pairProjection D (p z) (q z) w j ω*V D (p z) ω ∂Path.law D) T)
    (hW : Moving.Weight (Path.law D) χ
      (fun z => (Path.law D)[Path.sidePair D (q z) w j|Path.past D (min (p z) (q z))]) Cw Ew)
    (ha : ∀ᵐ z ∂χ, Moving.Change L K (fun t => laterScalarWeight D (thermalBeta D) (p z) (max (p z) t)))
    (hb : ∀ᵐ z ∂χ, ∀ t, p z ≤ t →
      Moving.Change L K (fun u => twigScalarWeight D (thermalBeta D) (p z) t (max t u)))
    (hI : Moving.Majorant χ (fun z => weightedJ D (p z) (q z) w j) I) :
    let H := fun z => rawThermalWeight D (p z) (q z) w j
    Moving.Majorant χ (fun z =>
      weightedRetainedFuture D (p z) (H z)+weightedRetainedTrace D (p z) (H z)+
        thermalLaterWeighted D (p z) (H z)/2)
      (thermalWeightedInteriorE D v A C B T+thermalWeightedInteriorL D v Cw Ew K R Q ε*√I) := by
  intro H
  let α := thermalBeta D
  let F := 4*α^2*(17280*B/(clockMass D.N D.β D.ρ*A^2))*(2*C/v)
  have hF₀ : 0 ≤ F := by
    have := clockMass_pos D ht
    unfold F
    positivity
  have hF : Moving.Majorant χ (fun z => weightedRetainedFuture D (p z) (H z)) F := by
    refine ⟨fun _ => F,integrable_const F,?_,?_⟩
    · rw [integral_const,smul_eq_mul]
      exact mul_le_of_le_one_left hF₀ hχ
    · filter_upwards [hp,hB₂] with z hpz hz
      have hd := rawThermalWeight_data D hN ht (p z) (q z) w j
      exact ⟨hF₀,weightedRetainedFuture_le D hN ht clock hv hpz hA hC hν hCDF hd.1 hd.2.1 hd.2.2.1 hB (hd.2.2.2.trans hz)⟩
  have hS : 0 ≤ scalarFieldSquareConstant α := by unfold scalarFieldSquareConstant; positivity
  have hTrace : Moving.Majorant χ (fun z => weightedRetainedTrace D (p z) (H z))
      (scalarFieldSquareConstant α*T) := by
    refine (hT.scale hS).mono (.of_forall fun z => ?_)
    obtain ⟨B',hB',hBound⟩ := rawThermalWeight_bounded D (p z) (q z) w j
    have h₀ := (rawThermalWeight_data D hN ht (p z) (q z) w j).2.2.1
    have hm := (rawThermalWeight_adapted D (p z) (q z) w j).mono (vectorSpinPast_le _ _) le_rfl
    have he := integral_congr_ae ((rawThermalWeight_eq_projection D hN ht (p z) (q z) w j).mono fun ω hω =>
      congrArg (fun x : ℝ => x*V D (p z) ω) hω)
    exact (weightedRetainedTrace_le D hN ht clock (p z) hm hB' hBound h₀).trans_eq
      (congrArg (scalarFieldSquareConstant α * ·) he)
  have hW' := rawThermalWeight_weight D hN ht p q w j hW
  have hI' : Moving.Majorant χ (fun z => weightedLongitudinal D (p z) (H z)) I :=
    hI.mono (.of_forall fun z => le_of_eq (weightedLongitudinal_raw_eq D hN ht (p z) (q z) w j))
  have hRaw : ∀ z, Measurable[brownianPast D (p z)] (H z) ∧
      ∃ B' : ℝ, 0 ≤ B' ∧ ∀ᵐ ω ∂physicalLaw D, ‖H z ω‖ ≤ B' := fun z =>
    ⟨rawThermalWeight_adapted D (p z) (q z) w j,rawThermalWeight_bounded D (p z) (q z) w j⟩
  have hPlant := weightedLaterPlant_majorant D hN ht p H hχ hL hR hε hEnd hW' hI' hp ha
  have hTwig := weightedLaterTwig_majorant D hN ht p H hχ hL hK hW'
    (.of_forall fun z => ⟨(hRaw z).1,let ⟨B',_,h⟩ := (hRaw z).2; ⟨B',h⟩⟩) hI' hp hb
  have hRes := weightedLaterResidual_majorant D hN ht clock p H hχ hp hW'
    (.of_forall fun z => (hRaw z).1) hQ hI'
  have hOther := (((hF.add hTrace).add hPlant).add hTwig).add hRes
  refine (hOther.mono (.of_forall fun z => ?_)).enlarge (le_of_eq ?_)
  · obtain ⟨hm,B',hB',hBound⟩ := hRaw z
    rw [thermalLaterWeighted_div_two_eq D hN ht clock (p z) hm hB' hBound]
    simp only [Pi.add_apply]
    linarith only [le_abs_self (weightedLaterPlant D (p z) (H z)),
      le_abs_self (weightedLaterTwig D (p z) (H z)),
      le_abs_self (∫ t in Ioi (p z), weightedLaterResidualKernel D (p z) t (H z) ∂freeMeasure D)]
  · unfold thermalWeightedInteriorE thermalWeightedInteriorL F
    ring

end
end SKSharp.Energy
