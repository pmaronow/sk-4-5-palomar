module
public import EnergyThermalWeightedSpanBudget

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 920000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]

theorem actual_weighted_thermal_of_span (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : WeakClock D) (hAtom : ∀ u, freeMeasure D {u} = 0)
    (p q : X → Level) (w : ℝ) (j : ℕ)
    {v d A C B T Cw Ew K R Q ε E₁ L₁ s e : ℝ} {L : StieltjesFunction Level}
    (hv : 0 < v) (hd : 0 < d) (hA : 0 < A) (hC : 0 ≤ C) (hB : 0 ≤ B) (hT₀ : 0 ≤ T)
    (hχ : χ.real univ ≤ 1) (hL : L.measure.real univ ≤ 1) (hK : 0 ≤ K)
    (hR : 1 ≤ R) (hε : 0 < ε) (hs : 0 < s) (hEnd : Moving.Endpoint χ p R)
    (hE₁ : 0 ≤ E₁)
    (hp : ∀ᵐ z ∂χ, p z < 1)
    (hGap : ∀ᵐ z ∂χ, v ≤ (p z:ℝ) ∧ d*(p z:ℝ)^2 ≤ 1-incidentVariance D*
      scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D (p z)) (cdf D (p z)))
    (he : 0 ≤ e) (hSpan : ∀ᵐ z ∂χ, ∀ u : Level, p z ≤ u →
      (varianceMap D u:ℝ)-(varianceMap D (p z):ℝ) ≤ 4*((u:ℝ)-(p z:ℝ)+e))
    (hFix : incidentVariance D*(4*(thermalBeta D)^2*e) ≤ d*v^2/4)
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
    (hCompare : ∀ I : ℝ, 0 ≤ I → Moving.Majorant χ (fun z => weightedJ D (p z) (q z) w j) I →
      Moving.Majorant χ (fun z => |weightedJ D (p z) (q z) w j -
        incidentVariance D/2*prefixRun D clock ht (p z) (q z) w j|) (E₁+L₁*√I)) :
    let E₂ := thermalWeightedInteriorE D v A C B T
    let L₂ := thermalWeightedInteriorL D v Cw Ew K R Q ε
    Moving.Majorant χ (fun z => weightedJ D (p z) (q z) w j)
      (2*((E₁+incidentVariance D*E₂)/(d*v^2)+((L₁+incidentVariance D*L₂)/(d*v^2))^2)+s) := by
  intro E₂ L₂
  let H := fun z => rawThermalWeight D (p z) (q z) w j
  let F := fun z => weightedRetainedFuture D (p z) (H z)+weightedRetainedTrace D (p z) (H z)+
    thermalLaterWeighted D (p z) (H z)/2
  have hE₂ : 0 ≤ E₂ := by
    have := clockMass_pos D ht
    unfold E₂ thermalWeightedInteriorE scalarFieldSquareConstant
    positivity
  have hEq := hp.mono fun z hz => prefixRun_div_two_eq D clock hN ht hAtom hz (q z) w j
  refine weighted_thermal_absorption D hN ht clock p q w j F hv hd hs hχ hE₁ hE₂ hGap hFix hW hEq hCompare ?_
  intro I _ hI
  exact actualWeightedInterior_majorant_of_span D hN ht clock p q w j hv hA hC hB hχ hL hK hR hε hEnd
    (hGap.mono fun _ h => h.1) he hSpan hν hCDF hQ hB₂ hT hW ha hb hI

end
end SKSharp.Energy
