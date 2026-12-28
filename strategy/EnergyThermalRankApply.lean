module
public import EnergyThermalRankBounds

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat.Spine
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem thermalRankTest (D : Trial) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hCDF : Continuous (fun q : Level => cdf D q)) :
    RankTest D (rankCharge D d) (rankBump D d) (1+d⁻¹) 2 := by
  have hB := rankBump_integral D hd hd₁ hCDF
  refine ⟨rankCharge_continuous D hCDF,fun _ => rfl,rankBump_nonneg D hd,rankBump_top D hd hd₁,hB.1,
    by positivity,?_,hB.2⟩
  intro q
  have hC : 0 ≤ rankCharge D d q := add_nonneg zero_le_one (rankBump_nonneg D hd q)
  rw [Real.norm_of_nonneg hC]
  exact add_le_add le_rfl (rankBump_le D hd q)

theorem actualRankCutoffResidual_le_thermalCost (D : Trial) {n : ℕ}
    (hn : 0 < n) (hN : D.N=n+1) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (clock : VarianceClockGeometry D)
    (hAtom : ∀ q, freeMeasure D {q} = 0)
    {v A C β₀ K : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hA : 0 < A) (hC : 0 ≤ C)
    (hν : CutoffMassBound (freeMeasure D) v C) (hCDF : ∀ q ∈ cutoffBand v, A*(q:ℝ) ≤ cdf D q)
    (hNv : (D.N:ℝ)⁻¹ ≤ v) (hM : clockMass D.N D.β D.ρ ≤ (D.N:ℝ)*v)
    (hα : incidentVariance D ∈ Icc 0 (β₀^2)) (hSpeed : scalarSpeed D ≤ β₀^2) (hβ : D.β^2 ≤ β₀^2)
    {c g : Level → ℝ} (R : RankTest D c g K 2) (hBase : ∀ p ∈ cutoffBand v, g p = 0)
    (hFour : rankFourthIntegral D c ≤ v^3/clockMass D.N D.β D.ρ) :
    let M := clockMass D.N D.β D.ρ
    Moving.Majorant ((freeMeasure D).restrict (cutoffBand v))
      (fun p : Level => weight v p*|longitudinal D p-incidentVariance D/2*ordinaryRun D clock ht.1 p|)
      (thermalRankEConstant β₀ A C/(M*v)+(thermalRankLConstant β₀*√(1/(M*v)))*
        √(cutoffEnergy D (freeMeasure D) v)) := by
  intro M
  have hM₀ : 0 < M := by unfold M clockMass fieldSpeed; positivity [D.positiveSize,D.positiveBeta,ht.1]
  have hG := thermal_rankPaid_le D hv hv₁ hM₀ hM hNv hα hFour
  have hp := thermalRankResidual_prices D hN hv hv₁ hM₀ hM hA hC hSpeed hβ hG
  have hh := actualRankCutoffResidual D hn hN ht clock hAtom hv hv₁ hA hC hν hCDF R hBase hFour
  exact hh.enlarge (add_le_add hp.1 (mul_le_mul_of_nonneg_right hp.2 (Real.sqrt_nonneg _)))

end
end SKSharp.Thermal
