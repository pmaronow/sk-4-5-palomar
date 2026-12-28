module
public import ScoreBounds

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Planted
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

namespace Test
variable (T : Test)

variable {K B : ℝ} (hr : T.Regular K B)
    (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (S : ℕ → Test) (hreg : ∀ i, (S i).Regular K B) (hj : ∀ i, (S i).j = T.j)
    (hlim : ∀ᵐ q ∂parisiFreeMeasure μ a,
      Tendsto (fun i => (S i).κ (round i q)) atTop (𝓝 (T.κ q)) ∧
      Tendsto (fun i => (S i).b (round i q)) atTop (𝓝 (T.b q)))

include hreg hj hlim in
lemma average_limit (p : VectorDisorderBrownianSample n × Configuration n) :
    Tendsto (fun i => (S i).grid μ a β t ht i p) atTop (𝓝 (T.average μ a β t ht p)) := by
  unfold grid average
  apply tendsto_integral_of_dominated_convergence (fun _ => T.size K B)
  · intro i
    have h := (S i).grid_value_meas (hreg i) (n := n) μ β t ht i
    exact (h.comp (measurable_id.prodMk (measurable_const (a := p)))).aestronglyMeasurable
  · exact integrable_const _
  · intro i
    apply Eventually.of_forall
    intro q
    rw [Real.norm_eq_abs]
    have hu := (S i).value_bound ((hreg i).bounded₁ (round i q)) ((hreg i).bounded₂ _)
      (vectorDyadicOverlapScore_bound μ β t ht q i p)
    rwa [show T.size K B = (S i).size K B by simp only [size,hj]]
  filter_upwards [hlim] with q hq
  simp only [value,hj]
  exact hq.1.mul (((tendsto_vectorDyadicOverlapScore μ β t ht q p.1 p.2).sub hq.2).pow _)

include hreg hj hlim in
lemma energy_limit (p : VectorDisorderBrownianSample n × Configuration n) :
    Tendsto (fun i => (S i).gridEnergy μ a β t ht i p) atTop (𝓝 (T.energy μ a β t ht p)) := by
  unfold gridEnergy energy
  apply Tendsto.div_const
  apply tendsto_integral_of_dominated_convergence (fun _ => T.lip K B ^ 2 * (4*(n:ℝ)^2))
  · intro i
    have h := (S i).grid_slope_meas (hreg i) (n := n) μ β t ht i
    exact (h.comp (measurable_id.prodMk (measurable_const (a := p)))).aestronglyMeasurable
  · exact integrable_const _
  · intro i
    apply Eventually.of_forall
    intro q
    rw [show T.lip K B = (S i).lip K B by simp only [lip,hj]]
    exact (S i).budget_bound (hreg i) (vectorDyadicOverlapScore_bound μ β t ht q i p)
      (Energy.finiteMarkedEnergy_bound _ β t ht _ p)
  filter_upwards [hlim] with q hq
  simp only [slope,hj]
  have hx := tendsto_vectorDyadicOverlapScore μ β t ht q p.1 p.2
  have hs := hq.1.mul ((tendsto_const_nhds (x := (T.j:ℝ)+1)).mul ((hx.sub hq.2).pow T.j))
  exact (hs.pow 2).mul (Energy.tendsto_finiteMarkedEnergy μ β t ht q p)

end Test

end
end SKSharp.Planted
