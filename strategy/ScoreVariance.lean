module
public import ScoreLimit
public import Power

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

variable {K B : ℝ} (hr : T.Regular K B) (hn : 0 < n)
  (μ : Paper.ParisiMeasure) (a β t : ℝ)
  (hβ : β ≠ 0) (ht : t < 1) (ha : a ∈ Icc (0:ℝ) 1) (hμ : μ ∈ scalarFloor a)

include hr hn hβ ha hμ

theorem power_variance (c : ℝ) (m : ℕ) :
    let P := vectorMeasureSpinPathLaw μ β t a ht.le
    let F := fun p : VectorDisorderBrownianSample n × Configuration n =>
      T.average μ a β t ht.le p - c
    variance (fun p => F p ^ (m+1)) P ≤
      ∫ p, (((m:ℝ)+1)*(F p)^m)^2 * T.energy μ a β t ht.le p ∂P := by
  obtain ⟨S,hreg,hj,hlim⟩ := T.rounded hr (parisiFreeMeasure μ a)
  let Fj := fun i (p : VectorDisorderBrownianSample n × Configuration n) =>
    (S i).grid μ a β t ht.le i p - c
  let Gj := fun i => (S i).gridEnergy (n := n) μ a β t ht.le i
  let F := fun p : VectorDisorderBrownianSample n × Configuration n =>
    T.average μ a β t ht.le p - c
  have hf (i : ℕ) : Measurable (Fj i) := ((S i).grid_meas (hreg i) μ a β t ht.le i).sub_const c
  have hg (i : ℕ) : Measurable (Gj i) := (S i).gridEnergy_meas (hreg i) μ a β t ht.le i
  have hF : Measurable F := (T.average_meas hr μ a β t ht.le).sub_const c
  have hfi (i p) : ‖Fj i p‖ ≤ T.size K B + ‖c‖ := by
    have hb := (S i).grid_bound (hreg i) μ a β t ht.le ha i p
    rw [show (S i).size K B = T.size K B by simp only [size,hj]] at hb
    exact (norm_sub_le _ _).trans (add_le_add hb le_rfl)
  have hgi (i p) : ‖Gj i p‖ ≤ T.lip K B ^ 2 * (4*(n:ℝ)^2)/(n:ℝ)^2 := by
    have hb := (S i).gridEnergy_bound (hreg i) μ a β t ht.le ha i p
    rw [show (S i).lip K B = T.lip K B by simp only [lip,hj]] at hb
    exact hb
  have hfb (p) : ‖F p‖ ≤ T.size K B + ‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add (T.average_bound hr μ a β t ht.le ha p) le_rfl)
  exact Energy.markedPowerVariance_limit μ β t a ht.le Fj Gj F _
    (add_nonneg (T.size_nonneg hr) (norm_nonneg c))
    (show 0 ≤ T.lip K B ^ 2 * (4*(n:ℝ)^2)/(n:ℝ)^2 by positivity)
    hf hg hF (T.energy_meas hr μ a β t ht.le) hfi hgi hfb
    (T.energy_bound hr μ a β t ht.le ha)
    (fun x σ => (T.average_limit μ a β t ht.le S hreg hj hlim (x,σ)).sub_const c)
    (fun x σ => T.energy_limit μ a β t ht.le S hreg hj hlim (x,σ)) m
    (fun i => (S i).dyadic (hreg i) hn μ a β t hβ ht ha hμ i c m)

omit hr hn hβ ha hμ in
lemma energy_nonneg (p : VectorDisorderBrownianSample n × Configuration n) :
    0 ≤ T.energy μ a β t ht.le p :=
  div_nonneg (integral_nonneg fun q => mul_nonneg (sq_nonneg _)
    (Energy.measureMarkedEnergy_nonneg μ β t ht.le q p)) (sq_nonneg _)

end Test

end
end SKSharp.Planted
