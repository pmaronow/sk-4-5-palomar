module
public import ScoreDyadic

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
include hr

lemma size_nonneg : 0 ≤ T.size K B := by
  have := hr.size₁
  have := hr.size₂
  unfold size
  positivity

lemma budget_bound {q : Paper.Overlap} {x A : ℝ} (hx : |x| ≤ 3/2) (hA : ‖A‖ ≤ 4*(n:ℝ)^2) :
    ‖T.slope q x^2 * A‖ ≤ T.lip K B ^ 2 * (4*(n:ℝ)^2) := by
  rw [norm_mul,norm_pow,Real.norm_eq_abs (T.slope _ _)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
    (T.slope_bound (hr.bounded₁ _) (hr.bounded₂ _) hx) _) hA (norm_nonneg _) (sq_nonneg _)

variable (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)

def average (p : VectorDisorderBrownianSample n × Configuration n) :=
  ∫ q, T.value q (vectorMeasureOverlapScore μ β t ht q p) ∂parisiFreeMeasure μ a

def energy (p : VectorDisorderBrownianSample n × Configuration n) :=
  (∫ q, T.slope q (vectorMeasureOverlapScore μ β t ht q p)^2 *
    Energy.measureMarkedEnergy μ β t ht q p ∂parisiFreeMeasure μ a) / (n:ℝ)^2

lemma average_meas : Measurable (T.average (n := n) μ a β t ht) :=
  (T.meas_value hr measurable_fst
    (measurable_uncurry_vectorMeasureOverlapScore μ β t ht)).stronglyMeasurable.integral_prod_left'.measurable

lemma energy_meas : Measurable (T.energy (n := n) μ a β t ht) :=
  (((T.meas_slope hr measurable_fst
    (measurable_uncurry_vectorMeasureOverlapScore μ β t ht)).pow_const 2).mul
      (Energy.measurable_uncurry_measureMarkedEnergy μ β t ht)).stronglyMeasurable.integral_prod_left'.measurable.div_const _

lemma grid_value_meas (i : ℕ) :
    Measurable (fun z : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
      T.value (round i z.1) (vectorDyadicOverlapScore μ β t ht z.1 i z.2)) :=
  T.meas_value hr ((round_meas _).comp measurable_fst)
    (measurable_uncurry_vectorDyadicOverlapScore μ β t ht i)

lemma grid_slope_meas (i : ℕ) :
    Measurable (fun z : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
      T.slope (round i z.1) (vectorDyadicOverlapScore μ β t ht z.1 i z.2)^2 *
        Energy.finiteMarkedEnergy (Paper.parisiGridRSBScheme μ (vectorDyadicIndex i))
          β t ht (round i z.1) z.2) := by
  let F := fun z : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
    (round i z.1,z.2)
  have hF : Measurable F := ((round_meas _).comp measurable_fst).prodMk measurable_snd
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex i)
  let H := fun z : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
    Energy.finiteMarkedEnergy s β t ht z.1 z.2
  have hH : Measurable H := Energy.measurable_uncurry_finiteMarkedEnergy s β t ht
  have he : Measurable (H ∘ F) := hH.comp hF
  have h₁ : Measurable (fun z : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
      T.slope (round i z.1) (vectorDyadicOverlapScore μ β t ht z.1 i z.2)) :=
    T.meas_slope hr ((round_meas i).comp measurable_fst)
      (measurable_uncurry_vectorDyadicOverlapScore μ β t ht i)
  exact (h₁.pow_const 2).mul he

lemma grid_meas (i : ℕ) : Measurable (T.grid (n := n) μ a β t ht i) :=
  (T.grid_value_meas hr μ β t ht i).stronglyMeasurable.integral_prod_left'.measurable

lemma gridEnergy_meas (i : ℕ) : Measurable (T.gridEnergy (n := n) μ a β t ht i) :=
  (T.grid_slope_meas hr μ β t ht i).stronglyMeasurable.integral_prod_left'.measurable.div_const _

variable (ha : a ∈ Icc (0:ℝ) 1)
include ha

lemma average_bound (p : VectorDisorderBrownianSample n × Configuration n) :
    ‖T.average μ a β t ht p‖ ≤ T.size K B :=
  Energy.markedIntegral_bound μ a ha _ _ (T.size_nonneg hr) fun q => by
    rw [Real.norm_eq_abs]
    exact T.value_bound (hr.bounded₁ q) (hr.bounded₂ q) (vectorMeasureOverlapScore_bound μ β t ht q p)

lemma grid_bound (i : ℕ) (p : VectorDisorderBrownianSample n × Configuration n) :
    ‖T.grid μ a β t ht i p‖ ≤ T.size K B :=
  Energy.markedIntegral_bound μ a ha _ _ (T.size_nonneg hr) fun q => by
    rw [Real.norm_eq_abs]
    exact T.value_bound (hr.bounded₁ _) (hr.bounded₂ _) (vectorDyadicOverlapScore_bound μ β t ht q i p)

lemma energy_bound (p : VectorDisorderBrownianSample n × Configuration n) :
    ‖T.energy μ a β t ht p‖ ≤ T.lip K B ^ 2 * (4*(n:ℝ)^2)/(n:ℝ)^2 := by
  rw [energy,norm_div,Real.norm_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (Energy.markedIntegral_bound μ a ha _ _ (by positivity)
    (fun q => T.budget_bound hr (vectorMeasureOverlapScore_bound μ β t ht q p)
      (Energy.measureMarkedEnergy_bound μ β t ht q p))) (sq_nonneg _)

lemma gridEnergy_bound (i : ℕ) (p : VectorDisorderBrownianSample n × Configuration n) :
    ‖T.gridEnergy μ a β t ht i p‖ ≤ T.lip K B ^ 2 * (4*(n:ℝ)^2)/(n:ℝ)^2 := by
  rw [gridEnergy,norm_div,Real.norm_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (Energy.markedIntegral_bound μ a ha _ _ (by positivity)
    (fun q => T.budget_bound hr (vectorDyadicOverlapScore_bound μ β t ht q i p)
      (Energy.finiteMarkedEnergy_bound _ β t ht _ p))) (sq_nonneg _)

end Test

end
end SKSharp.Planted
