module
public import EnergyMarkedLevel

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def measureWeightedEnergy (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (κ : Paper.Overlap → ℝ) (p : VectorDisorderBrownianSample n × Configuration n) : ℝ :=
  (∫ q, κ q^2 * measureMarkedEnergy μ β t ht q p ∂parisiFreeMeasure μ a) / (n:ℝ)^2

def dyadicWeightedEnergy (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (κ : Paper.Overlap → ℝ) (j : ℕ) (p : VectorDisorderBrownianSample n × Configuration n) : ℝ :=
  (∫ q, κ (Paper.parisiGridRound (vectorDyadicIndex j) q)^2 *
    finiteMarkedEnergy (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
      (Paper.parisiGridRound (vectorDyadicIndex j) q) p ∂parisiFreeMeasure μ a) / (n:ℝ)^2

theorem dyadicWeightedEnergy_history (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hμ : μ ∈ scalarFloor a) (κ : Paper.Overlap → ℝ) (hκ : Measurable κ)
    (j : ℕ) (p : VectorDisorderBrownianSample n × Configuration n) :
    dyadicWeightedEnergy μ a β t ht κ j p =
      historyEnergy (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t a κ
        (vectorFiniteHistory (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
          (vectorDyadicIndex j+3) p.1,p.2) := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let f := fun q : Paper.Overlap => κ q^2 * finiteMarkedEnergy s β t ht q p
  let Z : Paper.Overlap → Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) :=
    fun q => (q,p)
  let F := fun z : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
    finiteMarkedEnergy s β t ht z.1 z.2
  have hZ : Measurable Z := measurable_id.prodMk measurable_const
  have hF : Measurable F := measurable_uncurry_finiteMarkedEnergy s β t ht
  have hf₀ : Measurable (F ∘ Z) := hF.comp hZ
  have hf₁ : Measurable (fun q : Paper.Overlap => finiteMarkedEnergy s β t ht q p) := by
    simpa only [Function.comp_def,Z,F] using hf₀
  have hf : Measurable f := (hκ.pow_const 2).mul hf₁
  have hg := congrArg (fun x : ℝ => x/(n:ℝ)^2)
    (integral_parisiFreeMeasure_grid μ a ha hμ (vectorDyadicIndex j) f hf)
  have he := historyEnergy_finite (n := n) s β t a ht ha.1 (parisiGridRSBScheme_floor μ a hμ _)
    (Paper.parisiGridSchemeOverlap_one _) κ p
  rw [show Paper.parisiSchemeMeasure s = Paper.parisiGridMeasure μ (vectorDyadicIndex j) from
    FRSB.parisiSchemeMeasure_grid_eq μ (vectorDyadicIndex j)] at he
  exact hg.symm.trans he.symm

theorem measurable_measureWeightedEnergy (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (κ : Paper.Overlap → ℝ) (hκ : Measurable κ) :
    Measurable (measureWeightedEnergy (n := n) μ a β t ht κ) := by
  have h := ((hκ.comp (measurable_fst :
    Measurable (Prod.fst : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) → _))).pow_const 2).mul
      (measurable_uncurry_measureMarkedEnergy μ β t ht)
  exact h.stronglyMeasurable.integral_prod_left'.measurable.div_const _

theorem measurable_dyadicWeightedEnergy (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (κ : Paper.Overlap → ℝ) (hκ : Measurable κ) (j : ℕ) :
    Measurable (dyadicWeightedEnergy (n := n) μ a β t ht κ j) := by
  let T := fun z : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
    (Paper.parisiGridRound (vectorDyadicIndex j) z.1,z.2)
  have hT : Measurable T :=
    ((Paper.measurable_parisiGridRound _).comp measurable_fst).prodMk measurable_snd
  have h : Measurable (fun z : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
    κ z.1^2 * finiteMarkedEnergy (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht z.1 z.2) :=
    ((hκ.comp measurable_fst).pow_const _).mul (measurable_uncurry_finiteMarkedEnergy _ β t ht)
  exact (h.comp hT).stronglyMeasurable.integral_prod_left'.measurable.div_const _

private theorem weightedIntegrand_bound {κ A K : ℝ} (hκ : |κ| ≤ K) (hA : ‖A‖ ≤ 4*(n:ℝ)^2) :
    ‖κ^2*A‖ ≤ K^2*(4*(n:ℝ)^2) := by
  rw [norm_mul,norm_pow,Real.norm_eq_abs κ]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hκ _) hA (norm_nonneg _) (sq_nonneg _)

theorem measureWeightedEnergy_bound (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (κ : Paper.Overlap → ℝ) (K : ℝ) (hκ : ∀ q, |κ q| ≤ K)
    (p : VectorDisorderBrownianSample n × Configuration n) :
    ‖measureWeightedEnergy μ a β t ht κ p‖ ≤ K^2*(4*(n:ℝ)^2)/(n:ℝ)^2 := by
  rw [measureWeightedEnergy,norm_div,Real.norm_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (markedIntegral_bound μ a ha _ _ (by positivity)
    (fun q => weightedIntegrand_bound (hκ q) (measureMarkedEnergy_bound μ β t ht q p))) (sq_nonneg _)

theorem dyadicWeightedEnergy_bound (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (κ : Paper.Overlap → ℝ) (K : ℝ) (hκ : ∀ q, |κ q| ≤ K)
    (j : ℕ) (p : VectorDisorderBrownianSample n × Configuration n) :
    ‖dyadicWeightedEnergy μ a β t ht κ j p‖ ≤ K^2*(4*(n:ℝ)^2)/(n:ℝ)^2 := by
  rw [dyadicWeightedEnergy,norm_div,Real.norm_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (markedIntegral_bound μ a ha _ _ (by positivity)
    (fun q => weightedIntegrand_bound (hκ _) (finiteMarkedEnergy_bound _ β t ht _ p))) (sq_nonneg _)

theorem tendsto_dyadicWeightedEnergy (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (κ : Paper.Overlap → ℝ) (hκ : Continuous κ) (K : ℝ) (hK : ∀ q, |κ q| ≤ K)
    (p : VectorDisorderBrownianSample n × Configuration n) :
    Tendsto (fun j => dyadicWeightedEnergy μ a β t ht κ j p) atTop
      (𝓝 (measureWeightedEnergy μ a β t ht κ p)) := by
  unfold dyadicWeightedEnergy measureWeightedEnergy
  apply Tendsto.div_const
  apply tendsto_integral_of_dominated_convergence (fun _ => K^2*(4*(n:ℝ)^2))
  · intro j
    let r := Paper.parisiGridRound (vectorDyadicIndex j)
    have hr : Measurable r := Paper.measurable_parisiGridRound _
    exact (((hκ.measurable.comp hr).pow_const 2).mul
      ((measurable_uncurry_finiteMarkedEnergy _ β t ht).comp
        (hr.prodMk measurable_const))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j => .of_forall fun q => weightedIntegrand_bound (hK _)
      (finiteMarkedEnergy_bound _ β t ht _ p)
  · exact .of_forall fun q =>
      (((hκ.tendsto q).comp ((Paper.tendsto_parisiGridRound q).comp tendsto_vectorDyadicIndex)).pow 2).mul
        (tendsto_finiteMarkedEnergy μ β t ht q p)

end
end SKSharp.Energy
