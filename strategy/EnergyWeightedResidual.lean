module
public import EnergyResidualLimit
public import QuantitativePaper.VectorOverlapScoreRegularity

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

abbrev MarkedSample (n : ℕ) := VectorDisorderBrownianSample n × Configuration n

def roundLevel (j : ℕ) := Paper.parisiGridRound (vectorDyadicIndex j)

theorem tendsto_roundLevel (q : Paper.Overlap) :
    Tendsto (fun j => roundLevel j q) atTop (𝓝 q) :=
  (Paper.tendsto_parisiGridRound q).comp tendsto_vectorDyadicIndex

theorem tendsto_roundCDF (μ : Paper.ParisiMeasure) (q : Paper.Overlap) :
    Tendsto (fun j => Paper.parisiCDF μ (roundLevel j q)) atTop (𝓝 (Paper.parisiCDF μ q)) :=
  (FourPapersCommon.parisiCDF_right_continuous μ q).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_subtype_val.tendsto q).comp (tendsto_roundLevel q),
      .of_forall fun j => Paper.le_parisiGridRound (vectorDyadicIndex j) q⟩)

theorem eventually_roundLevel_lt_iff (q r : Paper.Overlap) :
    ∀ᶠ j in atTop, roundLevel j q < roundLevel j r ↔ q < r := by
  by_cases h : q < r
  · filter_upwards [(tendsto_roundLevel q).eventually_lt (tendsto_roundLevel r) h] with j hj
    simp [hj,h]
  · exact .of_forall fun j => iff_of_false (not_lt_of_ge
      (FourPapersCommon.monotone_parisiGridRound (vectorDyadicIndex j) (le_of_not_gt h))) h

theorem measurable_uncurry_dyadicRawResidual (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (j : ℕ) : Measurable (fun p : Paper.Overlap × MarkedSample n =>
      dyadicRawResidual μ β t ht p.1 j p.2) := by
  let T : Paper.Overlap × MarkedSample n → Paper.Overlap × MarkedSample n :=
    fun p => (roundLevel j p.1,p.2)
  have hT : Measurable T := ((Paper.measurable_parisiGridRound _).comp measurable_fst).prodMk measurable_snd
  let F := fun p : Paper.Overlap × MarkedSample n =>
    finiteResidualAt (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht p.1 p.2
  have hF : Measurable F := measurable_uncurry_finiteResidualAt _ β t ht
  simpa only [dyadicRawResidual_eq_rounding,Function.comp_def,F,T,roundLevel] using hF.comp hT

theorem measurable_uncurry_measureRawResidual (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) :
    Measurable (fun p : Paper.Overlap × MarkedSample n => measureRawResidual μ β t ht p.1 p.2) := by
  let Z : Paper.Overlap × MarkedSample n → Paper.Overlap × VectorDisorderBrownianSample n :=
    fun p => (p.1,p.2.1)
  have hZ : Measurable Z := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hX : Measurable ((Function.uncurry (vectorMeasureSpinMean μ β t ht)) ∘ Z) :=
    (measurable_uncurry_vectorMeasureSpinMean μ β t ht).comp hZ
  have hS : Measurable (fun p : Paper.Overlap × MarkedSample n => spinVector p.2.2) :=
    (measurable_of_finite spinVector).comp (measurable_snd.comp measurable_snd)
  exact hS.sub hX

def weightedResidual (μ : Paper.ParisiMeasure) (r : Paper.Overlap → Paper.Overlap)
    (F : Paper.Overlap → MarkedSample n → Field n) (q : Paper.Overlap) (z : MarkedSample n) : Field n :=
  Paper.parisiCDF μ (r q) • F q z + ∫ u, if r q < r u then F u z else 0
    ∂(μ : Measure Paper.Overlap)

def dyadicWeightedResidual (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (j : ℕ) (z : MarkedSample n) : Field n :=
  weightedResidual μ (roundLevel j) (fun q => dyadicRawResidual μ β t ht q j) q z

def measureWeightedResidual (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (z : MarkedSample n) : Field n :=
  weightedResidual μ id (measureRawResidual μ β t ht) q z

theorem measurable_uncurry_weightedResidual (μ : Paper.ParisiMeasure) (r : Paper.Overlap → Paper.Overlap)
    (hr : Measurable r) (F : Paper.Overlap → MarkedSample n → Field n)
    (hF : Measurable (Function.uncurry F)) : Measurable (Function.uncurry (weightedResidual μ r F)) := by
  let Ω := Paper.Overlap × MarkedSample n
  have hCDF : Measurable (fun p : Ω => Paper.parisiCDF μ (r p.1)) :=
    (Paper.parisiCDF_monotone μ).measurable.comp (measurable_subtype_coe.comp (hr.comp measurable_fst))
  let J := fun p : Paper.Overlap × Ω => if r p.2.1 < r p.1 then F p.1 p.2.2 else 0
  have hP : Measurable (fun p : Paper.Overlap × Ω => (p.1,p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hJ : Measurable J := Measurable.ite
    (measurableSet_lt (hr.comp (measurable_fst.comp measurable_snd)) (hr.comp measurable_fst))
    (hF.comp hP) measurable_const
  exact (hCDF.smul hF).add hJ.stronglyMeasurable.integral_prod_left'.measurable

theorem weightedResidual_bound (μ : Paper.ParisiMeasure) (r : Paper.Overlap → Paper.Overlap)
    (F : Paper.Overlap → MarkedSample n → Field n) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ q z, ‖F q z‖ ≤ B) (q : Paper.Overlap) (z : MarkedSample n) :
    ‖weightedResidual μ r F q z‖ ≤ 2*B := by
  unfold weightedResidual
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) |>.trans_eq (by ring)
  · rw [norm_smul,Real.norm_of_nonneg (Paper.parisiCDF_nonneg _ _)]
    exact (mul_le_mul (Paper.parisiCDF_le_one _ _) (hF q z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · suffices h : ∀ᵐ u ∂(μ : Measure Paper.Overlap), ‖if r q < r u then F u z else 0‖ ≤ B by
      simpa using norm_integral_le_of_norm_le (μ := (μ : Measure Paper.Overlap)) (integrable_const B) h
    apply ae_of_all
    intro u
    split_ifs
    · exact hF _ _
    · simpa only [norm_zero] using hB

theorem tendsto_dyadicWeightedResidual (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (z : MarkedSample n) :
    Tendsto (fun j => dyadicWeightedResidual μ β t ht q j z) atTop
      (𝓝 (measureWeightedResidual μ β t ht q z)) := by
  unfold dyadicWeightedResidual measureWeightedResidual weightedResidual
  refine (((tendsto_roundCDF μ q).smul (tendsto_dyadicRawResidual μ β t ht q z)).add ?_)
  apply tendsto_integral_of_dominated_convergence (fun _ => 2*Real.sqrt (n:ℝ))
  · intro j
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_lt measurable_const (Paper.measurable_parisiGridRound _))
      ((measurable_uncurry_dyadicRawResidual μ β t ht j).comp (measurable_id.prodMk measurable_const))
      measurable_const
  · exact integrable_const _
  · exact fun j => .of_forall fun u => by
      split_ifs
      · exact dyadicRawResidual_bound μ β t ht u j z
      · simp
  · exact .of_forall fun u => by
      by_cases h : q<u
      · simp only [id_eq,h,ite_true]
        refine (tendsto_dyadicRawResidual μ β t ht u z).congr' ?_
        filter_upwards [eventually_roundLevel_lt_iff q u] with j hj
        simp [(hj.mpr h)]
      · simp only [id_eq,h,ite_false]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_roundLevel_lt_iff q u] with j hj
        simp [h,hj]

end
end SKSharp.Energy
