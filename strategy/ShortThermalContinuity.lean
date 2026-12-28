module
public import ShortThermalReassembly
public import ShortThermalTrace

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

theorem pathMean_continuous (ω : Path.Point D) : Continuous (fun p : Level => Path.x D p ω) := by
  change Continuous (fun p : Level => (Real.sqrt (D.N : ℝ))⁻¹ • spinMean D p ω.1)
  exact (continuous_vectorMeasureSpinMean_path D.profile.val D.β (oldTime D) (oldTimeBound D)
    ω.1).const_smul ((Real.sqrt (D.N : ℝ))⁻¹)

theorem direction_continuous (ω : Path.Point D) :
    Continuous (fun z : Level × Level => direction D z.1 z.2 ω) :=
  ((pathMean_continuous D ω).comp continuous_fst).inner
    (continuous_const.sub ((pathMean_continuous D ω).comp continuous_snd))

theorem residualCovariance_continuous (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Continuous (fun z : Level × Level × Level => residualCovariance D z.1 z.2.1 z.2.2) := by
  let F (z : Level × Level × Level) (ω : Path.Point D) :=
    direction D z.1 z.2.2 ω*direction D z.2.1 z.2.2 ω
  apply continuous_of_dominated (μ := Path.law D) (F := F) (bound := fun _ => 4)
  · exact fun z => ((directionMeasurable hN ht z.1 z.2.2).mul
      (directionMeasurable hN ht z.2.1 z.2.2)).aestronglyMeasurable
  · intro z
    filter_upwards with ω
    rw [show F z ω = direction D z.1 z.2.2 ω*direction D z.2.1 z.2.2 ω from rfl,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul (directionBound D z.1 z.2.2 ω) (directionBound D z.2.1 z.2.2 ω)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · exact integrable_const _
  · filter_upwards with ω
    exact ((direction_continuous D ω).comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd))).mul ((direction_continuous D ω).comp
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))

theorem planted_continuous_levels (ω : Path.Point D) :
    Continuous (fun q : Level => planted D q ω) :=
  ((continuous_vectorMeasureOverlapScore_path D.profile.val D.β (oldTime D)
    (oldTimeBound D) ω).const_mul 2).sub
      (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D))

theorem laterCovariance_continuous (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Continuous (fun z : Level × Level => laterCovariance D z.1 z.2) := by
  let F (z : Level × Level) (ω : Path.Point D) := longitudinalResidual D z.1 ω*planted D z.2 ω
  apply continuous_of_dominated (μ := Path.law D) (F := F) (bound := fun _ => 8)
  · intro z
    exact ((directionMeasurable hN ht z.1 z.1).mul
      ((planted_joint_measurable D hN ht).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · intro z
    filter_upwards with ω
    change ‖longitudinalResidual D z.1 ω*planted D z.2 ω‖ ≤ 8
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul (directionBound D z.1 z.1 ω) (planted_abs_le D z.2 ω)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · exact integrable_const _
  · filter_upwards with ω
    exact ((direction_continuous D ω).comp (continuous_fst.prodMk continuous_fst)).mul
      ((planted_continuous_levels D ω).comp continuous_snd)

theorem residualCovariance_abs_bound (D : Trial) (p q u : Level) : |residualCovariance D p q u| ≤ 4 := by
  have hb (ω : Path.Point D) : ‖direction D p u ω*direction D q u ω‖ ≤ 4 := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul (directionBound D p u ω) (directionBound D q u ω)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h := norm_integral_le_of_norm_le_const (μ := Path.law D) (.of_forall hb)
  simpa only [residualCovariance, Real.norm_eq_abs, probReal_univ, mul_one] using h

end
end SKSharp.Thermal
