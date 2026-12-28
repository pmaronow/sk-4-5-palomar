module
public import SKUpper.Statements.I.QuantileTangent
public import SKUpper.Assemblies.I.FixedTrialDerivative
public import SKUpper.Assemblies.I.FixedTrialSecant
public import SKUpper.Assemblies.I.FixedTrialEndpoints
public import SKUpper.Assemblies.I.OrdinaryAttainment
public import SKUpper.Assemblies.VI.HardPhysicalTraceV3

@[expose] public section

open SKUpper MeasureTheory Set
namespace SKSharp
noncomputable section

def deficit (D : Trial) : ℝ := trialValue D - fieldMinimum D.N D.β 0 D.s

theorem paysDefect (sec : FixedTrialSecantStatement) (D : Trial) (h : D.ρ ∈ Ioo (0:ℝ) 1) :
    fieldSpeed D.β D.ρ / 4 * defect D ≤ deficit D := by
  have hd := (fixedTrialDerivative_of_deps D).2.2 h
  have hs := (sec D).1.le_slope_of_hasDerivAt (show (0:ℝ) ∈ Icc (0:ℝ) 1
    from ⟨le_rfl,zero_le_one⟩) D.timeRange h.1 hd
  rw [slope_def_field,sub_zero,le_div_iff₀ h.1] at hs
  have he : fieldMinimum D.N D.β 0 D.s ≤ fieldFunctional D.N D.β 0 D.s D.profile.val :=
    fieldMinimum_le_trial {D with ρ := 0, timeRange := ⟨le_rfl,zero_le_one⟩}
  unfold deficit trialValue fieldSpeed
  linarith only [he,hs]

theorem scalarPrice (D : Trial) (hn : 2 ≤ D.N) (hb : 1 < D.β) :
    deficit D ≤ scalarExcess D.β D.profile.val +
      (fieldMinimum D.N D.β 1 D.s - fieldMinimum D.N D.β 0 D.s) := by
  have hm := (fixedTrialDerivative_of_deps D).2.1 D.timeRange
    ⟨zero_le_one,le_rfl⟩ D.timeRange.2
  have hx := hm.trans_eq (fixedTrialEndpoints_of_deps D hn hb).2
  obtain ⟨O,hN,hβ,hρ,hs,hO⟩ := ordinaryAttainment_of_deps D.N D.β 1 D.s hn hb
    ⟨zero_le_one,le_rfl⟩ D.floorRange
  have hp : Paper.parisiPDEValue D.β 0 ≤ fieldMinimum D.N D.β 1 D.s := by
    have ha := ordinary_fieldMinimum_eq O hO
    rw [hρ] at ha
    have ha := ha.trans (fixedTrialEndpoints_of_deps O (hN.symm ▸ hn) (hβ.symm ▸ hb)).2
    rw [hN,hβ] at ha
    rw [← hs,ha,Paper.parisiPDEValue_eq_finiteStep D.β D.positiveBeta.ne' 0]
    exact Paper.parisiValue_le_parisiPDEFunctional D.β D.positiveBeta.ne' 0 _
  unfold deficit trialValue scalarExcess
  linarith only [hx,hp]

private theorem youngIntegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable (fun x => (f x)^2) μ)
    (hg : Integrable (fun x => (g x)^2) μ) :
    2 * (∫ x, (-(f x))*g x ∂μ) ≤ (∫ x, (f x)^2 ∂μ) + (∫ x, (g x)^2 ∂μ) := by
  rw [← integral_const_mul, ← integral_add hf hg]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hf.add hg)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |2 * (-f x * g x)| ≤ (f x)^2 + (g x)^2
  exact abs_le.mpr ⟨by linarith only [sq_nonneg (f x-g x)],
    by linarith only [sq_nonneg (f x+g x)]⟩

theorem spread (sec : FixedTrialSecantStatement) (pos : QuantileTangentFloorStatement)
    (D : Trial) (h : D.ρ ∈ Ioo (0:ℝ) 1) (μ : Profile D.s) :
    deficit (atProfile D μ) ≤ 2 * deficit D + fieldSpeed D.β D.ρ / 2 *
      rankDistanceSq D.s (canonicalFreeRank (atProfile D μ)) (canonicalFreeRank D) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := by
    constructor
    simp [freeRanks, Real.volume_Ioo]
  have hm : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hmq := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hmc := (QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val
    D.β (oldTime D) D.s (oldTimeBound D)).measurable
  have hi := physicalTraceDecompositionV3 D h.1
  have hmi := hi.mismatchIntegrable
  rw [← hm] at hmi
  have hu := ((hmc.sub measurable_subtype_coe).pow_const 2).aestronglyMeasurable
    (μ := (freeRanks D.s).map (freeQuantile D))
  have hf : Integrable (fun w => (rankMismatch D w)^2) (freeRanks D.s) :=
    (integrable_map_measure hu hmq.aemeasurable).mp hmi
  have hg : Integrable (fun w => (freeRankVelocity D μ w)^2) (freeRanks D.s) := by
    refine (integrable_const (1:ℝ)).mono' ?_ (.of_forall fun w => ?_)
    · exact (((measurable_subtype_coe.comp
        (QuantitativeFollowup.parisiFreeQuantile_measurable μ.val D.s)).sub
          (measurable_subtype_coe.comp hmq)).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h₁ : canonicalFreeRank D w ∈ Icc (0:ℝ) 1 := (freeQuantile D w).property
      have h₂ : canonicalFreeRank (atProfile D μ) w ∈ Icc (0:ℝ) 1 :=
        (freeQuantile (atProfile D μ) w).property
      unfold freeRankVelocity
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [h₁.2,h₂.1],by linarith [h₁.1,h₂.2]⟩)
  have hsq : (∫ w, (rankMismatch D w)^2 ∂freeRanks D.s) ≤ defect D := by
    rw [hi.defect_eq]
    refine le_trans ?_ (le_add_of_nonneg_left ?_)
    · rw [← hm]
      exact le_of_eq (integral_map hmq.aemeasurable hu).symm
    · exact add_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  have ht := pos D μ
  have hy := youngIntegral (f := rankMismatch D) (g := freeRankVelocity D μ) hf hg
  simp only [rankMismatch, neg_sub] at hy hsq
  have hs : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) h.1.le
  have hpay := paysDefect sec D h
  change trialValue (atProfile D μ) - fieldMinimum D.N D.β 0 D.s ≤ _
  unfold deficit at hpay ⊢
  unfold rankDistanceSq at ht ⊢
  unfold freeRankVelocity at ht hy
  linarith only [ht,hpay,mul_le_mul_of_nonneg_left hy hs,mul_le_mul_of_nonneg_left hsq hs]

def allowance (K : ℝ) : ℝ := 8*(K+2) + 2

theorem forcedSmall (sec : FixedTrialSecantStatement) (pos : QuantileTangentFloorStatement)
    (D : Trial) (μ : Profile D.s) (hn : 2 ≤ D.N) (hb : 1 < D.β) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    {Q K : ℝ} (hq : 0 ≤ Q) (hk : 0 ≤ K)
    (hgap : fieldMinimum D.N D.β 1 D.s - fieldMinimum D.N D.β 0 D.s ≤ 2*(D.ρ*Q))
    (hc : scalarExcess D.β D.profile.val ≤ K*(D.ρ*Q))
    (hd : rankDistanceSq D.s (canonicalFreeRank (atProfile D μ)) (canonicalFreeRank D) ≤ Q) :
    defect (atProfile D μ) ≤ allowance K * Q := by
  have hρ0 := hρ.1
  have hs : D.ρ ≤ fieldSpeed D.β D.ρ :=
    le_mul_of_one_le_left hρ0.le (one_le_pow₀ hb.le)
  have hs0 := hρ0.trans_le hs
  have ha := (scalarPrice D hn hb).trans (add_le_add hc hgap)
  have hb' := (paysDefect sec (atProfile D μ) hρ).trans (spread sec pos D hρ μ)
  change fieldSpeed D.β D.ρ / 4 * defect (atProfile D μ) ≤ _ at hb'
  have hf := mul_le_mul_of_nonneg_left hs (show 0 ≤ (K+2)*Q by positivity)
  have hq' := mul_le_mul_of_nonneg_left hd hs0.le
  apply le_of_mul_le_mul_left _ hs0
  unfold allowance
  linarith only [ha,hb',hf,hq']

end
end SKSharp
