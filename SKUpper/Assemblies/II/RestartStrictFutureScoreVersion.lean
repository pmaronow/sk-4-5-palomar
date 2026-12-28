module
public import SKUpper.Definitions.Local.II.EventInnovation

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantitativePaper
open scoped NNReal ENNReal Topology

namespace SKUpper

private theorem elapsedClock_ae_atOrAfter (a b : Level) : ∀ᵐ q ∂elapsedMeasure a b, a ≤ q := by
  unfold elapsedMeasure
  apply (ae_map_iff continuous_projIcc.measurable.aemeasurable measurableSet_Ici).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have h01 : r ∈ Icc (0 : ℝ) 1 :=
    ⟨a.property.1.trans hr.1, hr.2.trans b.property.2⟩
  change (a : ℝ) ≤ (projIcc 0 1 zero_le_one r : ℝ)
  rw [projIcc_of_mem _ h01]
  exact hr.1

private theorem measurable_futureCovarianceIntegral {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (J : Level × Level × Ω → Field D.N) (hJ : Measurable J) (i : Fin D.N) :
    Measurable (fun u : Level × Ω => ∫ r in Ioi u.1, J (u.1,r,u.2) i ∂freeMeasure D) := by
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let f (v : (Level × Ω) × Level) : ℝ :=
    if v.1.1 < v.2 then J (v.1.1,v.2,v.1.2) i else 0
  have hf : Measurable f := Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd)
    ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hJ) |>.comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))) measurable_const
  have he (u : Level × Ω) : (∫ r in Ioi u.1, J (u.1,r,u.2) i ∂freeMeasure D) =
      ∫ r, f (u,r) ∂freeMeasure D := by
    rw [← integral_indicator measurableSet_Ioi]
    rfl
  simp_rw [he]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem strictFutureScore_ae_eq_of_covariance_versions {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a b : Level) (E : Ω → Configuration D.N → Bool)
    (C₁ C₂ : Level × Ω → Field D.N) (J₁ J₂ : Level × Level × Ω → Field D.N)
    (hC₁ : Measurable C₁) (hC₂ : Measurable C₂) (hJ₁ : Measurable J₁) (hJ₂ : Measurable J₂)
    (hCur₁ : ∀ q, a ≤ q → ∀ i, (fun ω => C₁ (q,ω) i) =ᵐ[(X.law : Measure Ω)] X.eventCovariance a q E i)
    (hCur₂ : ∀ q, a ≤ q → ∀ i, (fun ω => C₂ (q,ω) i) =ᵐ[(X.law : Measure Ω)] X.eventCovariance a q E i)
    (hFut₁ : ∀ q r, a ≤ q → q < r → ∀ i, (fun ω => J₁ (q,r,ω) i) =ᵐ[(X.law : Measure Ω)]
      X.project a q (X.eventCovariance a r E i))
    (hFut₂ : ∀ q r, a ≤ q → q < r → ∀ i, (fun ω => J₂ (q,r,ω) i) =ᵐ[(X.law : Measure Ω)]
      X.project a q (X.eventCovariance a r E i)) :
    ∀ᵐ u ∂(elapsedMeasure a b).prod (X.law : Measure Ω), ∀ i : Fin D.N,
      cdf D u.1 * C₁ u i + (∫ r in Ioi u.1, J₁ (u.1,r,u.2) i ∂freeMeasure D) =
      cdf D u.1 * C₂ u i + (∫ r in Ioi u.1, J₂ (u.1,r,u.2) i ∂freeMeasure D) := by
  apply ae_all_iff.mpr
  intro i
  let P := (X.law : Measure Ω)
  let ν := freeMeasure D
  let : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  let L (C : Level × Ω → Field D.N) (J : Level × Level × Ω → Field D.N)
      (u : Level × Ω) := cdf D u.1 * C u i + ∫ r in Ioi u.1, J (u.1,r,u.2) i ∂ν
  have hcdf : Measurable (fun u : Level × Ω => cdf D u.1) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have hLm {C J} (hC : Measurable C) (hJ : Measurable J) : Measurable (L C J) :=
    (hcdf.mul ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hC))).add
      (measurable_futureCovarianceIntegral J hJ i)
  change L C₁ J₁ =ᵐ[(elapsedMeasure a b).prod P] L C₂ J₂
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hLm hC₁ hJ₁) (hLm hC₂ hJ₂))).2 ?_
  filter_upwards [elapsedClock_ae_atOrAfter a b] with q haq
  have hC := (hCur₁ q haq i).trans (hCur₂ q haq i).symm
  have hJ : ∀ᵐ ω ∂P, (fun r => J₁ (q,r,ω) i) =ᵐ[ν.restrict (Ioi q)] fun r => J₂ (q,r,ω) i := by
    have hm (J : Level × Level × Ω → Field D.N) (hJ : Measurable J) :
        Measurable (fun u : Level × Ω => J (q,u.1,u.2) i) :=
      ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hJ)).comp (measurable_const.prodMk measurable_id)
    refine (Measure.ae_ae_comm (μ := ν.restrict (Ioi q)) (ν := P)
      (p := fun r ω => J₁ (q,r,ω) i = J₂ (q,r,ω) i)
      (measurableSet_eq_fun (hm J₁ hJ₁) (hm J₂ hJ₂))).1 ?_
    filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := q))] with r hqr
    exact (hFut₁ q r haq hqr i).trans (hFut₂ q r haq hqr i).symm
  filter_upwards [hC,hJ] with ω hCω hJω
  change cdf D q * C₁ (q,ω) i + (∫ r in Ioi q,J₁ (q,r,ω) i ∂ν) =
    cdf D q * C₂ (q,ω) i + (∫ r in Ioi q,J₂ (q,r,ω) i ∂ν)
  rw [hCω,integral_congr_ae hJω]

theorem strictFutureScore_coefficient_ae_eq {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a b : Level} {E : Ω → Configuration D.N → Bool}
    {p₁ p₂ : Level → Ω → ℝ} {ζ₁ ζ₂ : Level → Ω → Field D.N}
    (h₁ : X.HasStrictFutureScore a b E p₁ ζ₁) (h₂ : X.HasStrictFutureScore a b E p₂ ζ₂) :
    Function.uncurry ζ₁ =ᵐ[(elapsedMeasure a b).prod (X.law : Measure Ω)] Function.uncurry ζ₂ := by
  obtain ⟨C₁,J₁,hC₁,hJ₁,hc₁,hj₁,hs₁⟩ := h₁
  obtain ⟨C₂,J₂,hC₂,hJ₂,hc₂,hj₂,hs₂⟩ := h₂
  have h := strictFutureScore_ae_eq_of_covariance_versions X a b E C₁ C₂ J₁ J₂ hC₁ hC₂ hJ₁ hJ₂
    hc₁ hc₂ hj₁ hj₂
  filter_upwards [hs₁,hs₂,h] with u hu₁ hu₂ hu
  apply PiLp.ext
  intro i
  rw [Function.uncurry_apply_pair,Function.uncurry_apply_pair,hu₁.1 i,hu₂.1 i]
  exact congrArg (fun x : ℝ => Real.sqrt (clockMass D.N D.β D.ρ) * x) (hu i)

end SKUpper
