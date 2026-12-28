module
public import LowerLagSquare
public import LowerAverageMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

theorem average_lagSquare_small (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) {d h u C A : ℝ}
    (_hd : 0 < d) (hh : 0 < h) (hu : 0 < u) (hud : u ≤ d/2) (hC : 0 ≤ C)
    (hπ : ((π : Measure Level).map (Subtype.val : Level → ℝ)) ≤
      ENNReal.ofReal C • volume.restrict (Ioc d (d+h)))
    (j : ℕ)
    (hA : ∀ t ∈ Icc (0:ℝ) (d+h),
      (∫ ω, (‖realPath D t ω‖^2)^(j+2) ∂law D) ≤ A) :
    (∫ ω, (∫ z : Level, lagSquare D u z ω ∂(π : Measure Level))^(j+2) ∂law D) ≤
      (C*u*16*((j:ℝ)+2))^(j+2)*A := by
  let Q : Measure Level := π
  let n := ⌈h/u⌉₊
  have hn : h ≤ (n:ℝ)*u := (div_le_iff₀ hu).mp (Nat.le_ceil (h/u))
  have hnu : (n:ℝ)*u ≤ h+u := by
    have ht := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hh.le hu.le)).le hu.le
    simpa only [add_mul,div_mul_cancel₀ _ hu.ne',one_mul] using ht
  have hA' (θ : ℝ) (hθ : θ ∈ Ioc (0:ℝ) u) :
      (∫ ω, (‖realPath D (d+θ+(n:ℝ)*u-2*u) ω‖^2)^(j+2) ∂law D) ≤ A :=
    hA _ ⟨by linarith only [hh,hθ.1,hn,hud],by linarith only [hθ.2,hnu]⟩
  have hI := lagSquareWindow D hN hρ hh hu n j hn hA'
  have hPhys : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let f (ω : Point D) := ∫ z in d..d+h, lagSquare D u z ω
  have hm : Measurable f := by
    unfold f
    simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le)]
    exact (lagSquare_measurable D u).stronglyMeasurable.integral_prod_left'.measurable
  have hf_bounds (ω : Point D) : f ω ∈ Icc (0:ℝ) (h*4) := by
    have hj : IntervalIntegrable (fun t => lagSquare D u t ω) volume d (d+h) :=
      (lagSquare_continuous D hN hρ u ω).intervalIntegrable _ _
    have ht := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hh.le)
      hj (intervalIntegrable_const (c := (4:ℝ))) fun t _ => (lagSquare_bounds D u t ω).2
    rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at ht
    exact ⟨intervalIntegral.integral_nonneg (le_add_of_nonneg_right hh.le)
      (fun t _ => (lagSquare_bounds D u t ω).1),ht⟩
  have hfI : Integrable (fun ω => f ω^(j+2)) (law D) :=
    Integrable.of_bound (hm.pow_const _).aestronglyMeasurable ((h*4)^(j+2))
      (.of_forall fun ω => (Real.norm_of_nonneg (pow_nonneg (hf_bounds ω).1 _)).trans_le
        (pow_le_pow_left₀ (hf_bounds ω).1 (hf_bounds ω).2 _))
  have hrow (ω : Point D) : (∫ z : Level, lagSquare D u z ω ∂Q) ≤ C*f ω := by
    let μ := volume.restrict (Ioc d (d+h))
    have hc := (lagSquare_continuous D hN hρ u ω).measurable
    have hfm : Integrable (fun z => lagSquare D u z ω) μ :=
      Integrable.of_bound hc.aestronglyMeasurable 4 (.of_forall fun z => by
        rw [Real.norm_of_nonneg (lagSquare_bounds D u z ω).1]
        exact (lagSquare_bounds D u z ω).2)
    have he : (∫ z : Level,lagSquare D u z ω ∂Q) =
        ∫ z,lagSquare D u z ω ∂Q.map (Subtype.val : Level → ℝ) :=
      (integral_map measurable_subtype_coe.aemeasurable hc.aestronglyMeasurable).symm
    rw [he]
    have hb := integral_mono_measure hπ (.of_forall fun z => (lagSquare_bounds D u z ω).1)
      (hfm.smul_measure ENNReal.ofReal_ne_top)
    exact hb.trans_eq (by
      rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul]
      congr 1
      exact (intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le)).symm)
  have he : (∫ ω, (C*f ω)^(j+2) ∂law D) =
      (C*u)^(j+2)*(∫ ω, (f ω/u)^(j+2) ∂law D) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun ω => by
      change (C*f ω)^(j+2) = (C*u)^(j+2)*(f ω/u)^(j+2)
      rw [← mul_pow]
      congr 1
      field_simp
  calc
    _ ≤ ∫ ω, (C*f ω)^(j+2) ∂law D := by
      have hp (ω : Point D) : 0 ≤ ∫ z : Level, lagSquare D u z ω ∂Q :=
        integral_nonneg fun z => (lagSquare_bounds D u z ω).1
      exact integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (hp ω) _)
        (by simpa only [mul_pow] using hfI.const_mul (C^(j+2)))
        (.of_forall fun ω => pow_le_pow_left₀ (hp ω) (hrow ω) _)
    _ ≤ _ := by
      rw [he]
      refine (mul_le_mul_of_nonneg_left hI (pow_nonneg (mul_nonneg hC hu.le) _)).trans_eq ?_
      rw [← mul_assoc,← mul_pow]
      congr 2
      ring

end
end SKSharp.Path
