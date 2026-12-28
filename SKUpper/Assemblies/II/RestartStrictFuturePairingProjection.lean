module
public import SKUpper.Statements.II.RestartStrictFuturePairingsV3
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantitativePaper
open scoped ENNReal Topology

namespace SKUpper

theorem setIntegral_strictFuture_score_of_sections
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (μ ν : Measure Level)
    [IsFiniteMeasure P] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B : Set Level) (A : Set Ω) (hB : MeasurableSet B)
    (C : Level × Ω → ℝ) (J : Level × Level × Ω → ℝ) (d : Level → ℝ)
    (hC : Measurable C) (hJ : Measurable J) (hd : Measurable d)
    (K : ℝ) (hK : 0 ≤ K) (hCb : ∀ u, ‖C u‖ ≤ K)
    (hJb : ∀ u, ‖J u‖ ≤ K) (hdb : ∀ t, ‖d t‖ ≤ 1)
    (hpair : ∀ t ∈ B, ∀ r, t < r →
      (∫ x in A, J (t, r, x) ∂P) = ∫ x in A, C (r, x) ∂P) :
    (∫ u in B ×ˢ A, (d u.1 * C u + ∫ r in Ioi u.1, J (u.1, r, u.2) ∂ν) ∂(μ.prod P)) =
      ∫ t in B, (d t * (∫ x in A, C (t, x) ∂P) +
        ∫ r in Ioi t, (∫ x in A, C (r, x) ∂P) ∂ν) ∂μ := by
  let R := P.restrict A
  let tail (u : Level × Ω) := ∫ r in Ioi u.1, J (u.1, r, u.2) ∂ν
  have htail : Measurable tail := by
    let K₀ (v : (Level × Ω) × Level) : ℝ :=
      if v.1.1 < v.2 then J (v.1.1, v.2, v.1.2) else 0
    have hK₀ : Measurable K₀ := Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd)
      (hJ.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))) measurable_const
    have he (u : Level × Ω) : tail u = ∫ r, K₀ (u, r) ∂ν := by
      dsimp only [tail]
      rw [← integral_indicator measurableSet_Ioi]
      rfl
    rw [show tail = (fun u => ∫ r, K₀ (u, r) ∂ν) from funext he]
    exact hK₀.stronglyMeasurable.integral_prod_right'.measurable
  have htailb (u : Level × Ω) : ‖tail u‖ ≤ K * ν.real univ := by
    have h := norm_integral_le_of_norm_le_const (μ := ν.restrict (Ioi u.1))
      (f := fun r => J (u.1, r, u.2)) (C := K) (.of_forall fun r => hJb (u.1, r, u.2))
    rw [measureReal_restrict_apply_univ] at h
    exact h.trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hK)
  have hc (u : Level × Ω) : ‖d u.1 * C u‖ ≤ K := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hdb _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hCb u)
  let S (u : Level × Ω) := d u.1 * C u + tail u
  have hS : Integrable S ((μ.restrict B).prod R) :=
    (integrable_const (K + K * ν.real univ)).mono'
      (((hd.comp measurable_fst).mul hC).add htail).aestronglyMeasurable
      (.of_forall fun u => (norm_add_le _ _).trans (add_le_add (hc u) (htailb u)))
  change (∫ u in B ×ˢ A, S u ∂(μ.prod P)) = _
  rw [← Measure.prod_restrict, integral_prod S hS]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hB] with t ht
  have hCt : Integrable (fun x => d t * C (t, x)) R :=
    (integrable_const K).mono'
      (measurable_const.mul (hC.comp measurable_prodMk_left)).aestronglyMeasurable
      (.of_forall fun x => hc (t, x))
  have hTt : Integrable (fun x => tail (t, x)) R :=
    (integrable_const (K * ν.real univ)).mono'
      (htail.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun x => htailb (t, x))
  have hJt : Integrable (Function.uncurry fun r x => J (t, r, x)) ((ν.restrict (Ioi t)).prod R) :=
    (integrable_const K).mono' (hJ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun u => hJb (t, u.1, u.2))
  change MeasureTheory.integral R (fun x => d t * C (t, x) + tail (t, x)) = _
  rw [integral_add hCt hTt, integral_const_mul]
  congr 1
  calc
    MeasureTheory.integral R (fun x => tail (t, x)) =
        ∫ r in Ioi t, ∫ x in A, J (t, r, x) ∂P ∂ν :=
      (integral_integral_swap hJt).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hpair t ht r hr

end SKUpper
