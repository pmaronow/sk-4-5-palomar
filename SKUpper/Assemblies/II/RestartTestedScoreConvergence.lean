module
public import SKUpper.Assemblies.II.RestartFixedLawPairingLimits
public import SKUpper.Assemblies.II.MarkedLimitMovingGridV2
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SKUpper

private theorem finite_elapsed_score_measure (a b : Level) : IsFiniteMeasure (elapsedMeasure a b) := by
  unfold elapsedMeasure
  let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  infer_instance

theorem tendsto_tested_CDF_strictFuture
    (s b : Level) (ν : Measure Level) [IsFiniteMeasure ν]
    {fixed : Set Level} (M : RetainedMesh fixed)
    (dn An Bn : ℕ → Level → ℝ) (d A B : Level → ℝ)
    (hdn : ∀ n, Measurable (dn n)) (hAn : ∀ n, Measurable (An n))
    (hBn : ∀ n, Measurable (Bn n)) (hd : Measurable d) (hA : Measurable A) (hB : Measurable B)
    (K : ℝ) (hK : 0 ≤ K)
    (hdb : ∀ n t, ‖dn n t‖ ≤ 1) (hAb : ∀ n t, ‖An n t‖ ≤ K)
    (hBb : ∀ n r, ‖Bn n r‖ ≤ K)
    (hdb' : ∀ t, ‖d t‖ ≤ 1) (hAb' : ∀ t, ‖A t‖ ≤ K) (hBb' : ∀ r, ‖B r‖ ≤ K)
    (hLocalD : ∀ᵐ t ∂elapsedMeasure s b, Tendsto (fun n => dn n t) atTop (𝓝 (d t)))
    (hLocalA : ∀ᵐ t ∂elapsedMeasure s b, Tendsto (fun n => An n t) atTop (𝓝 (A t)))
    (hFuture : ∀ᵐ u ∂(elapsedMeasure s b).prod ν,
      u.1 < u.2 → Tendsto (fun n => Bn n u.2) atTop (𝓝 (B u.2))) :
    Tendsto (fun n => ∫ t, dn n t * An n t +
      (∫ r, if t < M.round n r then Bn n r else 0 ∂ν) ∂elapsedMeasure s b) atTop
      (𝓝 (∫ t, d t * A t + (∫ r in Ioi t, B r ∂ν) ∂elapsedMeasure s b)) := by
  let μ := elapsedMeasure s b
  let : IsFiniteMeasure μ := finite_elapsed_score_measure s b
  let G (n : ℕ) (u : Level × Level) :=
    if u.1 < M.round n u.2 then Bn n u.2 else 0
  let H (u : Level × Level) := if u.1 < u.2 then B u.2 else 0
  have hGm (n : ℕ) : Measurable (G n) :=
    Measurable.ite (measurableSet_lt measurable_fst ((M.measurable n).comp measurable_snd))
      ((hBn n).comp measurable_snd) measurable_const
  have hHm : Measurable H := Measurable.ite
    (measurableSet_lt measurable_fst measurable_snd) (hB.comp measurable_snd) measurable_const
  have hGb (n : ℕ) (u : Level × Level) : ‖G n u‖ ≤ K := by
    by_cases hu : u.1 < M.round n u.2
    · simpa only [G, ite_eq_left hu] using hBb n u.2
    · simpa only [G, ite_eq_right hu, norm_zero] using hK
  have hHb (u : Level × Level) : ‖H u‖ ≤ K := by
    by_cases hu : u.1 < u.2
    · simpa only [H, ite_eq_left hu] using hBb' u.2
    · simpa only [H, ite_eq_right hu, norm_zero] using hK
  have hFutureLimit : Tendsto (fun n => ∫ u, G n u ∂μ.prod ν) atTop
      (𝓝 (∫ u, H u ∂μ.prod ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => (hGm n).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall (hGb n))
    filter_upwards [hFuture, elapsedLabel_ae_eventually_strictFuture s b ν M] with u hu hcut
    have heq : (fun n => G n u) =ᶠ[atTop] (fun n => if u.1 < u.2 then Bn n u.2 else 0) := by
      filter_upwards [hcut] with n hn
      exact if_congr hn rfl rfl
    apply Tendsto.congr' heq.symm
    by_cases h : u.1 < u.2
    · simpa only [H, ite_eq_left h] using hu h
    · simp only [H, ite_eq_right h]
      exact tendsto_const_nhds
  have hLocBound (n : ℕ) (t : Level) : ‖dn n t * An n t‖ ≤ K := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hdb n t) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hAb n t)
  have hLocBound' (t : Level) : ‖d t * A t‖ ≤ K := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hdb' t) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hAb' t)
  have hLocalLimit : Tendsto (fun n => ∫ t, dn n t * An n t ∂μ) atTop
      (𝓝 (∫ t, d t * A t ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => ((hdn n).mul (hAn n)).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall (hLocBound n))
    filter_upwards [hLocalD, hLocalA] with t hdt hAt
    exact hdt.mul hAt
  have integral_split (f : Level → ℝ) (H₀ : Level × Level → ℝ)
      (hfm : Measurable f) (hfb : ∀ t, ‖f t‖ ≤ K) (hm : Measurable H₀) (hb : ∀ u, ‖H₀ u‖ ≤ K) :
      (∫ t, f t + (∫ r, H₀ (t,r) ∂ν) ∂μ) = (∫ t, f t ∂μ) + ∫ u, H₀ u ∂μ.prod ν := by
    have hi : Integrable H₀ (μ.prod ν) :=
      (integrable_const K).mono' hm.aestronglyMeasurable (.of_forall hb)
    have hfi : Integrable f μ :=
      (integrable_const K).mono' hfm.aestronglyMeasurable (.of_forall hfb)
    rw [integral_add hfi hi.integral_prod_left, integral_prod H₀ hi]
  have ht (t : Level) : (∫ r in Ioi t, B r ∂ν) = ∫ r, H (t,r) ∂ν := by
    rw [← integral_indicator measurableSet_Ioi]
    rfl
  simp_rw [ht]
  change Tendsto (fun n => ∫ t, dn n t * An n t + (∫ r, G n (t,r) ∂ν) ∂μ)
    atTop (𝓝 (∫ t, d t * A t + (∫ r, H (t,r) ∂ν) ∂μ))
  have hEq : (fun n => ∫ t, dn n t * An n t + (∫ r, G n (t,r) ∂ν) ∂μ) =
      fun n => (∫ t, dn n t * An n t ∂μ) + ∫ u, G n u ∂μ.prod ν :=
    funext fun n => integral_split _ _ ((hdn n).mul (hAn n)) (hLocBound n) (hGm n) (hGb n)
  rw [hEq, integral_split (fun t => d t * A t) H (hd.mul hA) hLocBound' hHm hHb]
  exact hLocalLimit.add hFutureLimit

theorem roundedTrial_cdf_tendsto_ae_elapsed (D : Trial) (s b : Level)
    {fixed : Set Level} (M : RetainedMesh fixed) :
    ∀ᵐ t : Level ∂elapsedMeasure s b,
      Tendsto (fun n => cdf (pinRoundedTrial D M n) t) atTop (𝓝 (cdf D t)) := by
  let : NullSingletonClass (elapsedMeasure s b) := ⟨elapsedMeasure_singleton_zero s b⟩
  have hAt := (FRSB.countable_parisi_atoms D.profile.val).preimage
    (show Function.Injective (fun t : Level => (t : ℝ)) from Subtype.coe_injective)
  filter_upwards [hAt.ae_notMem (elapsedMeasure s b)] with t ht
  have ht₀ : (D.profile.val : Measure Level) {q | (q : ℝ) = (t : ℝ)} = 0 := by
    apply le_antisymm _ bot_le
    exact not_lt.mp ht
  exact FRSB.tendsto_parisiCDF_of_level_null (tendsto_pinRoundedTrial_profile D M) ht₀

end SKUpper
