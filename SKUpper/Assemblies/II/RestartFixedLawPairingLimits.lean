module
public import SKUpper.Statements.II.RestartInnovationParts
public import FourPapersCommon.L2CauchySchwarz

@[expose] public section
noncomputable section

open MeasureTheory Filter Set FourPapersCommon
open scoped ENNReal NNReal Topology

namespace SKUpper

theorem tendsto_setIntegral_mul_of_integral_sq_sub_tendsto_zero
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (A : Set Ω)
    (w p : Ω → ℝ) (pn : ℕ → Ω → ℝ) (hw : MemLp w 2 P) (hp : MemLp p 2 P)
    (hpn : ∀ n, MemLp (pn n) 2 P)
    (hlim : Tendsto (fun n => ∫ x, (pn n x - p x)^2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in A, w x * pn n x ∂P) atTop
      (𝓝 (∫ x in A, w x * p x ∂P)) := by
  let Q := P.restrict A
  let R (n : ℕ) := ∫ x, (pn n x - p x)^2 ∂P
  let B := ∫ x, w x ^ 2 ∂Q
  have hwQ : MemLp w 2 Q := hw.mono_measure Measure.restrict_le_self
  have hpQ : MemLp p 2 Q := hp.mono_measure Measure.restrict_le_self
  have hpnQ (n : ℕ) : MemLp (pn n) 2 Q := (hpn n).mono_measure Measure.restrict_le_self
  have hint (f : Ω → ℝ) (hf : MemLp f 2 Q) : Integrable (fun x => w x * f x) Q :=
    hwQ.integrable_mul hf
  have hbound (n : ℕ) :
      ‖(∫ x, w x * pn n x ∂Q) - (∫ x, w x * p x ∂Q)‖ ≤ Real.sqrt (B * R n) := by
    have hdiff : MemLp (fun x => pn n x - p x) 2 P := (hpn n).sub hp
    have hdiffQ : MemLp (fun x => pn n x - p x) 2 Q := hdiff.mono_measure Measure.restrict_le_self
    have hR : (∫ x, (pn n x - p x)^2 ∂Q) ≤ R n :=
      integral_mono_measure (μ := Q) (ν := P) Measure.restrict_le_self
        (.of_forall fun x => sq_nonneg _) hdiff.integrable_sq
    rw [← integral_sub (hint (pn n) (hpnQ n)) (hint p hpQ), Real.norm_eq_abs]
    simp_rw [← mul_sub]
    exact integral_mul_abs_le_sqrt_moment_bounds w (fun x => pn n x - p x) hwQ hdiffQ
      B (R n) le_rfl hR
  have hB : Tendsto (fun n => Real.sqrt (B * R n)) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := B)).mul hlim).sqrt
    simpa only [mul_zero, Real.sqrt_zero] using h
  change Tendsto (fun n => ∫ x, w x * pn n x ∂Q) atTop (𝓝 (∫ x, w x * p x ∂Q))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) hbound hB

theorem elapsedMeasure_singleton_zero (a b t : Level) : elapsedMeasure a b {t} = 0 := by
  unfold elapsedMeasure
  rw [Measure.map_apply continuous_projIcc.measurable (measurableSet_singleton _),
    Measure.restrict_apply (continuous_projIcc.measurable (measurableSet_singleton _))]
  apply measure_mono_null _ (measure_singleton (t : ℝ))
  intro r hr
  have h01 : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hr.2.1, hr.2.2.trans b.property.2⟩
  have ht : projIcc 0 1 zero_le_one r = t := hr.1
  rw [projIcc_of_mem _ h01] at ht
  exact Set.mem_singleton_iff.mpr (congrArg Subtype.val ht)

private theorem elapsedLabel_ae_ne (a b : Level) (ν : Measure Level) [IsFiniteMeasure ν] :
    ∀ᵐ u ∂(elapsedMeasure a b).prod ν, u.1 ≠ u.2 := by
  let : IsFiniteMeasure (elapsedMeasure a b) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    infer_instance
  have hmeas : MeasurableSet {u : Level × Level | u.1 ≠ u.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  apply (Measure.ae_ae_comm hmeas).mpr
  refine .of_forall fun r => compl_mem_ae_iff.mpr ?_
  exact elapsedMeasure_singleton_zero a b r

theorem elapsedLabel_ae_eventually_strictFuture (a b : Level) (ν : Measure Level)
    [IsFiniteMeasure ν] {fixed : Set Level} (M : RetainedMesh fixed) :
    ∀ᵐ u ∂(elapsedMeasure a b).prod ν,
      ∀ᶠ n in atTop, u.1 < M.round n u.2 ↔ u.1 < u.2 := by
  filter_upwards [elapsedLabel_ae_ne a b ν] with u hu
  rcases lt_or_gt_of_ne hu with h | h
  · have hgap : 0 < ((u.2 : ℝ) - (u.1 : ℝ)) / 2 := by
      have hu' : (u.1 : ℝ) < u.2 := h
      linarith
    filter_upwards [M.uniform _ hgap] with n hn
    have hn' := (abs_le.mp (hn u.2)).1
    exact iff_of_true (show (u.1 : ℝ) < (M.round n u.2 : ℝ) by linarith) h
  · have hgap : 0 < ((u.1 : ℝ) - (u.2 : ℝ)) / 2 := by
      have hu' : (u.2 : ℝ) < u.1 := h
      linarith
    filter_upwards [M.uniform _ hgap] with n hn
    have hn' := (abs_le.mp (hn u.2)).2
    have hnlt : (M.round n u.2 : ℝ) < (u.1 : ℝ) := by
      have hu' : (u.2 : ℝ) < u.1 := h
      linarith
    exact iff_of_false (not_lt_of_ge hnlt.le) (not_lt_of_ge h.le)

theorem tendsto_integral_strictFuture_on_elapsedLabel (a b : Level) (ν : Measure Level)
    [IsFiniteMeasure ν] {fixed : Set Level} (M : RetainedMesh fixed)
    (fn : ℕ → Level × Level → ℝ) (f : Level × Level → ℝ)
    (hfn : ∀ n, Measurable (fn n))
    (K : ℝ) (hK : 0 ≤ K) (hBound : ∀ n u, ‖fn n u‖ ≤ K)
    (hlim : ∀ᵐ u ∂(elapsedMeasure a b).prod ν,
      Tendsto (fun n => fn n u) atTop (𝓝 (f u))) :
    Tendsto (fun n =>
      ∫ u, (if u.1 < M.round n u.2 then fn n u else 0) ∂(elapsedMeasure a b).prod ν) atTop
      (𝓝 (∫ u, (if u.1 < u.2 then f u else 0) ∂(elapsedMeasure a b).prod ν)) := by
  let : IsFiniteMeasure (elapsedMeasure a b) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    infer_instance
  refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => ?_)
    (integrable_const _) (fun n => .of_forall fun u => ?_) ?_
  · exact (Measurable.ite (measurableSet_lt measurable_fst ((M.measurable n).comp measurable_snd))
      (hfn n) measurable_const).aestronglyMeasurable
  · by_cases hu : u.1 < M.round n u.2
    · simpa only [ite_eq_left hu] using hBound n u
    · simpa only [ite_eq_right hu, norm_zero] using hK
  · filter_upwards [hlim, elapsedLabel_ae_eventually_strictFuture a b ν M] with u hu hcut
    have hEq : (fun n => if u.1 < M.round n u.2 then fn n u else 0) =ᶠ[atTop]
        (fun n => if u.1 < u.2 then fn n u else 0) := by
      filter_upwards [hcut] with n hn
      rw [if_congr hn rfl rfl]
    apply Tendsto.congr' hEq.symm
    split
    · exact hu
    · exact tendsto_const_nhds

end SKUpper
