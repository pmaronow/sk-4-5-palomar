module
public import SKUpper.Statements.III.PhysicalColumnScalarFlow
import FourPapersCommon.LocalItoEndpoints
import Paper.ParisiRestartState
import QuantitativeFollowup.ScalarRestartFlow
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory StochasticCalculus
open Paper QuantitativeFollowup
open scoped Topology NNReal ENNReal ContDiff Interval

namespace SKUpper.W.K_III_5_6a_713bb0d07b44

private theorem scalarSpeed_pos (D : Trial) (hN : 2 ≤ D.N) : 0 < scalarSpeed D := by
  have hN' : (2 : ℝ) ≤ D.N := by exact_mod_cast hN
  have hβ := sq_pos_of_pos D.positiveBeta
  have hρ := D.timeRange
  unfold scalarSpeed fieldSpeed incidentVariance oldTime
  rcases eq_or_lt_of_le hρ.1 with h | h
  · rw [← h, mul_zero, zero_add]
    exact div_pos (mul_pos (mul_pos hβ (by norm_num)) (by linarith)) (by positivity)
  · exact add_pos_of_pos_of_nonneg (mul_pos hβ h)
      (div_nonneg (mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hρ.2)) (by linarith))
        (by positivity))

private theorem columnTransition_eq_restart (D : Trial) (hN : 2 ≤ D.N)
    (a : Overlap) (w x : ℝ) (haw : (a : ℝ) ≤ w) (hw : w ≤ 1)
    (F : ℝ → ℝ) (hF : Measurable F) :
    scalarColumnTransition D a w F x =
      ∫ sample, F (canonicalParisiRestartState (Real.sqrt (scalarSpeed D)) x (imageProfile D) a a.property.1
        (w - a).toNNReal sample) ∂canonicalBrownianMeasure := by
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let q : Overlap := ⟨w, a.property.1.trans haw, hw⟩
  have hq : (a : ℝ) ≤ q := haw
  have hs : 0 ≤ w - a := sub_nonneg.mpr haw
  have ht : (↑(w - a).toNNReal : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ hs]
    linarith [a.property.1]
  have hβ : β ≠ 0 := (Real.sqrt_pos.2 (scalarSpeed_pos D hN)).ne'
  have hend : Measurable (fun p : C(Overlap, ℝ) =>
      FourPapersCommon.parisiPhysicalRestartEndpoint β μ a q hq (x, p)) :=
    (FourPapersCommon.measurable_parisiPhysicalRestartEndpoint β hβ μ a q hq).comp
      (measurable_const.prodMk measurable_id)
  unfold scalarColumnTransition
  rw [projIcc_val, projIcc_of_mem _ q.property, dite_eq_left hq]
  change (∫ p, F (FourPapersCommon.parisiPhysicalRestartEndpoint β μ a q hq (x, p))
      ∂canonicalWienerMeasure) = _
  unfold canonicalWienerMeasure
  calc
    _ = ∫ sample, F (FourPapersCommon.parisiPhysicalRestartEndpoint β μ a q hq
        (x, canonicalBrownianPath sample)) ∂canonicalBrownianMeasure :=
      integral_map measurable_canonicalBrownianPath.aemeasurable (hF.comp hend).aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun sample => by
        change F (FourPapersCommon.parisiPhysicalRestartEndpoint β μ a q hq (x, canonicalBrownianPath sample)) =
          F (canonicalParisiRestartState β x μ a a.property.1 (w - a).toNNReal sample)
        apply congrArg F
        rw [scalarPhysicalRestartEndpoint_eq_flow β μ a q hq x _, canonicalParisiRestartState,
          canonicalParisiItoState_eq _ _ _ _ _ _ _ ht, Real.coe_toNNReal _ hs]
        rfl

private def averagingMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

private instance : IsProbabilityMeasure averagingMeasure :=
  ⟨by simp [averagingMeasure, Real.volume_Ioc]⟩

private def timeAverage (e : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ u, f (u * e + t) x ∂averagingMeasure

private theorem norm_timeAverage_le (e : ℝ) (f : ℝ → ℝ → ℝ) (B : ℝ)
    (hb : ∀ t x, ‖f t x‖ ≤ B) (t x : ℝ) : ‖timeAverage e f t x‖ ≤ B := by
  simpa only [timeAverage, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := averagingMeasure) (.of_forall fun u => hb (u * e + t) x))

private theorem continuous_timeAverage (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (B : ℝ) (hb : ∀ t x, ‖f t x‖ ≤ B) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => timeAverage p.1 f p.2.1 p.2.2) := by
  apply continuous_of_dominated (bound := fun _ => B)
  · intro p
    exact (hf.comp (((continuous_id.mul_const p.1).add_const p.2.1).prodMk
      continuous_const)).aestronglyMeasurable
  · exact fun p => .of_forall fun u => hb (u * p.1 + p.2.1) p.2.2
  · exact integrable_const _
  · exact .of_forall fun u => hf.comp (show
      Continuous (fun p : ℝ × (ℝ × ℝ) => (u * p.1 + p.2.1, p.2.2)) by fun_prop)

private theorem timeAverage_tendsto {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (B : ℝ)
    (hb : ∀ t x, ‖f t x‖ ≤ B) (t x : ℝ) :
    Tendsto (fun n => timeAverage (e n) f t x) atTop (𝓝 (f t x)) := by
  have hc : Continuous (fun e : ℝ => timeAverage e f t x) :=
    (continuous_timeAverage f hf B hb).comp
      (show Continuous (fun e : ℝ => (e, t, x)) by fun_prop)
  simpa [timeAverage, Function.comp_def] using (hc.tendsto 0).comp he

private theorem timeAverage_hasDerivAt_space (e : ℝ) (f fx : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hfx : Continuous (Function.uncurry fx))
    (B : ℝ) (hb : ∀ t x, ‖f t x‖ ≤ B) (hbx : ∀ t x, ‖fx t x‖ ≤ B)
    (hd : ∀ t x, HasDerivAt (f t) (fx t x) x) (t x : ℝ) :
    HasDerivAt (timeAverage e f t) (timeAverage e fx t x) x := by
  have hm (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) (y : ℝ) :
      AEStronglyMeasurable (fun u => g (u * e + t) y) averagingMeasure :=
    (hg.comp (((continuous_id.mul_const e).add_const t).prodMk
      continuous_const)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (univ_mem : univ ∈ 𝓝 x) (.of_forall (hm f hf))
    ((integrable_const B).mono' (hm f hf x) (.of_forall fun u => hb _ _))
    (hm fx hfx x) (.of_forall fun u y _ => hbx (u * e + t) y) (integrable_const B)
    (.of_forall fun u y _ => hd (u * e + t) y)).2

private theorem timeAverage_eq_interval {e : ℝ} (he : e ≠ 0) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeAverage e f t x = e⁻¹ * (∫ u in t..e + t, f u x) := by
  rw [timeAverage, averagingMeasure, ← intervalIntegral.integral_of_le zero_le_one,
    show (∫ u in (0 : ℝ)..1, f (u * e + t) x) = ∫ u in (0 : ℝ)..1, f (e * u + t) x by
      simp only [mul_comm e],
    intervalIntegral.integral_comp_mul_add (fun u => f u x) he]
  simp [smul_eq_mul]

private theorem timeAverage_hasDerivAt_time {e : ℝ} (he : e ≠ 0)
    (f dt : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hft : ∀ t s x, f s x - f t x = ∫ u in t..s, dt u x) (t x : ℝ) :
    HasDerivAt (fun t => timeAverage e f t x) (timeAverage e dt t x) t := by
  simp only [timeAverage_eq_interval he, ← hft]
  have hc : Continuous (fun s => f s x) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hd (s : ℝ) := (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have h := (((hd (e + t)).comp t ((hasDerivAt_id t).const_add e)).sub (hd t)).const_mul e⁻¹
  simp only [mul_one] at h
  convert h using 1
  ext s
  simp only [Pi.sub_apply, Function.comp_apply]
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (e + s))
    (hc.intervalIntegrable 0 s)]

private theorem continuousAt_shifted_source (dt : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry dt)) (hc : ∀ t, Continuous (dt t))
    (B : ℝ) (hb : ∀ t x, ‖dt t x‖ ≤ B) (Y : ℝ → ℝ) (hY : Continuous Y)
    (l r : ℝ) (hlr : l ≤ r) :
    ContinuousAt (fun e : ℝ => ∫ t in l..r, dt (t + e) (Y t)) 0 := by
  let F : ℝ → ℝ → ℝ := fun e t => dt t (Y (t - e))
  have hFm (e : ℝ) : Measurable (F e) :=
    hm.comp (measurable_id.prodMk (hY.measurable.comp (measurable_id.sub_const e)))
  have hi (e u v : ℝ) : IntervalIntegrable (F e) volume u v :=
    intervalIntegrable_const.mono_fun' (hFm e).aestronglyMeasurable
      (.of_forall fun t => hb t (Y (t - e)))
  have hp (v : ℝ) (hv : v ∈ Icc l r) :
      ContinuousAt (fun p : ℝ × ℝ => ∫ t in l - 1..p.2, F p.1 t) (0, v) := by
    apply intervalIntegral.continuousAt_parametric_primitive_of_dominated (fun _ => B) (l - 2) (r + 1)
    · exact fun e => (hFm e).aestronglyMeasurable
    · exact .of_forall fun e => .of_forall fun t => hb t (Y (t - e))
    · exact intervalIntegrable_const
    · exact .of_forall fun t => ((hc t).comp
        (hY.comp (continuous_const.sub continuous_id))).continuousAt
    · constructor <;> linarith
    · constructor <;> linarith [hv.1, hv.2]
    · simp
  have hp' (v : ℝ) (hv : v ∈ Icc l r) :
      ContinuousAt (fun e : ℝ => ∫ t in l - 1..v + e, F e t) 0 := by
    have harg : Continuous (fun e : ℝ => (e, v + e)) := by fun_prop
    exact (hp v hv).comp_of_eq harg.continuousAt (by simp)
  have H := (hp' r ⟨hlr, le_rfl⟩).sub (hp' l ⟨le_rfl, hlr⟩)
  convert H using 1
  ext e
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_interval_sub_left (hi e _ _) (hi e _ _),
    ← intervalIntegral.integral_comp_add_right (F e) e]
  simp [F]

private theorem tendsto_integral_timeAverage_source {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (dt : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry dt))
    (hc : ∀ t, Continuous (dt t)) (B : ℝ) (hb : ∀ t x, ‖dt t x‖ ≤ B)
    (Y : ℝ → ℝ) (hY : Continuous Y) (l r : ℝ) (hlr : l ≤ r) :
    Tendsto (fun n => ∫ t in l..r, timeAverage (e n) dt t (Y t)) atTop
      (𝓝 (∫ t in l..r, dt t (Y t))) := by
  let J : ℝ → ℝ := fun δ => ∫ t in l..r, dt (t + δ) (Y t)
  have hJ : ContinuousAt J 0 := continuousAt_shifted_source dt hm hc B hb Y hY l r hlr
  have hfub (n : ℕ) := FRSB.bounded_source_fubini averagingMeasure
    (fun t u => dt (u * e n + t) (Y t))
    (hm.comp ((measurable_snd.mul_const (e n)).add measurable_fst |>.prodMk
      (hY.measurable.comp measurable_fst)))
    B (fun t u => hb (u * e n + t) (Y t)) l r hlr
  have heq (n : ℕ) : (fun u => ∫ t in l..r, dt (u * e n + t) (Y t)) =
      fun u => J (u * e n) := by
    funext u
    simp only [J, add_comm (u * e n)]
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := averagingMeasure)
    (fun _ => B * |r - l|)
    (.of_forall fun n => heq n ▸ (hfub n).1.aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun u =>
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb (t + u * e n) (Y t)))
    (integrable_const _)
    (.of_forall fun u => by
      have H : Tendsto (fun n => u * e n) atTop (𝓝 0) := by
        simpa only [mul_zero] using he.const_mul u
      exact hJ.tendsto.comp H)
  have hi (n : ℕ) : (∫ t in l..r, timeAverage (e n) dt t (Y t)) =
      ∫ u, J (u * e n) ∂averagingMeasure := by
    dsimp only [timeAverage]
    rw [← (hfub n).2, heq]
  simpa only [← hi, integral_const, probReal_univ, one_smul, J, add_zero] using hd

private theorem measurable_timeAverage (e : ℝ) (f : ℝ → ℝ → ℝ)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (timeAverage e f)) := by
  have h : Measurable (fun (p : (ℝ × ℝ) × ℝ) => f (p.2 * e + p.1.1) p.1.2) :=
    hf.comp (((measurable_snd.mul_const e).add (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := averagingMeasure)).measurable

@[simp] private theorem timeAverage_zero (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeAverage 0 f t x = f t x := by simp [timeAverage]

private theorem integrated_ito {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Filtration ℝ≥0 ‹MeasurableSpace Ω›} [SigmaFiniteFiltration P V]
    {X d J : ℝ≥0 → Ω → ℝ} {β : ℝ} (hc : BoundedDriftItoCharacteristics P V X d J β)
    (f fx fxx dt : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hfx : Continuous (Function.uncurry fx))
    (hfxx : Continuous (Function.uncurry fxx))
    (hm : Measurable (Function.uncurry dt)) (hdt : ∀ t, Continuous (dt t))
    (B : ℝ≥0) (hb : ∀ t x, ‖f t x‖ ≤ B) (hbx : ∀ t x, ‖fx t x‖ ≤ B)
    (hbxx : ∀ t x, ‖fxx t x‖ ≤ B) (hbt : ∀ t x, ‖dt t x‖ ≤ B)
    (hx : ∀ t x, HasDerivAt (f t) (fx t x) x)
    (hxx : ∀ t x, HasDerivAt (fx t) (fxx t x) x)
    (ht : ∀ t s x, f s x - f t x = ∫ u in t..s, dt u x)
    (l r : ℝ≥0) (hlr : l ≤ r) :
    let g : ℝ → Ω → ℝ := fun t sample => dt t (X t.toNNReal sample) +
      (fx t (X t.toNNReal sample) * d t.toNNReal sample + (β^2 / 2) * fxx t (X t.toNNReal sample))
    IntervalIntegrable (fun t => ∫ sample, g t sample ∂P) volume l r ∧
      (∫ sample, f r (X r sample) ∂P) - (∫ sample, f l (X l sample) ∂P) =
        ∫ t in (l : ℝ)..(r : ℝ), ∫ sample, g t sample ∂P := by
  obtain ⟨D, hD⟩ := hc.bounded_drift
  let Y : ℝ → Ω → ℝ := fun t sample => X t.toNNReal sample
  have hY (sample : Ω) : Continuous (fun t => Y t sample) :=
    (hc.continuous_state sample).comp continuous_real_toNNReal
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hc.adapted_state t).mono (V.le t)).measurable
  have hYm : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hY (fun t => hXm t.toNNReal)
  let H : ℝ → ℝ → Ω → ℝ := fun e t sample =>
    timeAverage e fx t (Y t sample) * d t.toNNReal sample + (β^2 / 2) * timeAverage e fxx t (Y t sample)
  let G : ℝ → ℝ → Ω → ℝ := fun e t sample => timeAverage e dt t (Y t sample) + H e t sample
  let C : ℝ := B * D + (β^2 / 2) * B
  have hB (e t : ℝ) (sample : Ω) : ‖H e t sample‖ ≤ C := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (norm_timeAverage_le e fx B hbx _ _) (hD _ _) (norm_nonneg _) B.coe_nonneg
    · rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ β^2 / 2)]
      exact mul_le_mul_of_nonneg_left (norm_timeAverage_le e fxx B hbxx _ _) (by positivity)
  have hGB (e t : ℝ) (sample : Ω) : ‖G e t sample‖ ≤ B + C :=
    (norm_add_le _ _).trans (add_le_add (norm_timeAverage_le e dt B hbt _ _) (hB e t sample))
  have hHm (e : ℝ) : Measurable (Function.uncurry (H e)) :=
    (((measurable_timeAverage e fx hfx.measurable).comp (measurable_fst.prodMk hYm)).mul
      (hc.measurable_drift.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))).add
    (((measurable_timeAverage e fxx hfxx.measurable).comp (measurable_fst.prodMk hYm)).const_mul _)
  have hGm (e : ℝ) : Measurable (Function.uncurry (G e)) :=
    ((measurable_timeAverage e dt hm).comp (measurable_fst.prodMk hYm)).add (hHm e)
  have hlrR : (l : ℝ) ≤ r := NNReal.coe_le_coe.mpr hlr
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he' (n : ℕ) : e n ≠ 0 := by dsimp [e]; positivity
  have hcont (u : ℝ) (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
      (hFB : ∀ t x, ‖F t x‖ ≤ B) : Continuous (fun p : ℝ × ℝ => timeAverage u F p.1 p.2) :=
    (continuous_timeAverage F hF B hFB).comp (continuous_const.prodMk continuous_id)
  have hmean (n : ℕ) :
      (∫ sample, timeAverage (e n) f r (X r sample) ∂P) -
        (∫ sample, timeAverage (e n) f l (X l sample) ∂P) =
        ∫ t in (l : ℝ)..(r : ℝ), ∫ sample, G (e n) t sample ∂P := by
    let F := timeAverage (e n) f
    have hdx (t x : ℝ) := timeAverage_hasDerivAt_space (e n) f fx hf hfx B hb hbx hx t x
    have hdxx (t x : ℝ) := timeAverage_hasDerivAt_space (e n) fx fxx hfx hfxx B hbx hbxx hxx t x
    have hd (t x : ℝ) := timeAverage_hasDerivAt_time (he' n) f dt hf ht t x
    have h₁ (t : ℝ) : deriv (F t) = timeAverage (e n) fx t :=
      funext fun x => (hdx t x).deriv
    have h₂ (t : ℝ) : deriv (deriv (F t)) = timeAverage (e n) fxx t := by
      rw [h₁]
      exact funext fun x => (hdxx t x).deriv
    have hC2 (t : ℝ) : ContDiff ℝ 2 (F t) := by
      rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, h₁,
        contDiff_one_iff_deriv]
      refine ⟨fun x => (hdx t x).differentiableAt, by simp, fun x => (hdxx t x).differentiableAt, ?_⟩
      rw [show deriv (timeAverage (e n) fx t) = timeAverage (e n) fxx t from
        funext fun x => (hdxx t x).deriv]
      exact (hcont _ fxx hfxx hbxx).comp (continuous_const.prodMk continuous_id)
    have hT (t x : ℝ) : itoTimeDerivative F t x =
        (e n)⁻¹ * (f (e n + t) x - f t x) := by
      rw [itoTimeDerivative, (hd t x).deriv, timeAverage_eq_interval (he' n), ← ht]
    have hTC : Continuous (fun p : ℝ × ℝ => itoTimeDerivative F p.1 p.2) := by
      simp only [hT]
      exact ((hf.comp (show Continuous (fun p : ℝ × ℝ => (e n + p.1, p.2)) by fun_prop)).sub
        hf).const_mul _
    have hI (t : ℝ≥0) : Integrable (fun sample => F t (X t sample)) P :=
      (integrable_const (B : ℝ)).mono'
        (((hcont _ f hf hb).measurable.comp (measurable_const.prodMk (hXm t))).aestronglyMeasurable)
        (.of_forall fun sample => norm_timeAverage_le (e n) f B hb _ _)
    have herr := FRSB.ito_expectation_source_error hc F (hcont _ f hf hb)
      (fun x t => (hd t x).differentiableAt) hC2 hTC
      (by simpa only [itoSpaceDerivative, h₁] using hcont (e n) fx hfx hbx)
      (by simpa only [itoSpaceSecondDerivative, h₂] using hcont (e n) fxx hfxx hbxx)
      l r hlr B (fun t _ x => by rw [itoSpaceDerivative, h₁]; exact norm_timeAverage_le (e n) fx B hbx t x)
      (G (e n)) (hGm _) (B + C) (hGB _) (fun _ => 0) intervalIntegrable_const
      (fun sample t _ => by
        unfold hjbGenerator itoTimeDerivative itoSpaceDerivative itoSpaceSecondDerivative G H Y
        rw [(hd t _).deriv, h₂, h₁]
        ring_nf
        simp) (hI l) (hI r)
    rw [intervalIntegral.integral_zero, norm_le_zero_iff] at herr
    exact sub_eq_zero.mp herr
  have hL (t : ℝ≥0) : Tendsto (fun n => ∫ sample, timeAverage (e n) f t (X t sample) ∂P) atTop
      (𝓝 (∫ sample, f t (X t sample) ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => (B : ℝ))
      (.of_forall fun n => ((hcont _ f hf hb).measurable.comp
        (measurable_const.prodMk (hXm t))).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun sample => norm_timeAverage_le (e n) f B hb _ _)
      (integrable_const _) (.of_forall fun sample => timeAverage_tendsto he f hf B hb t (X t sample))
  have hFub (u : ℝ) := FRSB.bounded_source_fubini P (G u) (hGm u) (B + C) (hGB u) l r hlrR
  have hRω (sample : Ω) : Tendsto (fun n => ∫ t in (l : ℝ)..(r : ℝ), G (e n) t sample) atTop
      (𝓝 (∫ t in (l : ℝ)..(r : ℝ), G 0 t sample)) := by
    have hi (u : ℝ) : IntervalIntegrable (fun t => timeAverage u dt t (Y t sample)) volume l r :=
      intervalIntegrable_const.mono_fun' ((measurable_timeAverage u dt hm).comp
        (measurable_id.prodMk (hY sample).measurable)).aestronglyMeasurable
        (.of_forall fun t => norm_timeAverage_le u dt B hbt t (Y t sample))
    have hHi (u : ℝ) : IntervalIntegrable (fun t => H u t sample) volume l r :=
      intervalIntegrable_const.mono_fun' ((hHm u).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable (.of_forall fun t => hB u t sample)
    simp only [G, intervalIntegral.integral_add (hi _) (hHi _)]
    simp only [timeAverage_zero]
    apply (tendsto_integral_timeAverage_source he dt hm hdt B hbt _ (hY sample) l r hlrR).add
    simp only [intervalIntegral.integral_of_le hlrR]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact .of_forall fun n => ((hHm _).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact .of_forall fun n => .of_forall fun t => hB _ t sample
    · exact integrable_const _
    · apply Eventually.of_forall
      intro t
      simpa only [H, timeAverage_zero] using
        ((timeAverage_tendsto he fx hfx B hbx t (Y t sample)).mul_const (d t.toNNReal sample)).add
          ((timeAverage_tendsto he fxx hfxx B hbxx t (Y t sample)).const_mul (β^2 / 2))
  have hR := tendsto_integral_filter_of_dominated_convergence (μ := P)
    (fun _ => (B + C) * |(r : ℝ) - l|)
    (.of_forall fun n => (hFub (e n)).1.aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun sample =>
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hGB _ t sample))
    (integrable_const _) (.of_forall hRω)
  simp only [(hFub _).2] at hR
  have heq := tendsto_nhds_unique ((hL r).sub (hL l)) (hR.congr (fun n => (hmean n).symm))
  have hint := FourPapersCommon.intervalIntegrable_bounded_source_expectation (P := P)
    (G 0) (hGm 0) (B + C) (hGB 0) l r
  simpa only [G, H, Y, timeAverage_zero] using And.intro hint heq

private def restrictedTimeDerivative (l r : ℝ) (dt : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (Ioc l r).indicator (fun s => dt s x) t

private theorem clamped_increment (l r : ℝ) (hlr : l ≤ r) (f dt : ℝ → ℝ → ℝ)
    (ht : ∀ a b : ℝ, l ≤ a → a ≤ b → b ≤ r → ∀ x, f b x - f a x = ∫ s in a..b, dt s x)
    (hi : ∀ a b x, IntervalIntegrable (fun s => restrictedTimeDerivative l r dt s x) volume a b)
    (a b x : ℝ) :
    f (projIcc l r hlr b) x - f (projIcc l r hlr a) x =
      ∫ s in a..b, restrictedTimeDerivative l r dt s x := by
  let z := fun s => restrictedTimeDerivative l r dt s x
  have hin (v : ℝ) (hv : v ∈ Icc l r) : (∫ s in l..v, z s) = ∫ s in l..v, dt s x := by
    simp only [intervalIntegral.integral_of_le hv.1]
    apply setIntegral_congr_fun measurableSet_Ioc
    exact fun s hs => indicator_of_mem (show s ∈ Ioc l r from ⟨hs.1, hs.2.trans hv.2⟩) _
  have hzero (u v : ℝ) (huv : u ≤ v) (hs : Disjoint (Ioc u v) (Ioc l r)) :
      (∫ s in u..v, z s) = 0 := by
    rw [intervalIntegral.integral_of_le huv]
    calc
      _ = ∫ s in Ioc u v, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioc
        (fun s hs' => indicator_of_notMem (fun h => Set.disjoint_left.mp hs hs' h) _)
      _ = 0 := integral_zero ℝ ℝ
  have hp (v : ℝ) : f (projIcc l r hlr v) x - f l x = ∫ s in l..v, z s := by
    by_cases hv : v ≤ l
    · rw [projIcc_of_le_left hlr hv]
      change f l x - f l x = _
      rw [intervalIntegral.integral_symm v l, hzero v l hv (Set.disjoint_left.mpr
        (fun _ hs hs' => hs'.1.not_ge hs.2)), neg_zero, sub_self]
    by_cases hv' : r ≤ v
    · rw [projIcc_of_right_le hlr hv']
      change f r x - f l x = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi l r x) (hi r v x),
        hzero r v hv' (Set.disjoint_left.mpr (fun s hs hs' => hs.1.not_ge hs'.2)),
        add_zero, hin r ⟨hlr, le_rfl⟩]
      exact ht l r le_rfl hlr le_rfl x
    · have hvl := le_of_not_ge hv
      have hvr := le_of_not_ge hv'
      rw [projIcc_of_mem hlr ⟨hvl, hvr⟩, hin v ⟨hvl, hvr⟩]
      exact ht l v le_rfl hvl hvr x
  rw [← intervalIntegral.integral_interval_sub_left (hi l b x) (hi l a x), ← hp b, ← hp a]
  ring

public theorem main : SKUpper.PhysicalColumnScalarForwardStatement := by
  intro D hN W dW a b₀ b₁ x ha hab hbb hb₁ hW
  obtain ⟨hjets, hdm, hdc, ⟨Bt, hBt, htB⟩, htime⟩ := hW
  obtain ⟨B0, hB0, h0, h0c⟩ := hjets 0
  obtain ⟨B1, hB1, h1, h1c⟩ := hjets 1
  obtain ⟨B2, hB2, h2, h2c⟩ := hjets 2
  let B : ℝ≥0 := ⟨B0 + B1 + B2 + Bt, by positivity⟩
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let a' : Overlap := ⟨a, ha, hab.trans (hbb.trans hb₁)⟩
  let X := canonicalParisiRestartState β x μ a ha
  let d := canonicalParisiRestartDrift β x μ a ha
  let hc := boundedDriftItoCharacteristics_canonicalParisiRestartState β x μ a ha
  have hβsq : β^2 = scalarSpeed D := Real.sq_sqrt (scalarSpeed_pos D hN).le
  let l : ℝ≥0 := (b₀ - a).toNNReal
  let r : ℝ≥0 := (b₁ - a).toNNReal
  have hl : (l : ℝ) = b₀ - a := Real.coe_toNNReal _ (sub_nonneg.mpr hab)
  have hr : (r : ℝ) = b₁ - a := Real.coe_toNNReal _ (sub_nonneg.mpr (hab.trans hbb))
  have hlr : l ≤ r := Real.toNNReal_mono (sub_le_sub_right hbb a)
  let c : ℝ → Icc b₀ b₁ := fun t => projIcc b₀ b₁ hbb (t + a)
  let jet (j : ℕ) (t y : ℝ) := iteratedDeriv j (W (c t)) y
  let z := restrictedTimeDerivative b₀ b₁ dW
  let dt : ℝ → ℝ → ℝ := fun t => z (t + a)
  have hjc (j : ℕ) (hj : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv j (W p.1) p.2)
      (Icc b₀ b₁ ×ˢ univ)) : Continuous (Function.uncurry (jet j)) := by
    have hcc : Continuous c := continuous_projIcc.comp (continuous_id.add_const a)
    exact hj.comp_continuous (((continuous_subtype_val.comp hcc).comp continuous_fst).prodMk
      continuous_snd) (fun p => ⟨(c p.1).property, mem_univ _⟩)
  have h0B (t y : ℝ) : ‖jet 0 t y‖ ≤ B :=
    ((h0 _ (c t).property).2 y).trans (by change B0 ≤ B0 + B1 + B2 + Bt; linarith)
  have h1B (t y : ℝ) : ‖jet 1 t y‖ ≤ B :=
    ((h1 _ (c t).property).2 y).trans (by change B1 ≤ B0 + B1 + B2 + Bt; linarith)
  have h2B (t y : ℝ) : ‖jet 2 t y‖ ≤ B :=
    ((h2 _ (c t).property).2 y).trans (by change B2 ≤ B0 + B1 + B2 + Bt; linarith)
  have hzB (t y : ℝ) : ‖z t y‖ ≤ Bt := by
    by_cases h : t ∈ Ioc b₀ b₁
    · rw [show z t y = dW t y from indicator_of_mem h _]
      exact htB t ⟨h.1.le, h.2⟩ y
    · rw [show z t y = 0 from indicator_of_notMem h _, norm_zero]
      exact hBt
  have hdtB (t y : ℝ) : ‖dt t y‖ ≤ B :=
    (hzB _ _).trans (by change Bt ≤ B0 + B1 + B2 + Bt; linarith)
  have hzm : Measurable (Function.uncurry z) :=
    hdm.indicator (measurableSet_Ioc.preimage measurable_fst)
  have hdtm : Measurable (Function.uncurry dt) :=
    hzm.comp ((measurable_fst.add_const a).prodMk measurable_snd)
  have hdtc (t : ℝ) : Continuous (dt t) := by
    by_cases h : t + a ∈ Ioc b₀ b₁
    · rw [show dt t = dW (t + a) from funext fun _ => indicator_of_mem h _]
      exact hdc (t + a) ⟨h.1.le, h.2⟩
    · rw [show dt t = fun _ => 0 from funext fun _ => indicator_of_notMem h _]
      exact continuous_const
  have hzI (u v y : ℝ) : IntervalIntegrable (fun s => z s y) volume u v :=
    intervalIntegrable_const.mono_fun' (hzm.comp (measurable_id.prodMk
      measurable_const)).aestronglyMeasurable (.of_forall fun s => hzB s y)
  have ht (t s y : ℝ) : jet 0 s y - jet 0 t y = ∫ u in t..s, dt u y := by
    simp only [jet, iteratedDeriv_zero, dt]
    rw [intervalIntegral.integral_comp_add_right (fun u => z u y) a]
    exact clamped_increment b₀ b₁ hbb W dW (fun u v hu huv hv y => (htime u v hu huv hv y).2)
      hzI (t + a) (s + a) y
  have hxd (t y : ℝ) : HasDerivAt (jet 0 t) (jet 1 t y) y := by
    rw [show jet 0 t = W (c t) from iteratedDeriv_zero, show jet 1 t = deriv (W (c t)) from iteratedDeriv_one]
    exact (((h2 _ (c t).property).1.differentiable (by norm_num)) y).hasDerivAt
  have h2eq (F : ℝ → ℝ) : iteratedDeriv 2 F = deriv (deriv F) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hxxd (t y : ℝ) : HasDerivAt (jet 1 t) (jet 2 t y) y := by
    rw [show jet 1 t = deriv (W (c t)) from iteratedDeriv_one,
      show jet 2 t = deriv (deriv (W (c t))) from h2eq _]
    have hd := (h2 _ (c t).property).1.differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at hd
    exact (hd y).hasDerivAt
  obtain ⟨hi, hI⟩ := integrated_ito hc (jet 0) (jet 1) (jet 2) dt
    (hjc 0 h0c) (hjc 1 h1c) (hjc 2 h2c) hdtm hdtc B h0B h1B h2B hdtB hxd hxxd ht l r hlr
  let G : ℝ → ℝ := fun t => ∫ sample,
    dt t (X t.toNNReal sample) + (jet 1 t (X t.toNNReal sample) * d t.toNNReal sample +
      (β^2 / 2) * jet 2 t (X t.toNNReal sample)) ∂canonicalBrownianMeasure
  change IntervalIntegrable G volume l r at hi
  change (∫ sample, jet 0 r (X r sample) ∂canonicalBrownianMeasure) -
    (∫ sample, jet 0 l (X l sample) ∂canonicalBrownianMeasure) =
      ∫ t in (l : ℝ)..(r : ℝ), G t at hI
  have hj_eq (j : ℕ) (w : ℝ) (hw : w ∈ Icc b₀ b₁) : jet j (w - a) = iteratedDeriv j (W w) := by
    simp only [jet, c, sub_add_cancel, projIcc_of_mem hbb hw]
  have hend (w : ℝ) (hw : w ∈ Icc b₀ b₁) : scalarColumnTransition D a w (W w) x =
      ∫ sample, jet 0 (w - a) (X (w - a).toNNReal sample) ∂canonicalBrownianMeasure := by
    rw [hj_eq 0 w hw, iteratedDeriv_zero]
    exact columnTransition_eq_restart D hN a' w x (hab.trans hw.1) (hw.2.trans hb₁) _
      (h2 w hw).1.continuous.measurable
  have hgen (w : ℝ) (hw : w ∈ Ioc b₀ b₁) :
      scalarColumnTransition D a w (fun y => dW w y + scalarColumnGenerator D w (W w) y) x =
        G (w - a) := by
    have hw' : w ∈ Icc b₀ b₁ := ⟨hw.1.le, hw.2⟩
    have hx1 : Continuous (deriv (W w)) := (h2 w hw').1.continuous_deriv (by norm_num)
    have hx2 : Continuous (deriv (deriv (W w))) := by
      rw [← h2eq]
      exact ContDiff.continuous_iteratedDeriv' 2 (h2 w hw').1
    have hdc' : Continuous (scalarColumnDrift D w) :=
      ((continuous_parisiGradient β μ).comp (continuous_const.prodMk continuous_id)).const_mul _
    have hm : Measurable (fun y => dW w y + scalarColumnGenerator D w (W w) y) :=
      ((hdc w hw').add ((hx2.const_mul _).add (hdc'.mul hx1))).measurable
    rw [columnTransition_eq_restart D hN a' w x (hab.trans hw'.1) (hw.2.trans hb₁) _ hm]
    apply integral_congr_ae
    refine .of_forall fun sample => ?_
    have he : (↑(w - a).toNNReal : ℝ) = w - a :=
      Real.coe_toNNReal _ (sub_nonneg.mpr (hab.trans hw'.1))
    have hle : (↑(w - a).toNNReal : ℝ) ≤ 1 := by rw [he]; linarith [hw.2.trans hb₁]
    have hd := canonicalParisiRestartDrift_eq β x μ a ha (w - a).toNNReal hle sample
    rw [he, add_sub_cancel, hβsq] at hd
    change d (w - a).toNNReal sample = _ at hd
    dsimp only [G]
    rw [show dt (w - a) = dW w by
      funext y; simp only [dt, z, sub_add_cancel, restrictedTimeDerivative, indicator_of_mem hw],
      hj_eq 1 w hw', iteratedDeriv_one, hj_eq 2 w hw', h2eq, hd, hβsq]
    unfold scalarColumnGenerator scalarColumnDrift scalarColumnGradient
    change _ + (_ * _ + _ * _) = _
    ring
  have he₀ := hend b₀ ⟨le_rfl, hbb⟩
  have he₁ := hend b₁ ⟨hbb, le_rfl⟩
  have hi' := hi.comp_sub_right a
  rw [hl, hr, sub_add_cancel, sub_add_cancel] at hi'
  refine ⟨(intervalIntegrable_congr (by
    rw [uIoc_of_le hbb]
    exact fun w hw => (hgen w hw).symm)).1 hi', ?_⟩
  rw [he₀, he₁]
  change (∫ sample, jet 0 (b₁ - a) (X r sample) ∂canonicalBrownianMeasure) -
    (∫ sample, jet 0 (b₀ - a) (X l sample) ∂canonicalBrownianMeasure) = _
  rw [← hl, ← hr, hI, hl, hr]
  rw [sub_eq_add_neg b₀ a, sub_eq_add_neg b₁ a, ← intervalIntegral.integral_comp_add_right G (-a)]
  rw [intervalIntegral.integral_of_le hbb, intervalIntegral.integral_of_le hbb]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro w hw
  exact (hgen w hw).symm

end SKUpper.W.K_III_5_6a_713bb0d07b44
