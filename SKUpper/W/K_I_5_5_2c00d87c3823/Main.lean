module
public import SKUpper.Statements.I.MassSlideTracesParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace SKUpper

private theorem massSlide_path_is_mix (D : Trial) (path : ℝ → Profile D.s)
    (η : Measure Level) (y : Level)
    (hpath : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      cdf (atProfile D (path ε)) x = cdf D x + ε * slideVelocity η y x)
    (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) :
    (path ε).val = Paper.parisiMix D.profile.val (path 1).val ε := by
  apply FRSB.eq_of_parisiCDFDistance_eq_zero
  unfold Paper.parisiCDFDistance
  have hEq : EqOn
      (fun x => |Paper.parisiCDF (path ε).val x -
        Paper.parisiCDF (Paper.parisiMix D.profile.val (path 1).val ε) x|)
      (fun _ => 0) (uIcc (0 : ℝ) 1) := by
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    have hεx := hpath ε hε x hx'
    have h1x := hpath 1 (by norm_num) x hx'
    change Paper.parisiCDF (path ε).val x =
      Paper.parisiCDF D.profile.val x + ε * slideVelocity η y x at hεx
    change Paper.parisiCDF (path 1).val x =
      Paper.parisiCDF D.profile.val x + 1 * slideVelocity η y x at h1x
    change |Paper.parisiCDF (path ε).val x -
      Paper.parisiCDF (Paper.parisiMix D.profile.val (path 1).val ε) x| = 0
    rw [hεx, Paper.parisiCDF_mix _ _ ε x hε, h1x]
    rw [abs_eq_zero]
    ring
  rw [intervalIntegral.integral_congr hEq]
  simp

private lemma nhdsGT_le_Icc_diff :
    𝓝[>] (0:ℝ) ≤ 𝓝[Icc (0:ℝ) 1 \ {0}] (0:ℝ) :=
  nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
    fun e he => ⟨⟨he.1.le, he.2.le⟩, he.1.ne'⟩)

private lemma ae_ne_one_sub (s : ℝ) : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ 1 - s := by
  have h : ({1 - s} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton (1 - s))
  filter_upwards [h] with w hw
  exact hw

private lemma centerInt_pt_bound {s : ℝ} {C : ℝ → ℝ} (hC : IsCenter s C) {x w : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hw0 : 0 < w) (hw1 : w < 1 - s) :
    ‖2 * (x - C w)‖ ≤ 2 := by
  have hCw := hC.2.2 w ⟨hw0, hw1⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2, hCw.1, hCw.2]

private lemma centerInt_norm_le {s : ℝ} {C : ℝ → ℝ} (hC : IsCenter s C) {x p q : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) (1 - s)) (hq : q ∈ Icc (0:ℝ) (1 - s)) :
    ‖∫ w in p..q, 2 * (x - C w)‖ ≤ 2 * |q - p| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [ae_ne_one_sub s] with w hw hwI
  rcases Set.mem_uIoc.mp hwI with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact centerInt_pt_bound hC hx (lt_of_le_of_lt hp.1 h1)
      (lt_of_le_of_ne (h2.trans hq.2) hw)
  · exact centerInt_pt_bound hC hx (lt_of_le_of_lt hq.1 h1)
      (lt_of_le_of_ne (h2.trans hp.2) hw)

private lemma centerInt_ii {s : ℝ} {C : ℝ → ℝ} (hC : IsCenter s C) {x p q : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) (1 - s)) (hq : q ∈ Icc (0:ℝ) (1 - s)) :
    IntervalIntegrable (fun w => 2 * (x - C w)) volume p q := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 2) ?_ ?_ ?_
  · show volume (Ioc (min p q) (max p q)) ≠ ⊤
    exact measure_Ioc_lt_top.ne
  · exact (measurable_const.mul (measurable_const.sub hC.1)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae (ae_ne_one_sub s)]
      with w hwI hw
    rcases Set.mem_uIoc.mp hwI with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact centerInt_pt_bound hC hx (lt_of_le_of_lt hp.1 h1)
        (lt_of_le_of_ne (h2.trans hq.2) hw)
    · exact centerInt_pt_bound hC hx (lt_of_le_of_lt hq.1 h1)
        (lt_of_le_of_ne (h2.trans hp.2) hw)

private lemma convex_aux {a v e b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (h1 : 0 ≤ a + v)
    (h2 : a + v ≤ b) (he : e ∈ Icc (0:ℝ) 1) : a + e * v ∈ Icc (0:ℝ) b := by
  rcases le_total 0 v with hv | hv
  · constructor
    · nlinarith [mul_nonneg he.1 hv]
    · nlinarith [mul_nonneg (sub_nonneg.2 he.2) hv]
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 he.2) (neg_nonneg.2 hv)]
    · nlinarith [mul_nonneg he.1 (neg_nonneg.2 hv)]

private lemma massSlide_cdf_deriv {s : ℝ} {C : ℝ → ℝ} (hC : IsCenter s C) (hs0 : 0 ≤ s)
    {a v d : ℝ → ℝ} {M : ℝ} (ha : Measurable a) (hv : Measurable v)
    (hcomb : ∀ x ∈ Icc (0:ℝ) 1, ∀ e ∈ Icc (0:ℝ) 1, a x + e * v x ∈ Icc (0:ℝ) (1 - s))
    (hvM : ∀ x, |v x| ≤ M)
    (hpt : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt
      (fun e => ∫ w in (a x + e * v x)..(1 - s), 2 * (x - C w)) (d x) (Icc (0:ℝ) 1) 0) :
    IntegrableOn d (Ioc (0:ℝ) 1) ∧
    HasDerivWithinAt (fun e => ∫ x in (0:ℝ)..1, ∫ w in (a x + e * v x)..(1 - s), 2 * (x - C w))
      (∫ x in (0:ℝ)..1, d x) (Icc (0:ℝ) 1) 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ → ℝ,
      ∀ e x, F e x = ∫ w in (a x + e * v x)..(1 - s), 2 * (x - C w) := ⟨_, fun _ _ => rfl⟩
  have hFpt : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun e => F e x) (d x) (Icc (0:ℝ) 1) 0 := by
    intro x hx
    simpa only [hFdef] using hpt x hx
  obtain ⟨pr, hprmem, hpr⟩ : ∃ pr : ℝ → ℝ, (∀ e, pr e ∈ Icc (0:ℝ) 1) ∧
      ∀ e ∈ Icc (0:ℝ) 1, pr e = e :=
    ⟨fun e => max 0 (min e 1), fun e => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
      fun e he => by
        show max 0 (min e 1) = e
        rw [min_eq_left he.2, max_eq_right he.1]⟩

  have hFmeas : ∀ e ∈ Icc (0:ℝ) 1, AEStronglyMeasurable (fun x => F e x)
      (volume.restrict (Ioc (0:ℝ) 1)) := by
    intro e he
    have hc : Measurable (fun x => a x + e * v x) := ha.add (measurable_const.mul hv)
    let Gp : ℝ × ℝ → ℝ := fun p => Set.indicator
      {q : ℝ × ℝ | a q.1 + e * v q.1 < q.2 ∧ q.2 ≤ 1 - s}
      (fun q => 2 * (q.1 - C q.2)) p
    have hGp : Measurable Gp := by
      refine Measurable.indicator ?_ ?_
      · exact measurable_const.mul (measurable_fst.sub (hC.1.comp measurable_snd))
      · exact (measurableSet_lt (hc.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
    have hSM : StronglyMeasurable (fun x => ∫ w, Gp (x, w)) :=
      StronglyMeasurable.integral_prod_right' (ν := volume) hGp.stronglyMeasurable
    have hEq : ∀ x ∈ Ioc (0:ℝ) 1, (∫ w, Gp (x, w)) = F e x := by
      intro x hx
      have hxI : x ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hx
      have hle : a x + e * v x ≤ 1 - s := (hcomb x hxI e he).2
      have key : (fun w => Gp (x, w)) = Set.indicator (Ioc (a x + e * v x) (1 - s))
          (fun w => 2 * (x - C w)) := by
        funext w
        simp only [Gp, Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Ioc]
      rw [hFdef, intervalIntegral.integral_of_le hle, key, integral_indicator measurableSet_Ioc]
    exact hSM.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc hEq)

  have hdiff : ∀ x ∈ Icc (0:ℝ) 1, ∀ e ∈ Icc (0:ℝ) 1,
      ‖F e x - F 0 x‖ ≤ 2 * (|e| * |v x|) := by
    intro x hx e he
    have hA := hcomb x hx e he
    have hB := hcomb x hx 0 h0
    have hbI : (1 - s) ∈ Icc (0:ℝ) (1 - s) := ⟨le_trans hB.1 hB.2, le_rfl⟩
    have hII1 := centerInt_ii hC hx hA hB
    have hII2 := centerInt_ii hC hx hB hbI
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hII1 hII2
    have hF : F e x - F 0 x = ∫ w in (a x + e * v x)..(a x + 0 * v x), 2 * (x - C w) := by
      rw [hFdef, hFdef]
      linarith
    have hcc : |a x + 0 * v x - (a x + e * v x)| = |e| * |v x| := by
      rw [show a x + 0 * v x - (a x + e * v x) = -(e * v x) by ring, abs_neg, abs_mul]
    rw [hF]
    refine (centerInt_norm_le hC hx hA hB).trans (le_of_eq ?_)
    rw [hcc]
  have hFint : ∀ e ∈ Icc (0:ℝ) 1, IntegrableOn (fun x => F e x) (Ioc (0:ℝ) 1) := by
    intro e he
    refine IntegrableOn.of_bound measure_Ioc_lt_top (hFmeas e he) 2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxI : x ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hx
    have hc := hcomb x hxI e he
    have hbI : (1 - s) ∈ Icc (0:ℝ) (1 - s) := ⟨le_trans hc.1 hc.2, le_rfl⟩
    have hb := centerInt_norm_le hC hxI hc hbI
    rw [hFdef]
    refine hb.trans ?_
    have h1 : |(1 - s) - (a x + e * v x)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hc.1, hc.2], by linarith [hc.1, hc.2]⟩
    linarith

  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → ℝ → ℝ, ∀ e x, Φ e x = (F (pr e) x - F 0 x) / pr e :=
    ⟨fun e x => (F (pr e) x - F 0 x) / pr e, fun _ _ => rfl⟩
  have hΦeq : ∀ e ∈ Icc (0:ℝ) 1, ∀ x, Φ e x = (F e x - F 0 x) / e := by
    intro e he x
    rw [hΦdef, hpr e he]
  have hΦmeas : ∀ e, AEStronglyMeasurable (fun x => Φ e x) (volume.restrict (Ioc (0:ℝ) 1)) := by
    intro e
    have h1 := hFmeas (pr e) (hprmem e)
    have h2 := hFmeas 0 h0
    exact (AEStronglyMeasurable.mul_const (AEStronglyMeasurable.sub h1 h2) (pr e)⁻¹).congr
      (ae_of_all _ (fun x => by simp [hΦdef, div_eq_mul_inv]))
  have hNe : NeBot (𝓝[Icc (0:ℝ) 1 \ {0}] (0:ℝ)) :=
    (inferInstance : NeBot (𝓝[>] (0:ℝ))).mono nhdsGT_le_Icc_diff
  have hlimx : ∀ x ∈ Icc (0:ℝ) 1,
      Tendsto (fun e => Φ e x) (𝓝[Icc (0:ℝ) 1 \ {0}] (0:ℝ)) (𝓝 (d x)) := by
    intro x hx
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hFpt x hx)
    refine Tendsto.congr' ?_ h
    filter_upwards [eventually_mem_nhdsWithin] with e he
    rw [hΦeq e ⟨he.1.1, he.1.2⟩ x, slope_def_field, sub_zero]
  have hslope_bd : ∀ x ∈ Icc (0:ℝ) 1, ∀ e ∈ Icc (0:ℝ) 1, e ≠ 0 →
      ‖(F e x - F 0 x) / e‖ ≤ 2 * M := by
    intro x hx e he hne
    have he' : 0 < |e| := abs_pos.mpr hne
    rw [norm_div, Real.norm_eq_abs e, div_le_iff₀ he']
    have h1 := hdiff x hx e he
    have h2 : |e| * |v x| ≤ |e| * M := mul_le_mul_of_nonneg_left (hvM x) (abs_nonneg e)
    nlinarith [h1, h2]
  have hΦbd : ∀ᶠ e in 𝓝[Icc (0:ℝ) 1 \ {0}] (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ‖Φ e x‖ ≤ 2 * M := by
    filter_upwards [eventually_mem_nhdsWithin] with e he x hx
    rw [hΦeq e ⟨he.1.1, he.1.2⟩ x]
    exact hslope_bd x hx e ⟨he.1.1, he.1.2⟩ he.2
  have hdbd : ∀ x ∈ Icc (0:ℝ) 1, ‖d x‖ ≤ 2 * M := fun x hx =>
    le_of_tendsto (hlimx x hx).norm (hΦbd.mono fun e he => he x hx)
  have hlimae : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)),
      Tendsto (fun e => Φ e x) (𝓝[Icc (0:ℝ) 1 \ {0}] (0:ℝ)) (𝓝 (d x)) :=
    ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => hlimx x (Ioc_subset_Icc_self hx))
  have hdmeas : AEStronglyMeasurable d (volume.restrict (Ioc (0:ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae _ (fun e => hΦmeas e) hlimae
  have hdint : IntegrableOn d (Ioc (0:ℝ) 1) :=
    IntegrableOn.of_bound measure_Ioc_lt_top hdmeas (2 * M)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => hdbd x (Ioc_subset_Icc_self hx)))
  have hGlim : Tendsto (fun e => ∫ x in Ioc (0:ℝ) 1, Φ e x)
      (𝓝[Icc (0:ℝ) 1 \ {0}] (0:ℝ)) (𝓝 (∫ x in Ioc (0:ℝ) 1, d x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * M)
      (Eventually.of_forall (fun e => hΦmeas e)) ?_ ?_ hlimae
    · filter_upwards [hΦbd] with e hbd
      exact ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => hbd x (Ioc_subset_Icc_self hx))
    · exact integrableOn_const measure_Ioc_lt_top.ne

  have hGs : ∀ e ∈ Icc (0:ℝ) 1, e ≠ 0 →
      slope (fun e' => ∫ x in (0:ℝ)..1, F e' x) 0 e = ∫ x in Ioc (0:ℝ) 1, Φ e x := by
    intro e he hne
    simp only [slope_def_field, sub_zero]
    rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
      intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
      ← integral_sub (hFint e he) (hFint 0 h0), ← integral_div]
    exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun x _ => (hΦeq e he x).symm))
  have hdI : (∫ x in (0:ℝ)..1, d x) = ∫ x in Ioc (0:ℝ) 1, d x :=
    intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)
  have hGd : HasDerivWithinAt (fun e => ∫ x in (0:ℝ)..1, F e x) (∫ x in (0:ℝ)..1, d x)
      (Icc (0:ℝ) 1) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, hdI]
    refine Tendsto.congr' ?_ hGlim
    filter_upwards [eventually_mem_nhdsWithin] with e he
    exact (hGs e ⟨he.1.1, he.1.2⟩ he.2).symm
  exact ⟨hdint, by
    simpa only [hFdef] using hGd⟩

private lemma massSlide_final {g f1 d : ℝ → ℝ} {fs : ℝ} (hfs : 0 < fs)
    (hpt : ∀ x, g x = f1 x + 1 / 2 * d x) (hd : IntegrableOn d (Ioc (0:ℝ) 1))
    (hK : 0 ≤ fs / 2 * (∫ x in (0:ℝ)..1, f1 x) + fs / 4 * ∫ x in (0:ℝ)..1, d x) :
    0 ≤ ∫ x in (0:ℝ)..1, g x := by
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  have hI1 := intervalIntegral.integral_of_le (μ := volume) (f := f1) h01
  have hJ := intervalIntegral.integral_of_le (μ := volume) (f := d) h01
  have hG := intervalIntegral.integral_of_le (μ := volume) (f := g) h01
  rw [hI1, hJ] at hK
  rw [hG]
  by_cases hg : IntegrableOn g (Ioc (0:ℝ) 1)
  · have hf1 : IntegrableOn f1 (Ioc (0:ℝ) 1) := by
      refine (hg.sub (Integrable.const_mul hd (1 / 2))).congr_fun (fun x _ => ?_)
        measurableSet_Ioc
      show g x - 1 / 2 * d x = f1 x
      rw [hpt x]
      ring
    have hint : ∫ x in Ioc (0:ℝ) 1, g x =
        (∫ x in Ioc (0:ℝ) 1, f1 x) + 1 / 2 * ∫ x in Ioc (0:ℝ) 1, d x := by
      rw [← integral_const_mul, ← integral_add hf1 (Integrable.const_mul hd _)]
      exact integral_congr_ae (ae_of_all _ hpt)
    have hpos : 0 ≤ fs / 2 * ∫ x in Ioc (0:ℝ) 1, g x := by
      rw [hint]
      have e : fs / 2 * ((∫ x in Ioc (0:ℝ) 1, f1 x) + 1 / 2 * ∫ x in Ioc (0:ℝ) 1, d x) =
          fs / 2 * (∫ x in Ioc (0:ℝ) 1, f1 x) + fs / 4 * ∫ x in Ioc (0:ℝ) 1, d x := by ring
      rw [e]
      exact hK
    exact (mul_nonneg_iff_of_pos_left (half_pos hfs)).mp hpos
  · exact le_of_eq (integral_undef hg).symm

end SKUpper

public theorem SKUpper.W.K_I_5_5_2c00d87c3823.main :
    SKUpper.MassSlideTracesLeftSlideTraceStatement →
    SKUpper.MassSlideTracesRightSlideTraceStatement →
    SKUpper.MassSlidePenaltyCDFStatement →
    SKUpper.MassSlideFeasibleCDFStatement →
    SKUpper.MassSlideObjectiveVariationStatement := by
  intro leftTrace rightTrace penalty feasible
  intro D C η y hpen hη
  have hρ : 0 < D.ρ := hpen.1
  have hcenter : IsCenter D.s C := hpen.2.1
  letI : IsFiniteMeasure (freeMeasure D) := by
    change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    infer_instance
  rcases feasible D η y hη with ⟨path, hpath0, hpath⟩
  let μ1 : Paper.ParisiMeasure := (path 1).val
  have hmix (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) :
      (path ε).val = Paper.parisiMix D.profile.val μ1 ε := by
    exact massSlide_path_is_mix D path η y hpath ε hε
  have ht : oldTime D < 1 := by
    unfold oldTime
    linarith
  have hcoef : ((1 - oldTime D) * D.β ^ 2) / 2 =
      fieldSpeed D.β D.ρ / 2 := by
    unfold oldTime fieldSpeed
    ring
  have hfieldMix := QuantitativeFollowup.hasDerivWithinAt_vectorMeasureFunctional_mix_deficit
    D.positiveSize D.profile.val μ1 D.β (oldTime D) D.s D.positiveBeta.ne' ht
  have hfieldMix' : HasDerivWithinAt
      (fun ε => fieldFunctional D.N D.β D.ρ D.s
        (Paper.parisiMix D.profile.val μ1 ε))
      (fieldSpeed D.β D.ρ / 2 *
        ((∫ q : Level, QuantitativeFollowup.vectorOverlapDeficit
          (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q ∂(μ1 : Measure Level)) -
         (∫ q : Level, QuantitativeFollowup.vectorOverlapDeficit
          (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
          ∂(D.profile.val : Measure Level)))) (Icc (0 : ℝ) 1) 0 := by
    rw [← hcoef]
    simpa only [fieldFunctional, oldTime] using hfieldMix
  have hpair :
      (∫ q : Level, QuantitativeFollowup.vectorOverlapDeficit
        (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
        ∂(μ1 : Measure Level)) -
      (∫ q : Level, QuantitativeFollowup.vectorOverlapDeficit
        (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
        ∂(D.profile.val : Measure Level)) =
      ∫ x in (0 : ℝ)..1,
        slideVelocity η y x *
          (expectedSelfOverlap D (projIcc 0 1 (by norm_num) x) - x) := by
    rw [QuantitativeFollowup.vectorOverlapDeficit_cdf_pairing]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    have h1x := hpath 1 (by norm_num) x hx'
    change Paper.parisiCDF μ1 x =
      Paper.parisiCDF D.profile.val x + 1 * slideVelocity η y x at h1x
    change (Paper.parisiCDF μ1 x - Paper.parisiCDF D.profile.val x) *
      (QuantitativeFollowup.vectorMeanOverlapReal (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) x - x) =
      slideVelocity η y x *
        (expectedSelfOverlap D (projIcc 0 1 (by norm_num) x) - x)
    rw [show Paper.parisiCDF μ1 x - Paper.parisiCDF D.profile.val x =
      slideVelocity η y x by linarith [h1x]]
    rfl
  have hfieldMix'' : HasDerivWithinAt
      (fun ε => fieldFunctional D.N D.β D.ρ D.s
        (Paper.parisiMix D.profile.val μ1 ε))
      (fieldSpeed D.β D.ρ / 2 *
        (∫ x in (0 : ℝ)..1,
          slideVelocity η y x *
            (expectedSelfOverlap D (projIcc 0 1 (by norm_num) x) - x)))
      (Icc (0 : ℝ) 1) 0 := by
    simpa only [hpair] using hfieldMix'
  have hfield : HasDerivWithinAt
      (fun ε => fieldFunctional D.N D.β D.ρ D.s (path ε).val)
      (fieldSpeed D.β D.ρ / 2 *
        (∫ x in (0 : ℝ)..1,
          slideVelocity η y x *
            (expectedSelfOverlap D (projIcc 0 1 (by norm_num) x) - x)))
      (Icc (0 : ℝ) 1) 0 := by
    apply hfieldMix''.congr
    · intro ε hε
      rw [hmix ε hε]
    · rw [hmix 0 (by norm_num)]
  let b : ℝ := 1 - D.s
  let a : ℝ → ℝ := fun x => cdf D x - D.s
  let v : ℝ → ℝ := fun x => slideVelocity η y x
  let F : ℝ → ℝ → ℝ := fun ε x =>
    ∫ w in (a x + ε * v x)..b, 2 * (x - C w)
  let d : ℝ → ℝ := fun x =>
    -2 * (x - (if (y : ℝ) ≤ x then centerRightTrace D.s C (a x)
      else centerLeftTrace D.s C (a x))) * v x
  have hηfin : η univ < ∞ := by
    exact lt_of_le_of_lt (hη univ) (measure_lt_top (freeMeasure D) univ)
  have hvpos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hxy : (y : ℝ) ≤ x) :
      0 ≤ v x := by
    have hnon := measureReal_nonneg (μ := η) (s := {q : Level | (q : ℝ) ≤ x})
    have hsub := measureReal_mono (μ := η) (s₁ := {q : Level | (q : ℝ) ≤ x})
      (s₂ := univ) (by intro q hq; trivial) hηfin.ne
    dsimp [v, slideVelocity]
    rw [if_pos hxy]
    linarith
  have hvneg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hxy : ¬ (y : ℝ) ≤ x) :
      v x ≤ 0 := by
    have hnon := measureReal_nonneg (μ := η) (s := {q : Level | (q : ℝ) ≤ x})
    dsimp [v, slideVelocity]
    rw [if_neg hxy]
    linarith
  have ha (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : a x ∈ Icc 0 b := by
    have hl := QuantitativePaper.scalarFloor_cdf_lower D.profile.property hx.1
    have hu := Paper.parisiCDF_le_one D.profile.val x
    change D.s ≤ cdf D x at hl
    change cdf D x ≤ 1 at hu
    dsimp [a, b]
    constructor <;> linarith
  have hEnd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      cdf (atProfile D (path 1)) x = cdf D x + v x := by
    have h := hpath 1 (by norm_num) x hx
    simpa [v] using h
  have hEndBounds (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      0 ≤ a x + v x ∧ a x + v x ≤ b := by
    have hl := QuantitativePaper.scalarFloor_cdf_lower (path 1).property hx.1
    have hu := Paper.parisiCDF_le_one (path 1).val x
    have he := hEnd x hx
    change D.s ≤ cdf (atProfile D (path 1)) x at hl
    change cdf (atProfile D (path 1)) x ≤ 1 at hu
    dsimp [a, b]
    constructor <;> linarith
  have hpoint (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun ε => F ε x) (d x) (Icc (0 : ℝ) 1) 0 := by
    by_cases hxy : (y : ℝ) ≤ x
    · have hv := hvpos x hx hxy
      have hbounds := hEndBounds x hx
      have hd := rightTrace D.s C D.floorRange hcenter x (a x) (v x) hx (ha x hx)
        hv hbounds.2
      simpa [F, d, hxy] using hd
    · have hv := hvneg x hx hxy
      have hbounds := hEndBounds x hx
      have hd := leftTrace D.s C D.floorRange hcenter x (a x) (v x) hx (ha x hx)
        hv hbounds.1
      simpa [F, d, hxy] using hd
  let G : ℝ → ℝ := fun ε => ∫ x in (0 : ℝ)..1, F ε x
  let B : ℝ := ∫ w, (C w) ^ 2 ∂freeRanks D.s
  let K : ℝ → ℝ := fun ε => fieldFunctional D.N D.β D.ρ D.s (path ε).val +
    fieldSpeed D.β D.ρ / 4 * (B + G ε)
  have hpenPath (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) :
      rankPenaltyFromCDF D.s C (cdf (atProfile D (path ε))) = B + G ε := by
    unfold rankPenaltyFromCDF
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    change (∫ w in (cdf (atProfile D (path ε)) x - D.s)..(1 - D.s),
      2 * (x - C w)) = F ε x
    rw [hpath ε hε x hx']
    dsimp [F, a, v, b, G]
    ring_nf
  have hobj (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) :
      centerObjective D C (path ε) = K ε := by
    have hp := penalty (atProfile D (path ε)) C hcenter
    change rankDistanceSq D.s (canonicalFreeRank (atProfile D (path ε))) C =
      rankPenaltyFromCDF D.s C (cdf (atProfile D (path ε))) at hp
    change fieldFunctional D.N D.β D.ρ D.s (path ε).val +
        fieldSpeed D.β D.ρ / 4 *
          rankDistanceSq D.s (canonicalFreeRank (atProfile D (path ε))) C = K ε
    rw [hp, hpenPath ε hε]
  have hKmin (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) : K 0 ≤ K ε := by
    have hmin := hpen.2.2 (path ε)
    have h0 := hobj 0 (by norm_num)
    rw [hpath0] at h0
    have he := hobj ε hε
    rw [← h0, ← he]
    exact hmin

  have hmonoC : Monotone (cdf D) := fun x x' hxx' => Paper.parisiCDF_monotone _ hxx'
  have hA : Measurable a := hmonoC.measurable.sub_const D.s
  have hmonoη : Monotone (fun x : ℝ => η.real {q : Level | (q : ℝ) ≤ x}) := by
    intro x x' hxx'
    exact measureReal_mono (μ := η) (fun q (hq : (q : ℝ) ≤ x) => le_trans hq hxx')
      (ne_top_of_le_ne_top hηfin.ne (measure_mono (subset_univ _)))
  have hV : Measurable v := by
    show Measurable (fun x => slideVelocity η y x)
    unfold slideVelocity
    exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const).sub hmonoη.measurable
  have hvM : ∀ x, |v x| ≤ η.real univ := by
    intro x
    have h1 := measureReal_nonneg (μ := η) (s := {q : Level | (q : ℝ) ≤ x})
    have h2 := measureReal_mono (μ := η) (s₁ := {q : Level | (q : ℝ) ≤ x})
      (s₂ := univ) (by intro q _; trivial) hηfin.ne
    have h3 := measureReal_nonneg (μ := η) (s := (univ : Set Level))
    dsimp only [v, slideVelocity]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hcomb : ∀ x ∈ Icc (0 : ℝ) 1, ∀ e ∈ Icc (0 : ℝ) 1, a x + e * v x ∈ Icc (0 : ℝ) (1 - D.s) :=
    fun x hx e he => convex_aux (ha x hx).1 (ha x hx).2 (hEndBounds x hx).1 (hEndBounds x hx).2 he
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun e => ∫ w in (a x + e * v x)..(1 - D.s), 2 * (x - C w)) (d x) (Icc (0 : ℝ) 1) 0 :=
    fun x hx => hpoint x hx
  obtain ⟨hdInt, hGd⟩ := massSlide_cdf_deriv hcenter D.floorRange.1.le hA hV hcomb hvM hpt
  have hG : HasDerivWithinAt G (∫ x in (0 : ℝ)..1, d x) (Icc (0 : ℝ) 1) 0 := hGd
  have hfs : 0 < fieldSpeed D.β D.ρ := by
    unfold fieldSpeed
    exact mul_pos (pow_pos D.positiveBeta 2) hρ
  have hKd : HasDerivWithinAt K
      (fieldSpeed D.β D.ρ / 2 * (∫ x in (0 : ℝ)..1,
          slideVelocity η y x *
            (expectedSelfOverlap D (projIcc 0 1 (by norm_num) x) - x)) +
        fieldSpeed D.β D.ρ / 4 * ∫ x in (0 : ℝ)..1, d x) (Icc (0 : ℝ) 1) 0 :=
    hfield.add ((hG.const_add B).const_mul (fieldSpeed D.β D.ρ / 4))
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 ≤ slope K 0 e := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with e he
    rw [slope_def_field, sub_zero]
    exact div_nonneg (by linarith [hKmin e ⟨he.1.le, he.2.le⟩]) he.1.le
  have hK0 := ge_of_tendsto
    (((hasDerivWithinAt_iff_tendsto_slope.mp hKd).mono_left nhdsGT_le_Icc_diff)) hev
  refine massSlide_final (g := fun x => (expectedSelfOverlap D (projIcc 0 1 (by norm_num) x) -
      2 * x + (if (y : ℝ) ≤ x then centerRightTrace D.s C (cdf D x - D.s)
        else centerLeftTrace D.s C (cdf D x - D.s))) * slideVelocity η y x)
    (f1 := fun x => slideVelocity η y x *
      (expectedSelfOverlap D (projIcc 0 1 (by norm_num) x) - x))
    (d := d) hfs ?_ hdInt hK0
  intro x
  simp only [d]
  ring
