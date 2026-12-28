module
public import SKUpper.Statements.VI.PositiveMultiplierExcessParts
public import SKUpper.Native.Scalar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SKUpper.PMEGridComparison

private theorem abs_le_amgm (y ε : ℝ) (hε : 0 < ε) : |y| ≤ (y ^ 2 / ε + ε) / 2 := by
  have key : 2 * ε * |y| ≤ y ^ 2 + ε ^ 2 := by
    nlinarith [sq_nonneg (|y| - ε), sq_abs y]
  rw [div_add' _ _ _ hε.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith

private theorem le_of_amgm {x b a : ℝ} (ha : 0 ≤ a) (hb : b ≤ a ^ 2)
    (h : ∀ ε > 0, x ≤ (b / ε + ε) / 2) : x ≤ a := by
  rcases ha.lt_or_eq with ha | ha
  · have h1 := h a ha
    have h2 : b / a ≤ a ^ 2 / a := div_le_div_of_nonneg_right hb ha.le
    have h3 : a ^ 2 / a = a := by field_simp
    linarith
  · subst ha
    by_contra hx
    push Not at hx
    have h1 := h x hx
    have h2 : b / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simpa using hb) hx.le
    linarith

private theorem integral_abs_le_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : MemLp T 2 P) {a : ℝ} (ha : 0 ≤ a)
    (hsq : (∫ ω, T ω ^ 2 ∂P) ≤ a ^ 2) : (∫ ω, |T ω| ∂P) ≤ a := by
  have hT1 : Integrable T P := hT.integrable (by norm_num)
  have hT2 : Integrable (fun ω => T ω ^ 2) P := hT.integrable_sq
  apply le_of_amgm ha hsq
  intro ε hε
  have hrhs : Integrable (fun ω => (T ω ^ 2 / ε + ε) / 2) P :=
    ((hT2.div_const ε).add (integrable_const ε)).div_const 2
  calc (∫ ω, |T ω| ∂P) ≤ ∫ ω, (T ω ^ 2 / ε + ε) / 2 ∂P :=
        integral_mono hT1.abs hrhs (fun ω => abs_le_amgm (T ω) ε hε)
    _ = ((∫ ω, T ω ^ 2 ∂P) / ε + ε) / 2 := by
        rw [integral_div, integral_add (hT2.div_const ε) (integrable_const ε), integral_div]
        simp

private theorem cdf_sub_abs_le (a b : Paper.ParisiMeasure) (t : ℝ) :
    |Paper.parisiCDF a t - Paper.parisiCDF b t| ≤ 1 := by
  have := Paper.parisiCDF_nonneg a t
  have := Paper.parisiCDF_nonneg b t
  have := Paper.parisiCDF_le_one a t
  have := Paper.parisiCDF_le_one b t
  rw [abs_le]; constructor <;> linarith

private theorem primitive_abs_le (a b : Paper.ParisiMeasure) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |scalarCDFPrimitive a b r| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := 1) (C := 1)
    (f := fun t => Paper.parisiCDF a t - Paper.parisiCDF b t)
    (fun t _ => by simpa [Real.norm_eq_abs] using cdf_sub_abs_le a b t)
  have : |(1 : ℝ) - r| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  simp only [scalarCDFPrimitive, Real.norm_eq_abs] at h ⊢
  nlinarith

private theorem primitive_continuous (a b : Paper.ParisiMeasure) :
    Continuous (scalarCDFPrimitive a b) := by
  have hint : ∀ x y : ℝ, IntervalIntegrable
      (fun t => Paper.parisiCDF a t - Paper.parisiCDF b t) volume x y :=
    fun x y => (Paper.parisiCDF_intervalIntegrable a x y).sub
      (Paper.parisiCDF_intervalIntegrable b x y)
  have hc := (intervalIntegral.continuous_primitive hint 1).neg
  convert hc using 1
  funext t
  simp only [scalarCDFPrimitive]
  rw [intervalIntegral.integral_symm]
  rfl

private theorem tail_abs_le_one (a b : Paper.ParisiMeasure) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ t in r..1, |scalarCDFPrimitive a b t|) ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := 1) (C := 1)
    (f := fun t => |scalarCDFPrimitive a b t|) (fun t ht => by
      rw [uIoc_of_le hr.2] at ht
      simpa [Real.norm_eq_abs] using
        primitive_abs_le a b ⟨hr.1.trans ht.1.le, ht.2⟩)
  have : |(1 : ℝ) - r| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  rw [Real.norm_eq_abs] at h
  nlinarith [le_abs_self (∫ t in r..1, |scalarCDFPrimitive a b t|)]

private theorem tail_abs_le_L2 (a b : Paper.ParisiMeasure) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ t in r..1, |scalarCDFPrimitive a b t|) ≤ scalarCDFPrimitiveL2 a b := by
  have hPc := primitive_continuous a b
  have h01 : (∫ t in r..1, |scalarCDFPrimitive a b t|) ≤
      ∫ t in (0 : ℝ)..1, |scalarCDFPrimitive a b t| :=
    intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl
      (Eventually.of_forall fun t => abs_nonneg _) (hPc.abs.intervalIntegrable 0 1)
  refine h01.trans ?_
  have hsqint : IntervalIntegrable (fun t => scalarCDFPrimitive a b t ^ 2) volume 0 1 :=
    (hPc.pow 2).intervalIntegrable 0 1
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, scalarCDFPrimitive a b t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)
  apply le_of_amgm (Real.sqrt_nonneg _) (by
    show _ ≤ Real.sqrt _ ^ 2
    rw [Real.sq_sqrt hnn])
  intro ε hε
  calc (∫ t in (0 : ℝ)..1, |scalarCDFPrimitive a b t|)
      ≤ ∫ t in (0 : ℝ)..1, (scalarCDFPrimitive a b t ^ 2 / ε + ε) / 2 := by
        apply intervalIntegral.integral_mono_on (by norm_num) (hPc.abs.intervalIntegrable 0 1)
          (((hPc.pow 2).div_const ε |>.add continuous_const).div_const 2 |>.intervalIntegrable 0 1)
        intro t _
        exact abs_le_amgm _ ε hε
    _ = ((∫ t in (0 : ℝ)..1, scalarCDFPrimitive a b t ^ 2) / ε + ε) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add
          (hsqint.div_const ε) intervalIntegrable_const, intervalIntegral.integral_div]
        simp

private theorem continuousOn_mix (a b : Paper.ParisiMeasure) :
    ContinuousOn (Paper.parisiMix a b) (Icc (0 : ℝ) 1) := by
  intro θ hθ
  rw [ContinuousWithinAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hcont : Continuous (fun x : ℝ =>
      (1 - x) * (∫ r, f r ∂(a : Measure Paper.Overlap)) +
        x * (∫ r, f r ∂(b : Measure Paper.Overlap))) := by
    fun_prop
  have hlim := hcont.continuousWithinAt (s := Icc (0 : ℝ) 1) (x := θ)
  rw [Paper.integral_parisiMix f.continuous a b θ hθ]
  apply hlim.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (Paper.integral_parisiMix f.continuous a b x hx).symm

private theorem cdf_parisiMix (a b : Paper.ParisiMeasure) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (s : ℝ) : Paper.parisiCDF (Paper.parisiMix a b t) s =
      (1 - t) * Paper.parisiCDF a s + t * Paper.parisiCDF b s := by
  simp only [Paper.parisiCDF]
  rw [Paper.parisiMix_measure a b t ht, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 ht.2),
    ENNReal.toReal_ofReal ht.1]

private theorem mix_eq {μ ν : Paper.ParisiMeasure} {n : ℕ} {mix : ℝ → Paper.ParisiMeasure}
    (hmix : IsScalarGridMixture μ ν n mix) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mix t = Paper.parisiMix (Paper.parisiGridMeasure ν n) (Paper.parisiGridMeasure μ n) t := by
  apply FRSB.eq_of_parisiCDF_ae_eq
  refine Eventually.of_forall fun s => ?_
  rw [hmix.2.2 t ht s, cdf_parisiMix _ _ ht]
  ring

private theorem tendsto_mix {μ ν : Paper.ParisiMeasure} {n : ℕ} {mix : ℝ → Paper.ParisiMeasure}
    (hmix : IsScalarGridMixture μ ν n mix) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto mix (𝓝 θ) (𝓝 (mix θ)) := by
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 θ := Icc_mem_nhds hθ.1 hθ.2
  have hc := ((continuousOn_mix (Paper.parisiGridMeasure ν n)
    (Paper.parisiGridMeasure μ n)) θ (Ioo_subset_Icc_self hθ)).continuousAt hnhds
  rw [mix_eq hmix (Ioo_subset_Icc_self hθ)]
  apply hc.tendsto.congr'
  filter_upwards [hnhds] with t ht
  exact (mix_eq hmix ht).symm

private theorem cdfDistance_mix_le {μ ν : Paper.ParisiMeasure} {n : ℕ}
    {mix : ℝ → Paper.ParisiMeasure} (hmix : IsScalarGridMixture μ ν n mix)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    Paper.parisiCDFDistance (mix t) (mix s) ≤ |t - s| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := |t - s|)
    (f := fun r => |Paper.parisiCDF (mix t) r - Paper.parisiCDF (mix s) r|) (fun r _ => by
      rw [hmix.2.2 t ht r, hmix.2.2 s hs r, Real.norm_eq_abs, abs_abs]
      have : Paper.parisiCDF (Paper.parisiGridMeasure ν n) r +
          t * (Paper.parisiCDF (Paper.parisiGridMeasure μ n) r -
            Paper.parisiCDF (Paper.parisiGridMeasure ν n) r) -
          (Paper.parisiCDF (Paper.parisiGridMeasure ν n) r +
          s * (Paper.parisiCDF (Paper.parisiGridMeasure μ n) r -
            Paper.parisiCDF (Paper.parisiGridMeasure ν n) r)) =
          (t - s) * (Paper.parisiCDF (Paper.parisiGridMeasure μ n) r -
            Paper.parisiCDF (Paper.parisiGridMeasure ν n) r) := by ring
      rw [this, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (cdf_sub_abs_le _ _ r))
  simp only [sub_zero, abs_one, mul_one] at h
  exact (le_abs_self _).trans (by simpa [Paper.parisiCDFDistance, Real.norm_eq_abs] using h)

private theorem jet_abs_le (β : ℝ) (μ : Paper.ParisiMeasure) (j : ℕ) (s x : ℝ) :
    |FRSB.parisiSpatialJet β μ (j + 1) s x| ≤ FRSB.uniformSpatialConstant β j := by
  rw [← Real.norm_eq_abs]
  exact (FRSB.norm_parisiSpatialJet_succ_le β μ j s x).trans
    (FRSB.norm_spatialDerivativeBCF_le_uniform β μ j)

private theorem jet3_sub_le (β : ℝ) (μ ν : Paper.ParisiMeasure) (s y : ℝ) :
    ‖FRSB.parisiSpatialJet β μ 3 s y - FRSB.parisiSpatialJet β ν 3 s y‖ ≤
      ‖Paper.bcfSpatialDerivative (Paper.parisiGradientBCF β μ) 2 -
        Paper.bcfSpatialDerivative (Paper.parisiGradientBCF β ν) 2‖ :=
  Paper.norm_parisiSlabExtend_sub_le _ _ _ _

private theorem jet1_proj (β : ℝ) (μ : Paper.ParisiMeasure) (s x : ℝ) :
    Paper.parisiGradient β μ (s, x) =
      FRSB.parisiSpatialJet β μ 1 (projIcc (0 : ℝ) 1 zero_le_one s) x := by
  rw [← FRSB.parisiSpatialJet_one]
  show Paper.parisiSlabExtend _ _ _ = Paper.parisiSlabExtend _ _ _
  simp [Paper.parisiSlabExtend]

private theorem hasDerivAt_jet1 (β : ℝ) (μ : Paper.ParisiMeasure) (r y : ℝ) :
    HasDerivAt (fun y => FRSB.parisiSpatialJet β μ 1 r y)
      (FRSB.parisiSpatialJet β μ 2 r y) y :=
  FRSB.hasDerivAt_parisiSpatialJet_succ β μ 0 r y

private theorem hasDerivAt_jet2 (β : ℝ) (μ : Paper.ParisiMeasure) (r y : ℝ) :
    HasDerivAt (fun y => FRSB.parisiSpatialJet β μ 2 r y)
      (FRSB.parisiSpatialJet β μ 3 r y) y :=
  FRSB.hasDerivAt_parisiSpatialJet_succ β μ 1 r y

private theorem hasDerivAt_jet1_sq (β : ℝ) (μ : Paper.ParisiMeasure) (r y : ℝ) :
    HasDerivAt (fun y => FRSB.parisiSpatialJet β μ 1 r y ^ 2)
      (2 * FRSB.parisiSpatialJet β μ 1 r y * FRSB.parisiSpatialJet β μ 2 r y) y := by
  have h := (hasDerivAt_jet1 β μ r y).mul (hasDerivAt_jet1 β μ r y)
  convert h using 1
  · funext z; simp only [Pi.mul_apply]; ring
  · ring

private theorem iter1_eq (β : ℝ) (μ : Paper.ParisiMeasure) (r x : ℝ) :
    iteratedDeriv 1 (fun y => FRSB.parisiSpatialJet β μ 1 r y ^ 2) x =
      2 * FRSB.parisiSpatialJet β μ 1 r x * FRSB.parisiSpatialJet β μ 2 r x := by
  rw [iteratedDeriv_one]
  exact (hasDerivAt_jet1_sq β μ r x).deriv

private theorem iter2_eq (β : ℝ) (μ : Paper.ParisiMeasure) (r x : ℝ) :
    iteratedDeriv 2 (fun y => FRSB.parisiSpatialJet β μ 1 r y ^ 2) x =
      2 * FRSB.parisiSpatialJet β μ 2 r x ^ 2 +
        2 * FRSB.parisiSpatialJet β μ 1 r x * FRSB.parisiSpatialJet β μ 3 r x := by
  have hd : deriv (fun y => FRSB.parisiSpatialJet β μ 1 r y ^ 2) =
      fun y => 2 * FRSB.parisiSpatialJet β μ 1 r y * FRSB.parisiSpatialJet β μ 2 r y :=
    funext fun y => (hasDerivAt_jet1_sq β μ r y).deriv
  have hi : iteratedDeriv 2 (fun y => FRSB.parisiSpatialJet β μ 1 r y ^ 2) =
      deriv (iteratedDeriv 1 (fun y => FRSB.parisiSpatialJet β μ 1 r y ^ 2)) :=
    iteratedDeriv_succ
  rw [hi, iteratedDeriv_one, hd]
  have h : HasDerivAt
      (fun y => 2 * FRSB.parisiSpatialJet β μ 1 r y * FRSB.parisiSpatialJet β μ 2 r y)
      (2 * FRSB.parisiSpatialJet β μ 2 r x * FRSB.parisiSpatialJet β μ 2 r x +
        2 * FRSB.parisiSpatialJet β μ 1 r x * FRSB.parisiSpatialJet β μ 3 r x) x :=
    ((hasDerivAt_jet1 β μ r x).const_mul 2).mul (hasDerivAt_jet2 β μ r x)
  rw [h.deriv]
  ring

private theorem iter_abs_le (β : ℝ) (μ : Paper.ParisiMeasure) (r x : ℝ) (j : ℕ)
    (hj : j = 1 ∨ j = 2) :
    |iteratedDeriv j (fun y => FRSB.parisiSpatialJet β μ 1 r y ^ 2) x| ≤
      2 * FRSB.uniformSpatialConstant β 0 * FRSB.uniformSpatialConstant β 1 +
        2 * FRSB.uniformSpatialConstant β 1 ^ 2 +
        2 * FRSB.uniformSpatialConstant β 0 * FRSB.uniformSpatialConstant β 2 := by
  have h1 := jet_abs_le β μ 0 r x
  have h2 := jet_abs_le β μ 1 r x
  have h3 := jet_abs_le β μ 2 r x
  have p0 := FRSB.uniformSpatialConstant_pos β 0
  have p1 := FRSB.uniformSpatialConstant_pos β 1
  have p2 := FRSB.uniformSpatialConstant_pos β 2
  simp only [zero_add] at h1
  change |FRSB.parisiSpatialJet β μ 2 r x| ≤ _ at h2
  change |FRSB.parisiSpatialJet β μ 3 r x| ≤ _ at h3
  rcases hj with rfl | rfl
  · rw [iter1_eq, abs_mul, abs_mul, abs_two]
    have := mul_le_mul h1 h2 (abs_nonneg _) p0.le
    nlinarith [mul_pos p1 p1, mul_pos p0 p2]
  · rw [iter2_eq]
    have e1 := mul_le_mul h2 h2 (abs_nonneg _) p1.le
    have e2 := mul_le_mul h1 h3 (abs_nonneg _) p0.le
    calc _ ≤ |2 * FRSB.parisiSpatialJet β μ 2 r x ^ 2| +
          |2 * FRSB.parisiSpatialJet β μ 1 r x * FRSB.parisiSpatialJet β μ 3 r x| :=
          abs_add_le _ _
      _ = 2 * (|FRSB.parisiSpatialJet β μ 2 r x| * |FRSB.parisiSpatialJet β μ 2 r x|) +
          2 * (|FRSB.parisiSpatialJet β μ 1 r x| * |FRSB.parisiSpatialJet β μ 3 r x|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_two, abs_pow, sq]; ring
      _ ≤ _ := by nlinarith [mul_pos p0 p1]

private theorem aesm_of_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℝ → Ω → ℝ} {F' : Ω → ℝ} {θ : ℝ} (hF : ∀ t, AEStronglyMeasurable (F t) P)
    (hd : ∀ ω, HasDerivAt (fun t => F t ω) (F' ω) θ) : AEStronglyMeasurable F' P := by
  let s : ℕ → ℝ := fun k => θ + 1 / ((k : ℝ) + 1)
  have hs : Tendsto s atTop (𝓝[≠] θ) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add θ
      simpa [s] using this
    · refine Eventually.of_forall fun k => ?_
      simp only [s, mem_compl_iff, mem_singleton_iff, add_eq_left]
      positivity
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k ω => slope (fun t => F t ω) θ (s k))
  · intro k
    simp only [slope_def_field]
    have h1 : AEStronglyMeasurable (fun ω => F (s k) ω - F θ ω) P := (hF (s k)).sub (hF θ)
    exact ((MeasureTheory.AEStronglyMeasurable.aemeasurable h1).div_const _).aestronglyMeasurable
  · exact ae_of_all _ fun ω => ((hd ω).tendsto_slope).comp hs

private theorem chain_rule (β : ℝ) (mix : ℝ → Paper.ParisiMeasure) (q θ w u Kx : ℝ)
    (X : ℝ → ℝ) (hKx : 0 ≤ Kx) (hmixt : Tendsto mix (𝓝 θ) (𝓝 (mix θ)))
    (hXd : HasDerivAt X u θ) (hXl : ∀ᶠ t in 𝓝 θ, |X t - X θ| ≤ Kx * |t - θ|)
    (ha : HasDerivAt (fun t => FRSB.parisiSpatialJet β (mix t) 2 q (X θ)) w θ) :
    HasDerivAt (fun t => FRSB.parisiSpatialJet β (mix t) 2 q (X t))
      (w + FRSB.parisiSpatialJet β (mix θ) 3 q (X θ) * u) θ := by
  have hb : HasDerivAt (fun t => FRSB.parisiSpatialJet β (mix θ) 2 q (X t))
      (FRSB.parisiSpatialJet β (mix θ) 3 q (X θ) * u) θ := by
    have := (hasDerivAt_jet2 β (mix θ) q (X θ)).comp θ hXd
    exact this
  have hc : HasDerivAt (fun t =>
      FRSB.parisiSpatialJet β (mix t) 2 q (X t) - FRSB.parisiSpatialJet β (mix t) 2 q (X θ) -
      FRSB.parisiSpatialJet β (mix θ) 2 q (X t) + FRSB.parisiSpatialJet β (mix θ) 2 q (X θ))
      0 θ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hK1 : 0 < Kx + 1 := by linarith
    have hδ : 0 < ε / (Kx + 1) := div_pos hε hK1
    have htend := FRSB.tendsto_spatialDerivativeBCF_of_weak β 2 (mix θ) mix hmixt
    have hev := (Metric.tendsto_nhds.1 htend) _ hδ
    filter_upwards [hev, hXl] with t ht hX
    rw [dist_eq_norm] at ht
    have hmvt := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => FRSB.parisiSpatialJet β (mix t) 2 q y -
        FRSB.parisiSpatialJet β (mix θ) 2 q y)
      (f' := fun y => FRSB.parisiSpatialJet β (mix t) 3 q y -
        FRSB.parisiSpatialJet β (mix θ) 3 q y)
      (fun y _ => ((hasDerivAt_jet2 β (mix t) q y).sub
        (hasDerivAt_jet2 β (mix θ) q y)).hasDerivWithinAt)
      (fun y _ => (jet3_sub_le β (mix t) (mix θ) q y).trans ht.le)
      (mem_univ (X θ)) (mem_univ (X t))
    have hKε : ε / (Kx + 1) * Kx ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
      nlinarith
    calc _ = ‖(FRSB.parisiSpatialJet β (mix t) 2 q (X t) -
          FRSB.parisiSpatialJet β (mix θ) 2 q (X t)) -
          (FRSB.parisiSpatialJet β (mix t) 2 q (X θ) -
          FRSB.parisiSpatialJet β (mix θ) 2 q (X θ))‖ := by
          congr 1; simp only [smul_zero]; ring
      _ ≤ ε / (Kx + 1) * ‖X t - X θ‖ := hmvt
      _ ≤ ε / (Kx + 1) * (Kx * |t - θ|) := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hX hδ.le
      _ ≤ ε * ‖t - θ‖ := by
          rw [Real.norm_eq_abs, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hKε (abs_nonneg _)
  have hsum := ((hc.add ha).add hb).sub_const (FRSB.parisiSpatialJet β (mix θ) 2 q (X θ))
  convert hsum using 1
  · funext t
    simp only [Pi.add_apply]
    ring
  · ring

set_option maxHeartbeats 1000000 in
private theorem core (β : ℝ) (hβ : 1 < β) (C1 C2 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (μ ν : Paper.ParisiMeasure) (n : ℕ) (mix : ℝ → Paper.ParisiMeasure)
    (v : ℝ → ℕ → ℝ → ℝ → ℝ) (hmix : IsScalarGridMixture μ ν n mix)
    (hv : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, ∀ (x : ℝ) (j : ℕ), j ≤ 2 →
      HasDerivWithinAt (fun t => FRSB.parisiSpatialJet β (mix t) j q x)
        (v θ j q x) (Icc 0 1) θ ∧
      |v θ j q x - β ^ 2 / 2 * scalarCDFPrimitive (Paper.parisiGridMeasure μ n)
          (Paper.parisiGridMeasure ν n) q *
          iteratedDeriv j (fun y => (FRSB.parisiSpatialJet β (mix θ) 1 q y) ^ 2) x| ≤
        C1 * ∫ t in q..1, |scalarCDFPrimitive (Paper.parisiGridMeasure μ n)
          (Paper.parisiGridMeasure ν n) t|)
    (hfl : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ∃ U : Paper.BrownianSample → ℝ,
        (∀ ω, HasDerivWithinAt (fun t => FRSB.optimalStateReal β (mix t) ω q)
          (U ω) (Icc 0 1) θ) ∧
        MemLp (fun ω => U ω + β ^ 2 * scalarCDFPrimitive (Paper.parisiGridMeasure μ n)
          (Paper.parisiGridMeasure ν n) q * FRSB.M β (mix θ) q ω) 2
          Paper.canonicalBrownianMeasure ∧
        (∫ ω, (U ω + β ^ 2 * scalarCDFPrimitive (Paper.parisiGridMeasure μ n)
          (Paper.parisiGridMeasure ν n) q * FRSB.M β (mix θ) q ω) ^ 2
            ∂Paper.canonicalBrownianMeasure) ≤
          C2 * scalarCDFPrimitiveL2 (Paper.parisiGridMeasure μ n)
            (Paper.parisiGridMeasure ν n) ^ 2)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    ∃ A ∈ Icc (0 : ℝ) (2 * β ^ 4),
      |HexagonPaper.scalarVarianceK (β ^ 2) (Paper.parisiGridMeasure μ n) q -
          HexagonPaper.scalarVarianceK (β ^ 2) (Paper.parisiGridMeasure ν n) q -
          A * scalarCDFPrimitive (Paper.parisiGridMeasure μ n)
            (Paper.parisiGridMeasure ν n) q| ≤
        (β ^ 2 * (2 * C1 + 2 * FRSB.uniformSpatialConstant β 2 * Real.sqrt C2)) *
          scalarCDFPrimitiveL2 (Paper.parisiGridMeasure μ n) (Paper.parisiGridMeasure ν n) := by
  have hβpos : 0 < β := by linarith
  have hβ0 : β ≠ 0 := hβpos.ne'
  set μn := Paper.parisiGridMeasure μ n with hμn
  set νn := Paper.parisiGridMeasure ν n with hνn
  set P := scalarCDFPrimitive μn νn with hP
  set L := scalarCDFPrimitiveL2 μn νn with hL
  set U0 := FRSB.uniformSpatialConstant β 0 with hU0
  set U1 := FRSB.uniformSpatialConstant β 1 with hU1
  set U2 := FRSB.uniformSpatialConstant β 2 with hU2
  have p0 : 0 < U0 := FRSB.uniformSpatialConstant_pos β 0
  have p1 : 0 < U1 := FRSB.uniformSpatialConstant_pos β 1
  have p2 : 0 < U2 := FRSB.uniformSpatialConstant_pos β 2
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  set B := 2 * U0 * U1 + 2 * U1 ^ 2 + 2 * U0 * U2 with hB
  have hBpos : 0 ≤ B := by positivity
  set Lv := β ^ 2 / 2 * B + C1 with hLv
  have hLvpos : 0 ≤ Lv := by positivity

  have hvb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, ∀ j : ℕ, (j = 1 ∨ j = 2) →
      |v τ j r x| ≤ Lv := by
    intro τ hτ r hr x j hj
    have h := (hv τ hτ r hr x j (by omega)).2
    have hPr := primitive_abs_le μn νn hr
    have hI := tail_abs_le_one μn νn hr
    have hit := iter_abs_le β (mix τ) r x j hj
    have hw : |β ^ 2 / 2 * P r *
        iteratedDeriv j (fun y => (FRSB.parisiSpatialJet β (mix τ) 1 r y) ^ 2) x| ≤
        β ^ 2 / 2 * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β ^ 2 / 2)]
      have := mul_le_mul hPr hit (abs_nonneg _) zero_le_one
      nlinarith [abs_nonneg (P r), sq_nonneg β]
    have h3 := abs_sub_abs_le_abs_sub (v τ j r x) (β ^ 2 / 2 * P r *
        iteratedDeriv j (fun y => (FRSB.parisiSpatialJet β (mix τ) 1 r y) ^ 2) x)
    have h4 : C1 * (∫ t in r..1, |P t|) ≤ C1 := mul_le_of_le_one_right hC1.le hI
    linarith

  have hjl : ∀ j : ℕ, (j = 1 ∨ j = 2) → ∀ r ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      |FRSB.parisiSpatialJet β (mix t) j r x - FRSB.parisiSpatialJet β (mix s) j r x| ≤
        Lv * |t - s| := by
    intro j hj r hr x t ht s hs
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => FRSB.parisiSpatialJet β (mix τ) j r x) (f' := fun τ => v τ j r x)
      (fun τ hτ => (hv τ hτ r hr x j (by omega)).1)
      (fun τ hτ => by rw [Real.norm_eq_abs]; exact hvb τ hτ r hr x j hj) hs ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h

  set Kx := β ^ 2 * Real.exp (β ^ 2) * (Lv + 1) with hKx
  have hKx0 : 0 ≤ Kx := by positivity
  have hXl : ∀ ω, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      |FRSB.optimalStateReal β (mix t) ω q - FRSB.optimalStateReal β (mix s) ω q| ≤
        Kx * |t - s| := by
    intro ω t ht s hs
    have hgrad : ∀ r x, ‖Paper.parisiGradient β (mix t) (r, x) -
        Paper.parisiGradient β (mix s) (r, x)‖ ≤ Lv * |t - s| := by
      intro r x
      rw [jet1_proj, jet1_proj, Real.norm_eq_abs]
      exact hjl 1 (Or.inl rfl) _ (projIcc (0 : ℝ) 1 zero_le_one r).2 x t ht s hs
    have h := FRSB.optimalState_L1_dist_le β (mix t) (mix s) (Lv * |t - s|)
      (by positivity) hgrad ω hq
    have hd := cdfDistance_mix_le hmix ht hs
    rw [Real.norm_eq_abs] at h
    calc _ ≤ _ := h
      _ ≤ β ^ 2 * Real.exp (β ^ 2) * (Lv * |t - s| + |t - s|) := by gcongr
      _ = Kx * |t - s| := by rw [hKx]; ring

  have hCl : ∀ ω, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      |FRSB.C β (mix t) q ω - FRSB.C β (mix s) q ω| ≤ (U2 * Kx + Lv) * |t - s| := by
    intro ω t ht s hs
    have e1 : |FRSB.parisiSpatialJet β (mix t) 2 q (FRSB.optimalStateReal β (mix t) ω q) -
        FRSB.parisiSpatialJet β (mix t) 2 q (FRSB.optimalStateReal β (mix s) ω q)| ≤
        U2 * |FRSB.optimalStateReal β (mix t) ω q - FRSB.optimalStateReal β (mix s) ω q| := by
      have := FRSB.norm_parisiSpatialJet_sub_le β (mix t) 1 q
        (FRSB.optimalStateReal β (mix s) ω q) (FRSB.optimalStateReal β (mix t) ω q)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
      exact this
    have e2 := hjl 2 (Or.inr rfl) q hq (FRSB.optimalStateReal β (mix s) ω q) t ht s hs
    have e3 := hXl ω t ht s hs
    change |FRSB.parisiSpatialJet β (mix t) 2 q (FRSB.optimalStateReal β (mix t) ω q) -
      FRSB.parisiSpatialJet β (mix s) 2 q (FRSB.optimalStateReal β (mix s) ω q)| ≤ _
    calc _ ≤ |FRSB.parisiSpatialJet β (mix t) 2 q (FRSB.optimalStateReal β (mix t) ω q) -
          FRSB.parisiSpatialJet β (mix t) 2 q (FRSB.optimalStateReal β (mix s) ω q)| +
        |FRSB.parisiSpatialJet β (mix t) 2 q (FRSB.optimalStateReal β (mix s) ω q) -
          FRSB.parisiSpatialJet β (mix s) 2 q (FRSB.optimalStateReal β (mix s) ω q)| :=
          abs_sub_le _ _ _
      _ ≤ U2 * (Kx * |t - s|) + Lv * |t - s| :=
          add_le_add (e1.trans (mul_le_mul_of_nonneg_left e3 p2.le)) e2
      _ = (U2 * Kx + Lv) * |t - s| := by ring
  set Kf := 2 * (U2 * Kx + Lv) with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  have hFl : ∀ ω, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      |FRSB.C β (mix t) q ω ^ 2 - FRSB.C β (mix s) q ω ^ 2| ≤ Kf * |t - s| := by
    intro ω t ht s hs
    have ha := FRSB.norm_C_le_one β (mix t) q ω
    have hb := FRSB.norm_C_le_one β (mix s) q ω
    rw [Real.norm_eq_abs] at ha hb
    have hab : |FRSB.C β (mix t) q ω + FRSB.C β (mix s) q ω| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith)
    rw [show FRSB.C β (mix t) q ω ^ 2 - FRSB.C β (mix s) q ω ^ 2 =
      (FRSB.C β (mix t) q ω + FRSB.C β (mix s) q ω) *
        (FRSB.C β (mix t) q ω - FRSB.C β (mix s) q ω) by ring, abs_mul]
    calc _ ≤ 2 * ((U2 * Kx + Lv) * |t - s|) :=
          mul_le_mul hab (hCl ω t ht s hs) (abs_nonneg _) zero_le_two
      _ = Kf * |t - s| := by rw [hKf]; ring

  set g : ℝ → ℝ := fun t =>
    ∫ ω, FRSB.C β (mix t) q ω ^ 2 ∂Paper.canonicalBrownianMeasure with hg
  have hmeasF : ∀ t, AEStronglyMeasurable (fun ω => FRSB.C β (mix t) q ω ^ 2)
      Paper.canonicalBrownianMeasure :=
    fun t => ((FRSB.measurable_C β hβ0 (mix t) hq).pow_const 2).aestronglyMeasurable
  have hintF : ∀ t, Integrable (fun ω => FRSB.C β (mix t) q ω ^ 2)
      Paper.canonicalBrownianMeasure := fun t =>
    Integrable.of_bound (hmeasF t) 1 (ae_of_all _ fun ω => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (FRSB.norm_C_le_one β (mix t) q ω))
  have hgc : ContinuousOn g (Icc (0 : ℝ) 1) := by
    have hlip : LipschitzOnWith (Real.toNNReal Kf) g (Icc (0 : ℝ) 1) :=
      LipschitzOnWith.of_dist_le_mul fun t ht s hs => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hKf0, hg]
        dsimp only
        rw [← integral_sub (hintF t) (hintF s), ← Real.norm_eq_abs]
        have := norm_integral_le_of_norm_le_const (μ := Paper.canonicalBrownianMeasure)
          (f := fun ω => FRSB.C β (mix t) q ω ^ 2 - FRSB.C β (mix s) q ω ^ 2)
          (C := Kf * |t - s|)
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hFl ω t ht s hs)
        simpa using this
    exact hlip.continuousOn

  set E0 := 2 * C1 * (∫ t in q..1, |P t|) + 2 * U2 * (Real.sqrt C2 * L) with hE0
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ d c : ℝ, HasDerivAt g d θ ∧ c ∈ Icc (0 : ℝ) 1 ∧
      |d - 2 * β ^ 2 * P q * c| ≤ E0 := by
    intro θ hθ
    have hθI : θ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθ
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 θ := Icc_mem_nhds hθ.1 hθ.2
    obtain ⟨U, hUd, hTm, hT2⟩ := hfl θ hθI q hq
    set F' : Paper.BrownianSample → ℝ := fun ω =>
      2 * FRSB.C β (mix θ) q ω *
        (v θ 2 q (FRSB.optimalStateReal β (mix θ) ω q) +
          FRSB.parisiSpatialJet β (mix θ) 3 q (FRSB.optimalStateReal β (mix θ) ω q) * U ω)
      with hF'
    have hpt : ∀ ω, HasDerivAt (fun t => FRSB.C β (mix t) q ω ^ 2) (F' ω) θ := by
      intro ω
      have hXd : HasDerivAt (fun t => FRSB.optimalStateReal β (mix t) ω q) (U ω) θ :=
        (hUd ω).hasDerivAt hnhds
      have ha : HasDerivAt
          (fun t => FRSB.parisiSpatialJet β (mix t) 2 q (FRSB.optimalStateReal β (mix θ) ω q))
          (v θ 2 q (FRSB.optimalStateReal β (mix θ) ω q)) θ :=
        ((hv θ hθI q hq (FRSB.optimalStateReal β (mix θ) ω q) 2 le_rfl).1).hasDerivAt hnhds
      have hXl' : ∀ᶠ t in 𝓝 θ, |FRSB.optimalStateReal β (mix t) ω q -
          FRSB.optimalStateReal β (mix θ) ω q| ≤ Kx * |t - θ| := by
        filter_upwards [hnhds] with t htI
        exact hXl ω t htI θ hθI
      have hh : HasDerivAt (fun t => FRSB.C β (mix t) q ω)
          (v θ 2 q (FRSB.optimalStateReal β (mix θ) ω q) +
            FRSB.parisiSpatialJet β (mix θ) 3 q (FRSB.optimalStateReal β (mix θ) ω q) * U ω)
          θ :=
        chain_rule β mix q θ _ _ Kx (fun t => FRSB.optimalStateReal β (mix t) ω q) hKx0
          (tendsto_mix hmix hθ) hXd hXl' ha
      have h2 := hh.pow 2
      convert h2 using 1
      simp only [hF', FRSB.C, FRSB.jetProcess]
      push_cast
      ring
    obtain ⟨hF'int, hgd⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
      (F := fun t ω => FRSB.C β (mix t) q ω ^ 2) (F' := F') (x₀ := θ)
      (bound := fun _ => Kf) (s := Ioo (0 : ℝ) 1)
      (Ioo_mem_nhds hθ.1 hθ.2) (Eventually.of_forall hmeasF) (hintF θ)
      (aesm_of_hasDerivAt hmeasF hpt)
      (ae_of_all _ fun ω => LipschitzOnWith.of_dist_le_mul fun t ht s hs => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hKf0]
        exact hFl ω t (Ioo_subset_Icc_self ht) s (Ioo_subset_Icc_self hs))
      (integrable_const _) (ae_of_all _ hpt)

    have hC3int : Integrable (fun ω => FRSB.C β (mix θ) q ω ^ 3)
        Paper.canonicalBrownianMeasure :=
      Integrable.of_bound ((FRSB.measurable_C β hβ0 (mix θ) hq).pow_const 3).aestronglyMeasurable
        1 (ae_of_all _ fun ω => by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (FRSB.norm_C_le_one β (mix θ) q ω))
    have hCnn : ∀ ω, 0 ≤ FRSB.C β (mix θ) q ω := fun ω => by
      rw [FRSB.C_eq_hessian]
      exact (Paper.parisiHessian_pos_all β (mix θ) q _ hq).le
    have hCle : ∀ ω, FRSB.C β (mix θ) q ω ≤ 1 := fun ω =>
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact FRSB.norm_C_le_one β (mix θ) q ω)
    refine ⟨_, ∫ ω, FRSB.C β (mix θ) q ω ^ 3 ∂Paper.canonicalBrownianMeasure, hgd, ⟨?_, ?_⟩, ?_⟩
    · exact integral_nonneg fun ω => pow_nonneg (hCnn ω) 3
    · calc _ ≤ ∫ _ω : Paper.BrownianSample, (1 : ℝ) ∂Paper.canonicalBrownianMeasure :=
            integral_mono hC3int (integrable_const _) fun ω => pow_le_one₀ (hCnn ω) (hCle ω)
        _ = 1 := by simp

    set T : Paper.BrownianSample → ℝ := fun ω =>
      U ω + β ^ 2 * P q * FRSB.M β (mix θ) q ω with hT
    have hTint : Integrable (fun ω => |T ω|) Paper.canonicalBrownianMeasure :=
      (hTm.integrable (by norm_num)).abs
    have hI0 : 0 ≤ ∫ t in q..1, |P t| :=
      intervalIntegral.integral_nonneg hq.2 (fun _ _ => abs_nonneg _)
    have hpw : ∀ ω, |F' ω - 2 * β ^ 2 * P q * FRSB.C β (mix θ) q ω ^ 3| ≤
        2 * C1 * (∫ t in q..1, |P t|) + 2 * U2 * |T ω| := by
      intro ω
      have he := (hv θ hθI q hq (FRSB.optimalStateReal β (mix θ) ω q) 2 le_rfl).2
      rw [iter2_eq] at he
      have hj3 := jet_abs_le β (mix θ) 2 q (FRSB.optimalStateReal β (mix θ) ω q)
      change |FRSB.parisiSpatialJet β (mix θ) 3 q _| ≤ U2 at hj3
      have hc0 := hCnn ω
      have hc1 := hCle ω
      have hid : F' ω - 2 * β ^ 2 * P q * FRSB.C β (mix θ) q ω ^ 3 =
          2 * FRSB.C β (mix θ) q ω *
            (v θ 2 q (FRSB.optimalStateReal β (mix θ) ω q) - β ^ 2 / 2 * P q *
              (2 * FRSB.parisiSpatialJet β (mix θ) 2 q (FRSB.optimalStateReal β (mix θ) ω q) ^ 2 +
                2 * FRSB.parisiSpatialJet β (mix θ) 1 q (FRSB.optimalStateReal β (mix θ) ω q) *
                  FRSB.parisiSpatialJet β (mix θ) 3 q (FRSB.optimalStateReal β (mix θ) ω q))) +
          2 * FRSB.C β (mix θ) q ω *
            FRSB.parisiSpatialJet β (mix θ) 3 q (FRSB.optimalStateReal β (mix θ) ω q) * T ω := by
        simp only [hF', hT, FRSB.C, FRSB.M, FRSB.jetProcess]
        ring
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hc0]
        have := mul_le_mul hc1 he (abs_nonneg _) zero_le_one
        nlinarith
      · rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hc0]
        have := mul_le_mul hc1 hj3 (abs_nonneg _) zero_le_one
        have := mul_le_mul this (le_refl |T ω|) (abs_nonneg _) (by linarith)
        nlinarith [abs_nonneg (T ω)]
    have hTabs : (∫ ω, |T ω| ∂Paper.canonicalBrownianMeasure) ≤ Real.sqrt C2 * L :=
      integral_abs_le_of_sq hTm (by positivity) (by
        rw [mul_pow, Real.sq_sqrt hC2.le]; exact hT2)
    have hdi : Integrable (fun ω => F' ω - 2 * β ^ 2 * P q * FRSB.C β (mix θ) q ω ^ 3)
        Paper.canonicalBrownianMeasure := hF'int.sub (hC3int.const_mul _)
    rw [show (∫ ω, F' ω ∂Paper.canonicalBrownianMeasure) - 2 * β ^ 2 * P q *
        (∫ ω, FRSB.C β (mix θ) q ω ^ 3 ∂Paper.canonicalBrownianMeasure) =
        ∫ ω, (F' ω - 2 * β ^ 2 * P q * FRSB.C β (mix θ) q ω ^ 3)
          ∂Paper.canonicalBrownianMeasure by
      rw [integral_sub hF'int (hC3int.const_mul _), integral_const_mul]]
    calc _ ≤ ∫ ω, |F' ω - 2 * β ^ 2 * P q * FRSB.C β (mix θ) q ω ^ 3|
          ∂Paper.canonicalBrownianMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (2 * C1 * (∫ t in q..1, |P t|) + 2 * U2 * |T ω|)
          ∂Paper.canonicalBrownianMeasure :=
          integral_mono hdi.abs ((integrable_const _).add (hTint.const_mul _)) hpw
      _ = 2 * C1 * (∫ t in q..1, |P t|) +
          2 * U2 * ∫ ω, |T ω| ∂Paper.canonicalBrownianMeasure := by
          rw [integral_add (integrable_const _) (hTint.const_mul _), integral_const,
            integral_const_mul]
          simp
      _ ≤ E0 := by rw [hE0]; gcongr

  have hdiffg : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt g (deriv g θ) θ := fun θ hθ => by
    obtain ⟨d, c, hd, -⟩ := hderiv θ hθ
    exact hd.differentiableAt.hasDerivAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) zero_lt_one hgc hdiffg
  obtain ⟨d, c, hd, hc, hbound⟩ := hderiv ξ hξ
  rw [hd.deriv] at hslope
  have hg10 : g 1 - g 0 = d := by rw [hslope]; ring
  have hK : ∀ t, HexagonPaper.scalarVarianceK (β ^ 2) (mix t) q = β ^ 2 * g t := by
    intro t
    simp only [HexagonPaper.scalarVarianceK, FRSB.curvatureMoment2, Real.sqrt_sq hβpos.le, hg]
  have hK1 : HexagonPaper.scalarVarianceK (β ^ 2) μn q = β ^ 2 * g 1 := by
    rw [← hK 1, hmix.2.1]
  have hK0 : HexagonPaper.scalarVarianceK (β ^ 2) νn q = β ^ 2 * g 0 := by
    rw [← hK 0, hmix.1]
  have hIL := tail_abs_le_L2 μn νn hq
  refine ⟨2 * β ^ 4 * c, ⟨by have := hc.1; positivity, by nlinarith [hc.2, pow_pos hβpos 4]⟩, ?_⟩
  rw [hK1, hK0]
  calc _ = β ^ 2 * |d - 2 * β ^ 2 * P q * c| := by
        rw [show β ^ 2 * g 1 - β ^ 2 * g 0 - 2 * β ^ 4 * c * P q =
          β ^ 2 * (d - 2 * β ^ 2 * P q * c) by rw [← hg10]; ring, abs_mul,
          abs_of_nonneg (by positivity)]
    _ ≤ β ^ 2 * E0 := by gcongr
    _ ≤ _ := by
        rw [hE0]
        have : 2 * C1 * (∫ t in q..1, |P t|) ≤ 2 * C1 * L := by gcongr
        nlinarith [sq_nonneg β, Real.sqrt_nonneg C2]

end SKUpper.PMEGridComparison

open SKUpper.PMEGridComparison in
public theorem SKUpper.positiveMultiplierExcessGridComparison_of_deps : SKUpper.PositiveMultiplierExcessGridMixtureDerivativeStatement → SKUpper.PositiveMultiplierExcessCompensatedFlowStabilityStatement → SKUpper.ScalarJetsNativeStatement → SKUpper.ScalarRightNativeStatement → SKUpper.PositiveMultiplierExcessGridComparisonStatement := by
  intro hmixd hflow _ _ β hβ
  obtain ⟨C1, hC1, hv1⟩ := hmixd β hβ
  obtain ⟨C2, hC2, hfl⟩ := hflow β hβ
  have hU2 := FRSB.uniformSpatialConstant_pos β 2
  refine ⟨β ^ 2 * (2 * C1 + 2 * FRSB.uniformSpatialConstant β 2 * Real.sqrt C2) + 1,
    by positivity, ?_⟩
  intro μ ν n q
  obtain ⟨mix, v, hmix, hv⟩ := hv1 μ ν n
  obtain ⟨A, hA, hbound⟩ := core β hβ C1 C2 hC1 hC2 μ ν n mix v hmix
    (fun θ hθ r hr x j hj => hv θ hθ r hr x j hj)
    (fun θ hθ r hr => hfl μ ν n mix hmix θ hθ r hr) q q.2
  refine ⟨A, hA, hbound.trans ?_⟩
  have hL0 : 0 ≤ SKUpper.scalarCDFPrimitiveL2 (Paper.parisiGridMeasure μ n)
      (Paper.parisiGridMeasure ν n) := Real.sqrt_nonneg _
  nlinarith
