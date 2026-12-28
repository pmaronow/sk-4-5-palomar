module
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Statements.II.RestrictedWindows
public import SKUpper.Statements.II.MomentWindowGoals
public import QuantitativeFollowup.FollowupCavityNativeSixStreamingOriginWeightIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

private theorem free_band_real (D : Trial) (x y : Level) (hxy : x ≤ y) :
    (freeMeasure D).real (Ioc x y) = cdf D y - cdf D x := by
  have floor : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  exact QuantitativeFollowup.nativeStreaming_free_real_Ioc D.profile.val D.s floor
    D.profile.property x y hxy

private theorem physical_prob (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)

private theorem chebyshev_real {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (g : α → ℝ) (hg : MemLp g 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {z | t < g z} ≤ (∫ z, g z ^ 2 ∂μ) / t ^ 2 := by
  have hint : Integrable (fun z => g z ^ 2) μ := hg.integrable_sq
  have hnn : 0 ≤ᵐ[μ] fun z => g z ^ 2 := ae_of_all _ fun z => sq_nonneg _
  have hmark : t ^ 2 * μ.real {z | t ^ 2 ≤ g z ^ 2} ≤ ∫ z, g z ^ 2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg hnn hint (t ^ 2)
  have hsub : {z | t < g z} ⊆ {z | t ^ 2 ≤ g z ^ 2} := by
    intro z hz
    have hz' : t < g z := hz
    have hgpos : 0 < g z + t := by linarith
    show t ^ 2 ≤ g z ^ 2
    nlinarith [mul_pos (sub_pos.mpr hz') hgpos]
  have hmono : μ.real {z | t < g z} ≤ μ.real {z | t ^ 2 ≤ g z ^ 2} := measureReal_mono hsub
  have ht2 : 0 < t ^ 2 := by positivity
  rw [le_div_iff₀ ht2]
  have := mul_le_mul_of_nonneg_right hmono ht2.le
  linarith

private theorem window_exists (D : Trial) (a c : Level) (hac : a ≤ c) (r : ℝ) (hr : 0 < r)
    (hm : r ≤ cdf D c - cdf D a) :
    ∃ P : ProbabilityMeasure Level,
      (P : Measure Level) ≤ ENNReal.ofReal (1 / r) • freeMeasure D ∧
      (∀ᵐ w ∂(P : Measure Level), w ∈ Ioc a c ∧ w ∈ freeSupport D) ∧
      (∀ w ∈ (P : Measure Level).support, a ≤ w ∧ w ≤ c) := by
  have : IsFiniteMeasure (freeMeasure D) := by
    unfold freeMeasure
    exact QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hS : MeasurableSet (Ioc a c) := measurableSet_Ioc
  have hfin : freeMeasure D (Ioc a c) ≠ ∞ := measure_ne_top _ _
  have hmass : (freeMeasure D).real (Ioc a c) = cdf D c - cdf D a :=
    free_band_real D a c hac
  have hmpos : 0 < cdf D c - cdf D a := lt_of_lt_of_le hr hm
  have huniv : (freeMeasure D).restrict (Ioc a c) univ =
      ENNReal.ofReal (cdf D c - cdf D a) := by
    rw [Measure.restrict_apply_univ, ← hmass, measureReal_def, ENNReal.ofReal_toReal hfin]
  have hpos : ENNReal.ofReal (cdf D c - cdf D a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hmpos).ne'
  have hprob : IsProbabilityMeasure
      ((ENNReal.ofReal (cdf D c - cdf D a))⁻¹ • (freeMeasure D).restrict (Ioc a c)) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, huniv, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top
  have hcoef : (ENNReal.ofReal (cdf D c - cdf D a))⁻¹ ≤ ENNReal.ofReal (1 / r) := by
    rw [← ENNReal.ofReal_inv_of_pos hmpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div]
    exact inv_anti₀ hr hm
  have hdomη : (freeMeasure D).restrict (Ioc a c) ≤ freeMeasure D :=
    Measure.restrict_le_self
  have hdom : (ENNReal.ofReal (cdf D c - cdf D a))⁻¹ • (freeMeasure D).restrict (Ioc a c) ≤
      ENNReal.ofReal (1 / r) • freeMeasure D := by
    refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' hcoef (Measure.le_iff'.1 hdomη s)
  have hacμ : (ENNReal.ofReal (cdf D c - cdf D a))⁻¹ • (freeMeasure D).restrict (Ioc a c) ≪
      freeMeasure D :=
    (Measure.absolutelyContinuous_of_le hdom).trans Measure.smul_absolutelyContinuous
  have hae : ∀ᵐ w ∂((ENNReal.ofReal (cdf D c - cdf D a))⁻¹ •
      (freeMeasure D).restrict (Ioc a c)), w ∈ Ioc a c :=
    (ae_restrict_mem hS).filter_mono (Measure.ae_smul_measure_le _)
  have hfree : ∀ᵐ w ∂((ENNReal.ofReal (cdf D c - cdf D a))⁻¹ •
      (freeMeasure D).restrict (Ioc a c)), w ∈ freeSupport D :=
    hacμ.ae_le (freeMeasure D).support_mem_ae
  have hIcc : Icc a c ∈ ae ((ENNReal.ofReal (cdf D c - cdf D a))⁻¹ •
      (freeMeasure D).restrict (Ioc a c)) :=
    hae.mono fun w hw => Ioc_subset_Icc_self hw
  refine ⟨⟨_, hprob⟩, hdom, ?_, ?_⟩
  · filter_upwards [hae, hfree] with w h1 h2
    exact ⟨h1, h2⟩
  · intro w hw
    exact Measure.support_subset_of_isClosed isClosed_Icc hIcc hw

public theorem supportedPairWindows_of_deps :
    SupportTraceStatement → FixedOrderedWindowComparisonsStatement →
      ProjectedWindowEnergyStatement → SupportedPairWindowsOfDepsStatement := by
  intro htrace hordered henergy _ _ _ β K hβ hK
  have hKpos : 0 < K := by linarith
  have hK3 : 0 < K ^ 3 := pow_pos hKpos 3
  have hK3' : 0 < 512 * K ^ 3 := mul_pos (by norm_num) hK3
  refine ⟨512 * K ^ 3, 2 ^ 20 * K ^ 4, hK3', mul_pos (by norm_num) (pow_pos hKpos 4), ?_⟩
  intro D Δ _hDβ hcomp q b hb hble1 hthreshold
  unfold MomentComparison at hcomp
  obtain ⟨htrial, hΔN, hcdf⟩ := hcomp
  have hN : 2 ≤ D.N := htrial.1
  have hβD1 : 1 < D.β := htrial.2.1
  have hρ : 0 < D.ρ := htrial.2.2.1
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by exact_mod_cast (by omega : 0 < D.N)
  have hΔpos : 0 < Δ := lt_of_lt_of_le (inv_pos.mpr hNpos) hΔN
  have hβpos : 0 < D.β := by linarith
  have hMpos : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    exact mul_pos hNpos (mul_pos (pow_pos hβpos 2) hρ)
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := q.property.1

  have hne : (512 : ℝ) * K ^ 3 ≠ 0 := hK3'.ne'
  obtain ⟨p, rfl⟩ : ∃ p : ℝ, b = 512 * K ^ 3 * p :=
    ⟨b / (512 * K ^ 3), by field_simp⟩
  have hp0 : 0 < p := by
    by_contra h
    have h' : p ≤ 0 := not_lt.mp h
    nlinarith
  have hqΔ : (q : ℝ) + Δ ≤ p := le_of_mul_le_mul_left hthreshold hK3'
  have hΔp : Δ ≤ p := by linarith
  have hKp0 : 0 ≤ K * p := mul_nonneg hKpos.le hp0.le
  have hKΔp : K * Δ ≤ K * p := mul_le_mul_of_nonneg_left hΔp hKpos.le
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hKK : K ≤ K ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hK2 hKpos.le
    linarith [show K * K ^ 2 = K ^ 3 by ring]
  have hK3p : 0 ≤ K ^ 3 * p := mul_nonneg hK3.le hp0.le
  have hx₀ : (16 * K * p) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) hKpos.le) hp0.le
    · linarith [mul_le_mul_of_nonneg_right hKK hp0.le]
  have hx₁ : (32 * K ^ 3 * p) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) hK3.le) hp0.le
    · linarith
  obtain ⟨q₀, hq₀⟩ : ∃ x : Level, (x : ℝ) = 16 * K * p := ⟨⟨16 * K * p, hx₀⟩, rfl⟩
  obtain ⟨q₁, hq₁⟩ : ∃ x : Level, (x : ℝ) = 32 * K ^ 3 * p := ⟨⟨32 * K ^ 3 * p, hx₁⟩, rfl⟩
  have hq₀₁ : q₀ ≤ q₁ := by
    show (q₀ : ℝ) ≤ (q₁ : ℝ)
    rw [hq₀, hq₁]
    nlinarith [mul_nonneg hKp0 (show (0 : ℝ) ≤ 2 * K ^ 2 - 1 by nlinarith)]
  have hqq₀ : q ≤ q₀ := by
    show (q : ℝ) ≤ (q₀ : ℝ)
    rw [hq₀]
    nlinarith [mul_nonneg hp0.le (show (0 : ℝ) ≤ 16 * K - 1 by linarith)]

  have hKq₀ : K * (q₀ : ℝ) = 16 * K ^ 2 * p := by rw [hq₀]; ring
  have A0 : cdf D (q₀ : ℝ) ≤ 16 * K ^ 2 * p + K * Δ := by
    have h := (hcdf q₀).1
    linarith [hKq₀]
  have B0 : 16 * K * p ≤ K * cdf D (q₀ : ℝ) + K * Δ := by
    have h := (hcdf q₀).2
    linarith [hq₀]
  have B1 : 32 * K ^ 3 * p ≤ K * cdf D (q₁ : ℝ) + K * Δ := by
    have h := (hcdf q₁).2
    linarith [hq₁]
  have hv0 : 8 * p ≤ cdf D (q₀ : ℝ) := by
    have h : K * (8 * p) ≤ K * cdf D (q₀ : ℝ) := by linarith [B0, hKΔp, hKp0]
    exact le_of_mul_le_mul_left h hKpos
  have hc1lo : 32 * K ^ 2 * p - p ≤ cdf D (q₁ : ℝ) := by
    have h : K * (32 * K ^ 2 * p - p) ≤ K * cdf D (q₁ : ℝ) := by
      linarith [B1, hKΔp]
    exact le_of_mul_le_mul_left h hKpos
  have hK8 : 0 ≤ 8 * K ^ 2 - K - 1 := by nlinarith
  have hm : 8 * K ^ 2 * p ≤ cdf D (q₁ : ℝ) - cdf D (q₀ : ℝ) := by
    linarith [hc1lo, A0, hKΔp, mul_nonneg hp0.le hK8]
  have hr : 0 < 8 * K ^ 2 * p := mul_pos (mul_pos (by norm_num) (pow_pos hKpos 2)) hp0
  have hv : (0 : ℝ) < 8 * p := by linarith

  obtain ⟨P, hπdom, hπS, hπsupp⟩ := window_exists D q₀ q₁ hq₀₁ (8 * K ^ 2 * p) hr hm
  have hπv : ∀ᵐ w : Level ∂(P : Measure Level), 8 * p ≤ cdf D (w : ℝ) := by
    filter_upwards [hπS] with w hw
    have h1 : (q₀ : ℝ) ≤ (w : ℝ) := Subtype.coe_le_coe.mpr hw.1.1.le
    have hmono : cdf D (q₀ : ℝ) ≤ cdf D (w : ℝ) := Paper.parisiCDF_monotone D.profile.val h1
    linarith
  obtain ⟨hmem, hscoreEnergy⟩ :=
    henergy D htrial q (P : Measure Level) (8 * p) (8 * K ^ 2 * p) P.property hv hr hπdom hπv

  let δ : ProbabilityMeasure Level := Paper.diracOverlap (q : ℝ) q.property
  have hδsupport : (δ : Measure Level).support = {q} :=
    Paper.support_diracOverlap (q : ℝ) q.property
  have hleft : ∀ w ∈ (δ : Measure Level).support, w ≤ q := by
    intro w hw
    rw [hδsupport, mem_singleton_iff] at hw
    exact hw.le
  have hright : ∀ w ∈ (P : Measure Level).support, q ≤ w :=
    fun w hw => hqq₀.trans (hπsupp w hw).1
  have hcomparison := hordered D hN hβD1 hρ q δ P hleft hright
  have hselfupper : ∀ᵐ z ∂physicalLaw D,
      selfOverlap D q z ≤ windowMean D (P : Measure Level) +
        projectedWindowScore D q (P : Measure Level) z := by
    filter_upwards [hcomparison] with z hz
    have h2 := hz.2
    unfold centeredSelf at h2
    linarith

  have hint : Integrable (expectedSelfOverlap D) (P : Measure Level) := by
    have hCont : Continuous (expectedSelfOverlap D) :=
      QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D)
    apply (integrable_const (1 : ℝ)).mono' hCont.measurable.aestronglyMeasurable
    filter_upwards with w
    have hb01 : 0 ≤ expectedSelfOverlap D w ∧ expectedSelfOverlap D w ≤ 1 :=
      QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) w
    rw [Real.norm_eq_abs, abs_of_nonneg hb01.1]
    exact hb01.2
  have hEae : ∀ᵐ w ∂(P : Measure Level), expectedSelfOverlap D w ≤ 128 * K ^ 3 * p := by
    filter_upwards [hπS] with w hw
    have hp := htrace D htrial w hw.2
    have hwq : (w : ℝ) ≤ 32 * K ^ 3 * p := by
      rw [← hq₁]
      exact Subtype.coe_le_coe.mpr hw.1.2
    linarith [hp.2.2.1]
  have hmeanle : windowMean D (P : Measure Level) ≤ 128 * K ^ 3 * p := by
    unfold windowMean
    calc (∫ w, expectedSelfOverlap D w ∂(P : Measure Level))
        ≤ ∫ _w : Level, 128 * K ^ 3 * p ∂(P : Measure Level) :=
          integral_mono_ae hint (integrable_const _) hEae
      _ = 128 * K ^ 3 * p := by simp

  have htailImp : {z | 512 * K ^ 3 * p < selfOverlap D q z} ≤ᵐ[physicalLaw D]
      {z | 384 * K ^ 3 * p < projectedWindowScore D q (P : Measure Level) z} := by
    filter_upwards [hselfupper] with z hz hzE
    change 512 * K ^ 3 * p < selfOverlap D q z at hzE
    show 384 * K ^ 3 * p < projectedWindowScore D q (P : Measure Level) z
    linarith
  have : IsProbabilityMeasure (physicalLaw D) := physical_prob D
  have htail : (physicalLaw D).real {z | 512 * K ^ 3 * p < selfOverlap D q z} ≤
      (physicalLaw D).real
        {z | 384 * K ^ 3 * p < projectedWindowScore D q (P : Measure Level) z} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae htailImp)
  have ht384 : (0 : ℝ) < 384 * K ^ 3 * p := mul_pos (mul_pos (by norm_num) hK3) hp0
  have hcheb := chebyshev_real (physicalLaw D) (projectedWindowScore D q (P : Measure Level))
    hmem ht384

  have key : 16 / (clockMass D.N D.β D.ρ * (8 * p) * (8 * K ^ 2 * p)) / (384 * K ^ 3 * p) ^ 2 ≤
      2 ^ 20 * K ^ 4 / (clockMass D.N D.β D.ρ * (512 * K ^ 3 * p) ^ 4) := by
    have hA : 0 < clockMass D.N D.β D.ρ * (8 * p) * (8 * K ^ 2 * p) :=
      mul_pos (mul_pos hMpos hv) (mul_pos (mul_pos (by norm_num) (pow_pos hKpos 2)) hp0)
    have hB : 0 < (384 * K ^ 3 * p) ^ 2 := pow_pos ht384 2
    have hD : 0 < clockMass D.N D.β D.ρ * (512 * K ^ 3 * p) ^ 4 :=
      mul_pos hMpos (pow_pos (mul_pos hK3' hp0) 4)
    rw [div_div, div_le_div_iff₀ (mul_pos hA hB) hD]
    have hmon : 0 ≤ clockMass D.N D.β D.ρ * K ^ 12 * p ^ 4 :=
      mul_nonneg (mul_nonneg hMpos.le (pow_nonneg hKpos.le 12)) (by positivity)
    nlinarith [hmon]
  refine le_trans htail (le_trans hcheb ?_)
  exact le_trans (div_le_div_of_nonneg_right hscoreEnergy (sq_nonneg _)) key

end SKUpper
