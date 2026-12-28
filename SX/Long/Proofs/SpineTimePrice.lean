module
public import SX.Long.Statements.SpineFresh

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper
open scoped ENNReal

private lemma half_le_of_double {α : Type*} [MeasurableSpace α] {m η ν : Measure α}
    (h : m ≤ (2 : ℝ≥0∞) • η) (hν : η ≤ ν) : (2⁻¹ : ℝ≥0∞) • m ≤ ν := by
  rw [Measure.le_iff'] at h hν ⊢
  intro s
  have h1 := h s
  have h2 := hν s
  rw [Measure.smul_apply, smul_eq_mul] at h1
  rw [Measure.smul_apply, smul_eq_mul]
  calc (2⁻¹ : ℝ≥0∞) * m s ≤ 2⁻¹ * (2 * η s) := by gcongr
    _ = η s := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ ν s := h2

private lemma half_le_of_le {α : Type*} [MeasurableSpace α] {m η ν : Measure α}
    (h : m ≤ η) (hν : η ≤ ν) : (2⁻¹ : ℝ≥0∞) • m ≤ ν := by
  rw [Measure.le_iff'] at h hν ⊢
  intro s
  rw [Measure.smul_apply, smul_eq_mul]
  calc (2⁻¹ : ℝ≥0∞) * m s ≤ 1 * m s := by
        gcongr
        exact ENNReal.inv_le_one.2 one_le_two
    _ = m s := one_mul _
    _ ≤ η s := h s
    _ ≤ ν s := hν s

private lemma ae_back {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop}
    (h : ∀ᵐ x ∂((2⁻¹ : ℝ≥0∞) • μ), p x) : ∀ᵐ x ∂μ, p x := by
  have e : (2 : ℝ≥0∞) • ((2⁻¹ : ℝ≥0∞) • μ) = μ := by
    rw [smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]
  rw [← e]
  exact Measure.ae_smul_measure h 2

private lemma half_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → ℝ) (B : ℝ) (h : ∫ z, F z ∂((2⁻¹ : ℝ≥0∞) • μ) ≤ B) :
    ∫ z, F z ∂μ ≤ 2 * B := by
  rw [integral_smul_measure, smul_eq_mul] at h
  have e : (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ := by simp
  rw [e] at h
  linarith

private lemma final_bound (X a M t : ℝ) (ha : 0 ≤ a) (hM : 0 < M)
    (hkey : 10 * X ≤ t) : 2 * (X * (5 * a) / M) ≤ t * a / M := by
  have e : 2 * (X * (5 * a) / M) = (10 * X) * a / M := by ring
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkey ha) hM.le

private lemma one_le_logSize (N : ℕ) : (1 : ℝ) ≤ logSize N := by
  unfold logSize
  have h0 : 0 ≤ Real.log (2 + (N : ℝ)) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith)
  linarith

public theorem SpineTimePrice : SKSharp.Long.Spine.TimePriceStatement := by
  unfold SKSharp.Long.Spine.TimePriceStatement
  intro hFresh hLip
  unfold SKSharp.Long.Across
  intro β hβ K R hR
  obtain ⟨C₀, k₀, hC₀, hev⟩ := hFresh β hβ K R hR
  refine ⟨max 1 (10 * C₀), max k₀ 0, le_max_left _ _, le_max_right _ _, ?_⟩
  filter_upwards [hev] with n hn
  intro d hdβ hdK hdR hdN t ht hD
  subst hdN
  subst hdβ
  have hKd : d.K = K := eq_of_heq hdK
  subst hKd
  subst hdR
  unfold SKSharp.Long.Spine.TimePrice
  have hfreeFin : IsFiniteMeasure (freeMeasure d.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite d.D.profile.val d.D.s

  obtain ⟨hH0, hHB, -, hMpos, -, -⟩ := hD.pos
  have hamp : ∀ c : Bool, 0 ≤ SKSharp.Long.Spine.amplitude d c := by
    intro c
    unfold SKSharp.Long.Spine.amplitude
    split_ifs
    · linarith
    · norm_num
  have hkey : 10 * (C₀ * logSize d.D.N ^ k₀) ≤ t := by
    have hl := one_le_logSize d.D.N
    have hpow : logSize d.D.N ^ k₀ ≤ logSize d.D.N ^ (max k₀ 0) :=
      Real.rpow_le_rpow_of_exponent_le hl (le_max_left _ _)
    have hp0 : 0 ≤ logSize d.D.N ^ (max k₀ 0) := Real.rpow_nonneg (by linarith) _
    have hC : 10 * C₀ ≤ max 1 (10 * C₀) := le_max_right _ _
    calc 10 * (C₀ * logSize d.D.N ^ k₀) = (10 * C₀) * logSize d.D.N ^ k₀ := by ring
      _ ≤ (10 * C₀) * logSize d.D.N ^ (max k₀ 0) :=
          mul_le_mul_of_nonneg_left hpow (by linarith)
      _ ≤ max 1 (10 * C₀) * logSize d.D.N ^ (max k₀ 0) :=
          mul_le_mul_of_nonneg_right hC hp0
      _ ≤ t := ht

  obtain ⟨S, Qp, W, Cv, j0, hsrc, -⟩ := d.geo.generation
  have hF := hn d.D rfl d.hDB d.i ⟨d.η, S, Qp, W, hsrc⟩ d.geo.time.1 d.geo.time.2.1
    d.geo.time.2.2 d.geo.floor_eq d.geo.clock d.geo.mass d.geo.scales.1 d.geo.scales.2.1
    d.geo.scales.2.2 d.geo.comparison.1 d.geo.comparison.2
  intro s b w hw
  dsimp only
  obtain ⟨hfinμ, -, hm2, hfst, hsnd, hgood⟩ := hD.bounds s
  obtain ⟨hLm, hLf0, hLlip⟩ := hLip d hD b
  have hfin : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • SKSharp.Long.Spine.law d s) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by norm_num)) (measure_lt_top _ _)
  have hreal : ((2⁻¹ : ℝ≥0∞) • SKSharp.Long.Spine.law d s).real univ
      = (SKSharp.Long.Spine.law d s).real univ / 2 := by
    rw [measureReal_def, measureReal_def, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have h1 : ((2⁻¹ : ℝ≥0∞) • SKSharp.Long.Spine.law d s).real univ ≤ d.v := by
    rw [hreal]
    linarith
  have h2 : ((2⁻¹ : ℝ≥0∞) • SKSharp.Long.Spine.law d s).map Prod.fst
      ≤ (freeMeasure d.D).restrict (cdfBand d.D d.i) := by
    rw [Measure.map_smul _ measurable_fst.aemeasurable]
    exact half_le_of_double hfst d.geo.band
  have h3 : ((2⁻¹ : ℝ≥0∞) • SKSharp.Long.Spine.law d s).map Prod.snd
      ≤ (freeMeasure d.D).restrict (cdfBand d.D d.i) := by
    rw [Measure.map_smul _ measurable_snd.aemeasurable]
    exact half_le_of_le hsnd d.geo.band
  have hle : ∀ᵐ z ∂(SKSharp.Long.Spine.law d s), z.2 ≤ z.1 :=
    hgood.mono (fun z hz => hz.2.1)
  have h4 : ∀ᵐ z ∂((2⁻¹ : ℝ≥0∞) • SKSharp.Long.Spine.law d s), z.2 ≤ z.1 :=
    Measure.ae_smul_measure hle _
  have hres := hF ((2⁻¹ : ℝ≥0∞) • SKSharp.Long.Spine.law d s) h1 h2 h3 h4
    (5 * SKSharp.Long.Spine.amplitude d b) (SKSharp.Long.Spine.test d b)
    (by linarith [hamp b]) hLm hLf0 hLlip w hw
  obtain ⟨P, hP⟩ := hres.1
  have hsec := hres.2 P hP
  obtain ⟨hPm, hPi, hPa⟩ := id hP
  refine ⟨P, ⟨hPm, ?_, ae_back hPa⟩, ?_⟩
  · have hi := hPi
    rw [Measure.prod_smul_left] at hi
    exact (integrable_smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by norm_num) (by norm_num)).1 hi
  · intro j
    refine ⟨?_, ?_⟩
    · obtain ⟨hHi, -, -⟩ := hsec j Prod.snd Prod.snd measurable_snd measurable_snd
      rw [Measure.prod_smul_left] at hHi
      exact (integrable_smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by norm_num) (by norm_num)).1 hHi
    · intro l u hl hu
      obtain ⟨-, hJ, hbd⟩ := hsec j l u hl hu
      unfold SKSharp.Long.Paid
      refine ⟨?_, ?_⟩
      · exact (integrable_smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by norm_num) (by norm_num)).1 hJ
      · exact le_trans (half_integral_le _ _ _ hbd)
          (final_bound _ _ (clockMass d.D.N d.D.β d.D.ρ) t (hamp b) hMpos hkey)
