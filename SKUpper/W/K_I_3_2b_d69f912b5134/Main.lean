module
public import SKUpper.Statements.I.ScalarReferenceComparison
import FRSB.ParisiControlCovariance
import FRSB.GammaEndpoints
import FRSB.GammaPrime
import Paper.ParisiControlFirstVariation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SKUpper.W.K_I_3_2b_d69f912b5134

lemma ind_norm (P : Prop) [Decidable P] : ‖(if P then (1 : ℝ) else 0)‖ ≤ 1 := by
  split_ifs <;> simp

lemma nb_mul {a b B C : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ C) (hB : 0 ≤ B) :
    ‖a * b‖ ≤ B * C := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) hB

lemma swap_bdd (F : ℝ → ℝ → ℝ) (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖F s t‖ ≤ B) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F s t) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F s t := by
  let τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  haveI hτ : IsFiniteMeasure τ := by
    dsimp [τ]
    exact isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have hτprod : τ.prod τ = (volume.prod volume).restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
    dsimp [τ]
    exact Measure.prod_restrict _ _
  have hboundAE : ∀ᵐ z ∂(τ.prod τ), ‖Function.uncurry F z‖ ≤ B := by
    rw [hτprod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    obtain ⟨ht, hr⟩ := hz
    exact hB z.1 ⟨ht.1.le, ht.2⟩ z.2 ⟨hr.1.le, hr.2⟩
  have hFint : Integrable (Function.uncurry F) (τ.prod τ) := by
    apply (integrable_const B).mono' hF.aestronglyMeasurable
    filter_upwards [hboundAE] with z hz
    exact hz
  have hrect : IntegrableOn (Function.uncurry F) (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1)
      (volume.prod volume) := by
    change Integrable (Function.uncurry F)
      ((volume.prod volume).restrict (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1))
    rw [← Measure.prod_restrict]
    simpa only [uIoc_of_le zero_le_one] using hFint
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap (F := F) hrect

lemma integral_ici_indicator (f : ℝ → ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, (if r ≤ t then f t else 0)) = ∫ t in r..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hr.2]
  have h1 : (fun t => if r ≤ t then f t else 0) = Set.indicator (Ici r) f := by
    funext t
    by_cases h : r ≤ t <;> simp [Set.indicator, h]
  rw [h1, MeasureTheory.integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  apply MeasureTheory.setIntegral_congr_set
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null ?_ (measure_singleton r)
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    have hle : x ≤ r := by
      by_contra hc
      exact hx3 ⟨not_le.mp hc, hx2.2⟩
    exact le_antisymm hle hx1
  · refine measure_mono_null ?_ measure_empty
    rintro x ⟨h1, h2⟩
    exact (h2 ⟨le_of_lt h1.1, lt_of_le_of_lt hr.1 h1.1, h1.2⟩).elim

lemma det_identity (d γ G : ℝ → ℝ) (B : ℝ) (hd : Measurable d) (hd1 : ∀ x, ‖d x‖ ≤ 1)
    (hγ : Continuous γ) (hγB : ∀ x, ‖γ x‖ ≤ B)
    (hG : ∀ x ∈ Icc (0 : ℝ) 1, G x = ∫ r in (0 : ℝ)..x, γ r) :
    (∫ s in (0 : ℝ)..1, d s * ∫ t in (0 : ℝ)..1, d t * G (min s t)) =
      ∫ r in (0 : ℝ)..1, γ r * (∫ t in r..1, d t) ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hγB 0)
  have hint : ∀ a b : ℝ, IntervalIntegrable d volume a b := fun a b =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hd.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hd1 x)
  have hPc : Continuous (fun r : ℝ => ∫ t in r..1, d t) := by
    have h := intervalIntegral.continuous_primitive hint 1
    have e : (fun r : ℝ => ∫ t in r..1, d t) = fun r => -∫ t in (1 : ℝ)..r, d t :=
      funext fun r => intervalIntegral.integral_symm 1 r
    rw [e]
    exact h.neg
  have hP1 : ∀ r ∈ Icc (0 : ℝ) 1, ‖∫ t in r..1, d t‖ ≤ 1 := by
    intro r hr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := 1) (C := 1)
      (f := d) (fun x _ => hd1 x)
    have h1 : |(1 : ℝ) - r| = 1 - r := abs_of_nonneg (by linarith [hr.2])
    rw [h1] at h
    linarith [hr.1]
  have hGmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, G (min s t) =
      ∫ r in (0 : ℝ)..1, γ r * (if r ≤ s then (1 : ℝ) else 0) * (if r ≤ t then (1 : ℝ) else 0) := by
    intro s hs t ht
    have hm : min s t ∈ Icc (0 : ℝ) 1 := ⟨le_min hs.1 ht.1, (min_le_left _ _).trans hs.2⟩
    rw [hG _ hm, ← intervalIntegral.integral_indicator hm]
    apply intervalIntegral.integral_congr
    intro r _
    by_cases h1 : r ≤ s <;> by_cases h2 : r ≤ t <;>
      simp [Set.indicator, h1, h2]
  have hFm1 : Measurable (fun p : ℝ × ℝ => d p.1) := hd.comp measurable_fst
  have hFm2 : Measurable (fun p : ℝ × ℝ => γ p.2) := hγ.measurable.comp measurable_snd
  have hFm3 : ∀ s : ℝ, Measurable (fun p : ℝ × ℝ => if p.2 ≤ s then (1 : ℝ) else 0) := fun s =>
    Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
      measurable_const
  have hFm4 : Measurable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
      measurable_const
  have hFm5 : Measurable (fun p : ℝ × ℝ => ∫ t in p.2..1, d t) :=
    hPc.measurable.comp measurable_snd
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..1, d t * G (min s t)) =
        ∫ r in (0 : ℝ)..1, γ r * (if r ≤ s then (1 : ℝ) else 0) * ∫ t in r..1, d t := by
    intro s hs
    have hbdd : ∀ t r : ℝ,
        ‖d t * (γ r * (if r ≤ s then (1 : ℝ) else 0) * (if r ≤ t then (1 : ℝ) else 0))‖ ≤ B := by
      intro t r
      have hX1 : ‖γ r * (if r ≤ s then (1 : ℝ) else 0)‖ ≤ B * 1 :=
        nb_mul (hγB r) (ind_norm _) hB0
      have hX2 : ‖γ r * (if r ≤ s then (1 : ℝ) else 0) * (if r ≤ t then (1 : ℝ) else 0)‖
          ≤ B * 1 * 1 :=
        nb_mul hX1 (ind_norm _) (mul_nonneg hB0 zero_le_one)
      have hX3 := nb_mul (hd1 t) hX2 zero_le_one
      linarith [hX3]
    have hsw : (∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1,
        d t * (γ r * (if r ≤ s then (1 : ℝ) else 0) * (if r ≤ t then (1 : ℝ) else 0))) =
        ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        d t * (γ r * (if r ≤ s then (1 : ℝ) else 0) * (if r ≤ t then (1 : ℝ) else 0)) :=
      swap_bdd (fun t r => d t * (γ r * (if r ≤ s then (1 : ℝ) else 0) * (if r ≤ t then (1 : ℝ) else 0)))
        (hFm1.mul ((hFm2.mul (hFm3 s)).mul hFm4)) (fun t _ r _ => hbdd t r)
    calc (∫ t in (0 : ℝ)..1, d t * G (min s t))
        = ∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1,
            d t * (γ r * (if r ≤ s then (1 : ℝ) else 0) * (if r ≤ t then (1 : ℝ) else 0)) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le zero_le_one] at ht
          try dsimp only
          rw [hGmin s hs t ht, intervalIntegral.integral_const_mul]
      _ = ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
            d t * (γ r * (if r ≤ s then (1 : ℝ) else 0) * (if r ≤ t then (1 : ℝ) else 0)) := hsw
      _ = ∫ r in (0 : ℝ)..1, γ r * (if r ≤ s then (1 : ℝ) else 0) * ∫ t in r..1, d t := by
          apply intervalIntegral.integral_congr
          intro r hr
          rw [uIcc_of_le zero_le_one] at hr
          try dsimp only
          have e : (fun t => d t * (γ r * (if r ≤ s then (1 : ℝ) else 0) *
              (if r ≤ t then (1 : ℝ) else 0))) =
              fun t => (γ r * (if r ≤ s then (1 : ℝ) else 0)) * (if r ≤ t then d t else 0) := by
            funext t
            split_ifs <;> ring
          rw [e, intervalIntegral.integral_const_mul, integral_ici_indicator d hr]
  have houter : (∫ s in (0 : ℝ)..1, d s * ∫ t in (0 : ℝ)..1, d t * G (min s t)) =
      ∫ s in (0 : ℝ)..1, d s * ∫ r in (0 : ℝ)..1,
        γ r * (if r ≤ s then (1 : ℝ) else 0) * ∫ t in r..1, d t := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    try dsimp only
    rw [hinner s hs]
  have hswap2 : (∫ s in (0 : ℝ)..1, d s * ∫ r in (0 : ℝ)..1,
        γ r * (if r ≤ s then (1 : ℝ) else 0) * ∫ t in r..1, d t) =
      ∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        d s * (γ r * (if r ≤ s then (1 : ℝ) else 0) * ∫ t in r..1, d t) := by
    have e1 : ∀ s : ℝ, d s * (∫ r in (0 : ℝ)..1,
        γ r * (if r ≤ s then (1 : ℝ) else 0) * ∫ t in r..1, d t) =
        ∫ r in (0 : ℝ)..1, d s * (γ r * (if r ≤ s then (1 : ℝ) else 0) * ∫ t in r..1, d t) :=
      fun s => by rw [intervalIntegral.integral_const_mul]
    simp only [e1]
    refine swap_bdd (B := B) (fun s r => d s * (γ r * (if r ≤ s then (1 : ℝ) else 0) * ∫ t in r..1, d t))
      (hFm1.mul ((hFm2.mul hFm4).mul hFm5)) (fun s hs r hr => ?_)
    have hX1 : ‖γ r * (if r ≤ s then (1 : ℝ) else 0)‖ ≤ B * 1 :=
      nb_mul (hγB r) (ind_norm _) hB0
    have hX : ‖γ r * (if r ≤ s then (1 : ℝ) else 0) * ∫ t in r..1, d t‖ ≤ B * 1 * 1 :=
      nb_mul hX1 (hP1 r hr) (mul_nonneg hB0 zero_le_one)
    have hX3 := nb_mul (hd1 s) hX zero_le_one
    linarith [hX3]
  rw [houter, hswap2]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  try dsimp only
  have e2 : ∀ s : ℝ, d s * (γ r * (if r ≤ s then (1 : ℝ) else 0) * ∫ t in r..1, d t) =
      (γ r * ∫ t in r..1, d t) * (if r ≤ s then d s else 0) := by
    intro s
    split_ifs <;> ring
  simp only [e2]
  rw [intervalIntegral.integral_const_mul, integral_ici_indicator d hr]
  ring

lemma gamma_eq_integral (β : ℝ) (hβ : β ≠ 0) (ρ : Paper.ParisiMeasure) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    FRSB.Gamma β ρ x = ∫ r in (0 : ℝ)..x, FRSB.GammaPrime β ρ r := by
  rw [FRSB.Gamma_integral β hβ ρ hx, FRSB.Gamma_initial_zero β hβ ρ, zero_add]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hx.1] at hr
  exact (FRSB.GammaPrime_eq_source β hβ ρ ⟨hr.1, hr.2.trans hx.2⟩).symm

def scalarShiftZ (β : ℝ) (μ ρ : Paper.ParisiMeasure) (ω : Paper.BrownianSample) : ℝ :=
  ∫ z in (0 : ℝ)..1, (Paper.parisiCDF μ z - Paper.parisiCDF ρ z) *
    Paper.selectedParisiFeedbackControl β 0 ρ z ω

lemma shift_main (β : ℝ) (hβ : β ≠ 0) (μ ρ : Paper.ParisiMeasure) :
    Integrable (fun ω => scalarShiftZ β μ ρ ω ^ 2) Paper.canonicalBrownianMeasure ∧
    (∫ ω, scalarShiftZ β μ ρ ω ^ 2 ∂Paper.canonicalBrownianMeasure) =
      ∫ p in (0 : ℝ)..1, (∫ z in p..1, (Paper.parisiCDF μ z - Paper.parisiCDF ρ z)) ^ 2 *
        FRSB.GammaPrime β ρ p := by
  have hd : Measurable (fun z => Paper.parisiCDF μ z - Paper.parisiCDF ρ z) :=
    (Paper.parisiCDF_measurable μ).sub (Paper.parisiCDF_measurable ρ)
  have hd1 : ∀ z, ‖Paper.parisiCDF μ z - Paper.parisiCDF ρ z‖ ≤ 1 :=
    fun z => Paper.norm_parisiCDF_sub_le_one μ ρ z
  have hA := Paper.isParisiAdmissibleControl_selectedParisiFeedbackControl β 0 ρ
  have hZmeas : Measurable (scalarShiftZ β μ ρ) := by
    have hf1 : Measurable (fun p : Paper.BrownianSample × ℝ =>
        Paper.parisiCDF μ p.2 - Paper.parisiCDF ρ p.2) :=
      ((Paper.parisiCDF_measurable μ).comp measurable_snd).sub
        ((Paper.parisiCDF_measurable ρ).comp measurable_snd)
    have hf2 : Measurable (fun p : Paper.BrownianSample × ℝ =>
        Paper.selectedParisiFeedbackControl β 0 ρ p.2 p.1) :=
      hA.measurable.comp (f := fun p : Paper.BrownianSample × ℝ => (p.2, p.1))
        (measurable_snd.prodMk measurable_fst)
    have hf : Measurable (fun p : Paper.BrownianSample × ℝ =>
        (Paper.parisiCDF μ p.2 - Paper.parisiCDF ρ p.2) *
          Paper.selectedParisiFeedbackControl β 0 ρ p.2 p.1) :=
      hf1.mul hf2
    unfold scalarShiftZ
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (hf.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  have hZb : ∀ ω, ‖scalarShiftZ β μ ρ ω‖ ≤ 1 := by
    intro ω
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 1)
      (f := fun z => (Paper.parisiCDF μ z - Paper.parisiCDF ρ z) *
        Paper.selectedParisiFeedbackControl β 0 ρ z ω)
      (fun z _ => by
        rw [norm_mul]
        have := mul_le_mul (hd1 z) (hA.bounded z ω) (norm_nonneg _) zero_le_one
        simpa using this)
    unfold scalarShiftZ
    simpa using h
  have hZint : Integrable (fun ω => scalarShiftZ β μ ρ ω ^ 2) Paper.canonicalBrownianMeasure := by
    apply (integrable_const (1 : ℝ)).mono' (hZmeas.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hZb ω)

  have hinner : ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ ω, scalarShiftZ β μ ρ ω * Paper.selectedParisiFeedbackControl β 0 ρ s ω
          ∂Paper.canonicalBrownianMeasure) =
        ∫ t in (0 : ℝ)..1, (Paper.parisiCDF μ t - Paper.parisiCDF ρ t) *
          FRSB.Gamma β ρ (min s t) := by
    intro s hs
    have hAs : Measurable (fun ω => Paper.selectedParisiFeedbackControl β 0 ρ s ω) :=
      hA.measurable.comp (f := fun ω => (s, ω)) (measurable_const.prodMk measurable_id)
    have h1 := Paper.integral_weighted_control_intervalIntegral Paper.canonicalBrownianMeasure
      (fun z => Paper.parisiCDF μ z - Paper.parisiCDF ρ z) hd hd1
      (Paper.selectedParisiFeedbackControl β 0 ρ) hA.measurable hA.bounded
      (fun ω => Paper.selectedParisiFeedbackControl β 0 ρ s ω) hAs (fun ω => hA.bounded s ω)
    calc (∫ ω, scalarShiftZ β μ ρ ω * Paper.selectedParisiFeedbackControl β 0 ρ s ω
          ∂Paper.canonicalBrownianMeasure)
        = ∫ ω, Paper.selectedParisiFeedbackControl β 0 ρ s ω * scalarShiftZ β μ ρ ω
            ∂Paper.canonicalBrownianMeasure :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
      _ = ∫ t in (0 : ℝ)..1, (Paper.parisiCDF μ t - Paper.parisiCDF ρ t) *
            ∫ ω, Paper.selectedParisiFeedbackControl β 0 ρ s ω *
              Paper.selectedParisiFeedbackControl β 0 ρ t ω ∂Paper.canonicalBrownianMeasure := h1
      _ = ∫ t in (0 : ℝ)..1, (Paper.parisiCDF μ t - Paper.parisiCDF ρ t) *
            FRSB.Gamma β ρ (min s t) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le zero_le_one] at ht
          try dsimp only
          rw [FRSB.selectedParisiFeedbackControl_covariance β 0 hβ ρ s t hs ht,
            FRSB.Gamma_eq_selectedSecondMoment β hβ ρ (min s t)]
  have hmain : (∫ ω, scalarShiftZ β μ ρ ω ^ 2 ∂Paper.canonicalBrownianMeasure) =
      ∫ s in (0 : ℝ)..1, (Paper.parisiCDF μ s - Paper.parisiCDF ρ s) *
        ∫ t in (0 : ℝ)..1, (Paper.parisiCDF μ t - Paper.parisiCDF ρ t) *
          FRSB.Gamma β ρ (min s t) := by
    have h1 := Paper.integral_weighted_control_intervalIntegral Paper.canonicalBrownianMeasure
      (fun z => Paper.parisiCDF μ z - Paper.parisiCDF ρ z) hd hd1
      (Paper.selectedParisiFeedbackControl β 0 ρ) hA.measurable hA.bounded
      (scalarShiftZ β μ ρ) hZmeas hZb
    calc (∫ ω, scalarShiftZ β μ ρ ω ^ 2 ∂Paper.canonicalBrownianMeasure)
        = ∫ ω, scalarShiftZ β μ ρ ω * (∫ s in (0 : ℝ)..1,
            (Paper.parisiCDF μ s - Paper.parisiCDF ρ s) *
              Paper.selectedParisiFeedbackControl β 0 ρ s ω)
            ∂Paper.canonicalBrownianMeasure :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω => by
            change scalarShiftZ β μ ρ ω ^ 2 =
              scalarShiftZ β μ ρ ω * scalarShiftZ β μ ρ ω
            exact pow_two _)
      _ = ∫ s in (0 : ℝ)..1, (Paper.parisiCDF μ s - Paper.parisiCDF ρ s) *
            (∫ ω, scalarShiftZ β μ ρ ω * Paper.selectedParisiFeedbackControl β 0 ρ s ω
              ∂Paper.canonicalBrownianMeasure) := h1
      _ = ∫ s in (0 : ℝ)..1, (Paper.parisiCDF μ s - Paper.parisiCDF ρ s) *
            ∫ t in (0 : ℝ)..1, (Paper.parisiCDF μ t - Paper.parisiCDF ρ t) *
              FRSB.Gamma β ρ (min s t) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le zero_le_one] at hs
          try dsimp only
          rw [hinner s hs]

  have hcl : ∀ x : ℝ, max (0 : ℝ) (min x 1) ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hγc : Continuous (fun r : ℝ => FRSB.GammaPrime β ρ (max (0 : ℝ) (min r 1))) :=
    (FRSB.continuousOn_GammaPrime β hβ ρ).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) hcl
  have hγB : ∀ x : ℝ, ‖FRSB.GammaPrime β ρ (max (0 : ℝ) (min x 1))‖ ≤ β ^ 2 := fun x => by
    rw [Real.norm_of_nonneg (FRSB.GammaPrime_pos β hβ ρ (hcl x)).le]
    exact FRSB.GammaPrime_le_beta_sq β hβ ρ (hcl x)
  have hG : ∀ x ∈ Icc (0 : ℝ) 1, FRSB.Gamma β ρ x =
      ∫ r in (0 : ℝ)..x, FRSB.GammaPrime β ρ (max (0 : ℝ) (min r 1)) := by
    intro x hx
    rw [gamma_eq_integral β hβ ρ hx]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hx.1] at hr
    have h1 : max (0 : ℝ) (min r 1) = r := by
      rw [min_eq_left (hr.2.trans hx.2), max_eq_right hr.1]
    try dsimp only
    rw [h1]
  have hdet := det_identity (fun z => Paper.parisiCDF μ z - Paper.parisiCDF ρ z)
    (fun r => FRSB.GammaPrime β ρ (max (0 : ℝ) (min r 1))) (FRSB.Gamma β ρ) (β ^ 2)
    hd hd1 hγc hγB hG
  refine ⟨hZint, ?_⟩
  calc (∫ ω, scalarShiftZ β μ ρ ω ^ 2 ∂Paper.canonicalBrownianMeasure)
      = ∫ s in (0 : ℝ)..1, (Paper.parisiCDF μ s - Paper.parisiCDF ρ s) *
          ∫ t in (0 : ℝ)..1, (Paper.parisiCDF μ t - Paper.parisiCDF ρ t) *
            FRSB.Gamma β ρ (min s t) := hmain
    _ = ∫ r in (0 : ℝ)..1, FRSB.GammaPrime β ρ (max (0 : ℝ) (min r 1)) *
          (∫ t in r..1, (Paper.parisiCDF μ t - Paper.parisiCDF ρ t)) ^ 2 := hdet
    _ = ∫ p in (0 : ℝ)..1, (∫ z in p..1, (Paper.parisiCDF μ z - Paper.parisiCDF ρ z)) ^ 2 *
          FRSB.GammaPrime β ρ p := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le zero_le_one] at hr
        have h1 : max (0 : ℝ) (min r 1) = r := by
          rw [min_eq_left hr.2, max_eq_right hr.1]
        try dsimp only
        rw [h1]
        ring

public theorem main : SKUpper.ScalarReferenceShiftIsometryStatement := by
  unfold SKUpper.ScalarReferenceShiftIsometryStatement
  intro β hβ μ
  try dsimp only
  exact shift_main β (zero_lt_one.trans hβ).ne' μ (SKUpper.scalarReference β)

end SKUpper.W.K_I_3_2b_d69f912b5134

end
end
