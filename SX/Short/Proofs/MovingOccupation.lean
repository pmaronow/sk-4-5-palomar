module
public import SX.Short.Statements.MovingPrices
public import UShortTrialRank

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical

private noncomputable def hfun (D : Trial) (y : Level) : ℝ :=
  ∫ p, (UpperFlank.rawPlanted D y p) ^ 2 ∂physicalLaw D

private noncomputable def gfun (D : Trial) (y : Level) : ℝ :=
  Real.sqrt (hfun D y)

private noncomputable def phiY (D : Trial) (y : Level) : ℝ≥0∞ :=
  ENNReal.ofReal (gfun D y)

private lemma hfun_nonneg (D : Trial) (y : Level) : 0 ≤ hfun D y :=
  integral_nonneg fun _ => sq_nonneg _

private lemma gfun_nonneg (D : Trial) (y : Level) : 0 ≤ gfun D y :=
  Real.sqrt_nonneg _

private lemma hfun_meas (D : Trial) [IsProbabilityMeasure (physicalLaw D)] :
    Measurable (hfun D) := by
  have h1 : Measurable (fun q : Level × Sample D => (UpperFlank.rawPlanted D q.1 q.2) ^ 2) :=
    (UpperFlank.rawPlanted_joint D).pow_const 2
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := physicalLaw D)).measurable

private lemma hfun_le (D : Trial) [IsProbabilityMeasure (physicalLaw D)] (y : Level) :
    hfun D y ≤ 16 := by
  have hb : ∀ p, (UpperFlank.rawPlanted D y p) ^ 2 ≤ 16 := by
    intro p
    have h4 := abs_le.1 (UpperFlank.rawPlanted_bound D y p)
    nlinarith [h4.1, h4.2]
  unfold hfun
  calc ∫ p, (UpperFlank.rawPlanted D y p) ^ 2 ∂physicalLaw D
      ≤ ∫ _p, (16:ℝ) ∂physicalLaw D :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
          (ae_of_all _ hb)
    _ = 16 := by simp

private lemma hfun_integrable (D : Trial) [IsProbabilityMeasure (physicalLaw D)]
    (ν : Measure Level) [IsFiniteMeasure ν] : Integrable (hfun D) ν :=
  (integrable_const (16:ℝ)).mono' (hfun_meas D).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfun_nonneg D y)]
      exact hfun_le D y)

private lemma gfun_meas (D : Trial) [IsProbabilityMeasure (physicalLaw D)] :
    Measurable (gfun D) :=
  Real.continuous_sqrt.measurable.comp (hfun_meas D)

private lemma gfun_le (D : Trial) [IsProbabilityMeasure (physicalLaw D)] (y : Level) :
    gfun D y ≤ 4 := by
  unfold gfun
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc Real.sqrt (hfun D y) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (hfun_le D y)
    _ = 4 := h16

private lemma gfun_integrable (D : Trial) [IsProbabilityMeasure (physicalLaw D)]
    (ν : Measure Level) [IsFiniteMeasure ν] : Integrable (gfun D) ν :=
  (integrable_const (4:ℝ)).mono' (gfun_meas D).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gfun_nonneg D y)]
      exact gfun_le D y)

private lemma free_window_le (D : Trial) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1)) (a b : ℝ) (S : Set Level)
    (hS : ∀ t ∈ S, a ≤ cdf D t ∧ cdf D t ≤ b) :
    freeMeasure D S ≤ ENNReal.ofReal (b - a) := by
  have hmeas : Measurable (UpperFlank.fullFreeRank D) := UpperFlank.fullFreeRank_measurable D
  have hIcc : MeasurableSet (Icc (a - D.s) (b - D.s)) := measurableSet_Icc
  have hsub : S ⊆ UpperFlank.fullFreeRank D ⁻¹' Icc (a - D.s) (b - D.s) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hS t ht
    show UpperFlank.fullFreeRank D t ∈ Icc (a - D.s) (b - D.s)
    unfold UpperFlank.fullFreeRank
    exact ⟨by linarith, by linarith⟩
  have hmap : (freeMeasure D).map (UpperFlank.fullFreeRank D) (Icc (a - D.s) (b - D.s)) =
      freeMeasure D (UpperFlank.fullFreeRank D ⁻¹' Icc (a - D.s) (b - D.s)) :=
    Measure.map_apply hmeas hIcc
  rw [UpperFlank.fullFreeRank_push D hzero hcont] at hmap
  calc freeMeasure D S ≤ freeMeasure D (UpperFlank.fullFreeRank D ⁻¹' Icc (a - D.s) (b - D.s)) :=
        measure_mono hsub
    _ = freeRanks D.s (Icc (a - D.s) (b - D.s)) := hmap.symm
    _ ≤ volume (Icc (a - D.s) (b - D.s)) := by
        unfold freeRanks
        exact Measure.le_iff'.1 Measure.restrict_le_self _
    _ = ENNReal.ofReal (b - a) := by
        rw [Real.volume_Icc]
        congr 1
        ring

private lemma free_interval_le (D : Trial) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1)) (p q : Level) (c : ℝ)
    (hc : cdf D q - cdf D p ≤ c) : freeMeasure D (Ioo p q) ≤ ENNReal.ofReal c := by
  have hmono : Monotone (cdf D) := Paper.parisiCDF_monotone D.profile.val
  refine (free_window_le D hzero hcont (cdf D p) (cdf D q) (Ioo p q) ?_).trans
    (ENNReal.ofReal_le_ofReal hc)
  intro t ht
  exact ⟨hmono ht.1.le, hmono ht.2.le⟩

private lemma band_le_free {s : ShortScope} {n : ℕ} (x : ShortCase s n) (S : Set Level) :
    Motion.band x S ≤ freeMeasure x.D S := by
  unfold Motion.band
  exact Measure.le_iff'.1 Measure.restrict_le_self S

private lemma cs_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ a, f a ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ a, f a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two
    hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hsq : ∀ A : ℝ≥0∞, (A ^ (1 / (2:ℝ))) ^ 2 = A := by
    intro A
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [ENNReal.rpow_two, Pi.mul_apply, mul_one, one_pow, lintegral_one] at h
  calc (∫⁻ a, f a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ^ 2 ∂μ) ^ (1 / (2:ℝ)) * μ Set.univ ^ (1 / (2:ℝ))) ^ 2 := by gcongr
    _ = μ Set.univ * ∫⁻ a, f a ^ 2 ∂μ := by
        rw [mul_pow, hsq, hsq]
        ring

private lemma ioo_fun_measurable {Z β : Type} [MeasurableSpace Z] [MeasurableSpace β] [Zero β]
    (b c : Z → Level) (hb : Measurable b) (hc : Measurable c) (g : Level → β)
    (hg : Measurable g) :
    Measurable (fun p : Z × Level => (Ioo (b p.1) (c p.1)).indicator g p.2) := by
  have hbR : Measurable (fun p : Z × Level => ((b p.1 : Level) : ℝ)) :=
    measurable_subtype_coe.comp (hb.comp measurable_fst)
  have hcR : Measurable (fun p : Z × Level => ((c p.1 : Level) : ℝ)) :=
    measurable_subtype_coe.comp (hc.comp measurable_fst)
  have hyR : Measurable (fun p : Z × Level => ((p.2 : Level) : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hS : MeasurableSet {p : Z × Level | p.2 ∈ Ioo (b p.1) (c p.1)} :=
    (_root_.measurableSet_lt hbR hyR).inter (_root_.measurableSet_lt hyR hcR)
  have h : Measurable ({p : Z × Level | p.2 ∈ Ioo (b p.1) (c p.1)}.indicator
      (fun p : Z × Level => g p.2)) :=
    (hg.comp measurable_snd).indicator hS
  have e : (fun p : Z × Level => (Ioo (b p.1) (c p.1)).indicator g p.2) =
      {p : Z × Level | p.2 ∈ Ioo (b p.1) (c p.1)}.indicator (fun p : Z × Level => g p.2) := by
    funext p
    by_cases h : p.2 ∈ Ioo (b p.1) (c p.1)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show p ∈ {p : Z × Level | p.2 ∈
        Ioo (b p.1) (c p.1)} from h)]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show p ∉ {p : Z × Level | p.2 ∈ Ioo (b p.1) (c p.1)} from h)]
  rw [e]
  exact h

private lemma occupation_key {s : ShortScope} {n : ℕ} (x : ShortCase s n) {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hu : u.Valid) (w : History.Word) (j k : ℕ)
    (hjk : j ≤ k) (hg : Motion.Geometry u w j) :
    ∀ θ : ℝ, MemLp (Motion.charge u w θ) 2 u.χ ∧
      (∫ z, (Motion.charge u w θ z) ^ 2 ∂u.χ) ≤ (Motion.span u w) ^ 2 * Motion.D₀ x k := by
  intro θ
  have : IsFiniteMeasure u.χ := hu.listFinite
  have : IsFiniteMeasure u.ζ := hu.finite
  have : IsFiniteMeasure (freeMeasure x.D) := by unfold freeMeasure; infer_instance
  have : IsProbabilityMeasure (physicalLaw x.D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability x.D.profile.val x.D.β
      (oldTime x.D) x.D.s (oldTimeBound x.D)
  have : IsFiniteMeasure (Motion.band x) := by unfold Motion.band; infer_instance
  obtain ⟨hzero, hcont⟩ := UpperFlank.trial_full_rank_controls x.O x.D
    (by rw [x.time.1, x.time.2.2.1]; exact x.hρ)
    (by show 2 ≤ x.O.N; rw [x.time.1]; exact x.size)
    (by show x.O.ρ ≤ 1 / 2; rw [x.time.2.2.1]; exact x.ht) x.penalty
  have hmono : Monotone (cdf x.D) := Paper.parisiCDF_monotone x.D.profile.val
  have hbase : Measurable (u.base w) := by
    have hx := hu.growth.rankMeas
    have hq := hu.growth.markMeas
    have key : ∀ a : Option ℝ, Measurable (UpperFlank.rankHistoryMark u.ζ u.o u.q a) := by
      intro a
      cases a with
      | none => exact hq
      | some v => exact (UpperFlank.rankMark_measurable u.ζ v).comp hx
    exact key (u.last w)
  have hcut : Measurable (Motion.cut u w θ) := hg.measurable θ
  have hgood : ∀ᵐ z ∂u.χ, u.base w z ≤ Motion.cut u w θ z ∧
      cdf x.D (Motion.cut u w θ z) - cdf x.D (u.base w z) ≤ Motion.span u w :=
    hg.interval.mono fun z hz => ⟨(hz θ).1, (hz θ).2.2.2.1⟩
  have hN0 := ae_iff.1 hgood
  have hgm : Measurable (gfun x.D) := gfun_meas x.D
  have hφm : Measurable (phiY x.D) := ENNReal.measurable_ofReal.comp hgm

  have hchargeMeas : Measurable (Motion.charge u w θ) := by
    have hG : Measurable (fun p : Z × Level =>
        (Ioo (u.base w p.1) (Motion.cut u w θ p.1)).indicator (gfun x.D) p.2) :=
      ioo_fun_measurable (u.base w) (Motion.cut u w θ) hbase hcut (gfun x.D) hgm
    have hSM := hG.stronglyMeasurable.integral_prod_right' (ν := Motion.band x)
    have heq : Motion.charge u w θ = fun z => ∫ y,
        (Ioo (u.base w z) (Motion.cut u w θ z)).indicator (gfun x.D) y ∂(Motion.band x) := by
      funext z
      rw [integral_indicator measurableSet_Ioo]
      rfl
    rw [heq]
    exact hSM.measurable
  have hint_nonneg : ∀ z, 0 ≤ Motion.charge u w θ z :=
    fun z => integral_nonneg fun y => Real.sqrt_nonneg _

  have hstep1 : ∀ᵐ z ∂u.χ, ENNReal.ofReal (Motion.charge u w θ z ^ 2) ≤
      ENNReal.ofReal (Motion.span u w) *
        ∫⁻ y in Ioo (u.base w z) (Motion.cut u w θ z), phiY x.D y ^ 2 ∂(Motion.band x) := by
    filter_upwards [hgood] with z hz
    obtain ⟨hz1, hz2⟩ := hz
    have hconv : ENNReal.ofReal (Motion.charge u w θ z) =
        ∫⁻ y, phiY x.D y ∂((Motion.band x).restrict (Ioo (u.base w z) (Motion.cut u w θ z))) :=
      ofReal_integral_eq_lintegral_ofReal (gfun_integrable x.D _)
        (ae_of_all _ fun y => gfun_nonneg x.D y)
    have hcs := cs_lintegral ((Motion.band x).restrict (Ioo (u.base w z) (Motion.cut u w θ z)))
      (phiY x.D) hφm
    rw [Measure.restrict_apply_univ] at hcs
    have hband : Motion.band x (Ioo (u.base w z) (Motion.cut u w θ z)) ≤
        ENNReal.ofReal (Motion.span u w) :=
      (band_le_free x _).trans (free_interval_le x.D hzero hcont _ _ _ hz2)
    calc ENNReal.ofReal (Motion.charge u w θ z ^ 2)
        = ENNReal.ofReal (Motion.charge u w θ z) ^ 2 :=
          ENNReal.ofReal_pow (hint_nonneg z) 2
      _ = (∫⁻ y, phiY x.D y ∂((Motion.band x).restrict
            (Ioo (u.base w z) (Motion.cut u w θ z)))) ^ 2 := by rw [hconv]
      _ ≤ _ := hcs
      _ ≤ ENNReal.ofReal (Motion.span u w) *
            ∫⁻ y in Ioo (u.base w z) (Motion.cut u w θ z), phiY x.D y ^ 2 ∂(Motion.band x) := by
          gcongr
  have hA := lintegral_mono_ae hstep1

  have hbR : Measurable (fun z => ((u.base w z : Level) : ℝ)) :=
    measurable_subtype_coe.comp hbase
  have hcR : Measurable (fun z => ((Motion.cut u w θ z : Level) : ℝ)) :=
    measurable_subtype_coe.comp hcut
  have hSm : ∀ y : Level, MeasurableSet {z | y ∈ Ioo (u.base w z) (Motion.cut u w θ z)} :=
    fun y => (_root_.measurableSet_lt hbR measurable_const).inter
      (_root_.measurableSet_lt measurable_const hcR)
  have hS : ∀ y : Level, u.χ {z | y ∈ Ioo (u.base w z) (Motion.cut u w θ z)} ≤
      ENNReal.ofReal (Motion.span u w) := by
    intro y
    have hPm : MeasurableSet (UpperFlank.fullFreeRank x.D ⁻¹'
        Icc (cdf x.D y - Motion.span u w - x.D.s) (cdf x.D y - x.D.s)) :=
      UpperFlank.fullFreeRank_measurable x.D measurableSet_Icc
    have hsub : {z | y ∈ Ioo (u.base w z) (Motion.cut u w θ z)} ⊆
        {z | ¬ (u.base w z ≤ Motion.cut u w θ z ∧
          cdf x.D (Motion.cut u w θ z) - cdf x.D (u.base w z) ≤ Motion.span u w)} ∪
        (u.base w) ⁻¹' (UpperFlank.fullFreeRank x.D ⁻¹'
          Icc (cdf x.D y - Motion.span u w - x.D.s) (cdf x.D y - x.D.s)) := by
      intro z hz
      by_cases hgz : u.base w z ≤ Motion.cut u w θ z ∧
          cdf x.D (Motion.cut u w θ z) - cdf x.D (u.base w z) ≤ Motion.span u w
      · right
        obtain ⟨hz1, hz2⟩ := hz
        have h1 : cdf x.D (u.base w z) ≤ cdf x.D y := hmono hz1.le
        have h2 : cdf x.D y ≤ cdf x.D (Motion.cut u w θ z) := hmono hz2.le
        show UpperFlank.fullFreeRank x.D (u.base w z) ∈ Icc _ _
        unfold UpperFlank.fullFreeRank
        constructor <;> linarith [hgz.2]
      · left
        exact hgz
    have hPbound : freeMeasure x.D (UpperFlank.fullFreeRank x.D ⁻¹'
        Icc (cdf x.D y - Motion.span u w - x.D.s) (cdf x.D y - x.D.s)) ≤
        ENNReal.ofReal (Motion.span u w) := by
      have hw := free_window_le x.D hzero hcont (cdf x.D y - Motion.span u w) (cdf x.D y)
        (UpperFlank.fullFreeRank x.D ⁻¹'
          Icc (cdf x.D y - Motion.span u w - x.D.s) (cdf x.D y - x.D.s))
        (fun t ht => by
          have h : UpperFlank.fullFreeRank x.D t ∈
              Icc (cdf x.D y - Motion.span u w - x.D.s) (cdf x.D y - x.D.s) := ht
          unfold UpperFlank.fullFreeRank at h
          rw [mem_Icc] at h
          constructor <;> linarith [h.1, h.2])
      rwa [sub_sub_cancel] at hw
    calc u.χ {z | y ∈ Ioo (u.base w z) (Motion.cut u w θ z)}
        ≤ u.χ ({z | ¬ (u.base w z ≤ Motion.cut u w θ z ∧
          cdf x.D (Motion.cut u w θ z) - cdf x.D (u.base w z) ≤ Motion.span u w)} ∪
          (u.base w) ⁻¹' (UpperFlank.fullFreeRank x.D ⁻¹'
            Icc (cdf x.D y - Motion.span u w - x.D.s) (cdf x.D y - x.D.s))) := measure_mono hsub
      _ ≤ u.χ {z | ¬ (u.base w z ≤ Motion.cut u w θ z ∧
          cdf x.D (Motion.cut u w θ z) - cdf x.D (u.base w z) ≤ Motion.span u w)} +
          u.χ ((u.base w) ⁻¹' (UpperFlank.fullFreeRank x.D ⁻¹'
            Icc (cdf x.D y - Motion.span u w - x.D.s) (cdf x.D y - x.D.s))) :=
          measure_union_le _ _
      _ = u.χ ((u.base w) ⁻¹' (UpperFlank.fullFreeRank x.D ⁻¹'
            Icc (cdf x.D y - Motion.span u w - x.D.s) (cdf x.D y - x.D.s))) := by
          rw [hN0, zero_add]
      _ = (u.χ.map (u.base w)) (UpperFlank.fullFreeRank x.D ⁻¹'
            Icc (cdf x.D y - Motion.span u w - x.D.s) (cdf x.D y - x.D.s)) :=
          (Measure.map_apply hbase hPm).symm
      _ ≤ freeMeasure x.D (UpperFlank.fullFreeRank x.D ⁻¹'
            Icc (cdf x.D y - Motion.span u w - x.D.s) (cdf x.D y - x.D.s)) :=
          Measure.le_iff'.1 hg.base _
      _ ≤ ENNReal.ofReal (Motion.span u w) := hPbound

  have hIndMeas : Measurable (fun p : Z × Level =>
      (Ioo (u.base w p.1) (Motion.cut u w θ p.1)).indicator (fun y => phiY x.D y ^ 2) p.2) :=
    ioo_fun_measurable (u.base w) (Motion.cut u w θ) hbase hcut (fun y => phiY x.D y ^ 2)
      (hφm.pow_const 2)
  have hTon : ∫⁻ z, (∫⁻ y in Ioo (u.base w z) (Motion.cut u w θ z), phiY x.D y ^ 2
        ∂(Motion.band x)) ∂u.χ ≤
      (∫⁻ y, phiY x.D y ^ 2 ∂(Motion.band x)) * ENNReal.ofReal (Motion.span u w) := by
    calc ∫⁻ z, (∫⁻ y in Ioo (u.base w z) (Motion.cut u w θ z), phiY x.D y ^ 2
            ∂(Motion.band x)) ∂u.χ
        = ∫⁻ z, ∫⁻ y, (Ioo (u.base w z) (Motion.cut u w θ z)).indicator
            (fun y => phiY x.D y ^ 2) y ∂(Motion.band x) ∂u.χ :=
          lintegral_congr fun z => (lintegral_indicator measurableSet_Ioo _).symm
      _ = ∫⁻ y, ∫⁻ z, (Ioo (u.base w z) (Motion.cut u w θ z)).indicator
            (fun y => phiY x.D y ^ 2) y ∂u.χ ∂(Motion.band x) :=
          lintegral_lintegral_swap hIndMeas.aemeasurable
      _ ≤ ∫⁻ y, phiY x.D y ^ 2 * ENNReal.ofReal (Motion.span u w) ∂(Motion.band x) := by
          refine lintegral_mono fun y => ?_
          have hInner : ∫⁻ z, (Ioo (u.base w z) (Motion.cut u w θ z)).indicator
              (fun y => phiY x.D y ^ 2) y ∂u.χ =
              ∫⁻ z, {z | y ∈ Ioo (u.base w z) (Motion.cut u w θ z)}.indicator
                (fun _ => phiY x.D y ^ 2) z ∂u.χ :=
            lintegral_congr fun z => by
              by_cases h : y ∈ Ioo (u.base w z) (Motion.cut u w θ z)
              · rw [Set.indicator_of_mem h, Set.indicator_of_mem
                  (show z ∈ {z | y ∈ Ioo (u.base w z) (Motion.cut u w θ z)} from h)]
              · rw [Set.indicator_of_notMem h,
                  Set.indicator_of_notMem
                    (show z ∉ {z | y ∈ Ioo (u.base w z) (Motion.cut u w θ z)} from h)]
          rw [hInner, lintegral_indicator_const (hSm y)]
          have hy := hS y
          gcongr
      _ = (∫⁻ y, phiY x.D y ^ 2 ∂(Motion.band x)) * ENNReal.ofReal (Motion.span u w) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

  have hPhi : ∫⁻ y, phiY x.D y ^ 2 ∂(Motion.band x) ≤ ENNReal.ofReal (Motion.D₀ x j) := by
    have hsq : ∀ y, phiY x.D y ^ 2 = ENNReal.ofReal (hfun x.D y) := by
      intro y
      show ENNReal.ofReal (Real.sqrt (hfun x.D y)) ^ 2 = ENNReal.ofReal (hfun x.D y)
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hfun_nonneg x.D y)]
    calc ∫⁻ y, phiY x.D y ^ 2 ∂(Motion.band x)
        = ∫⁻ y, ENNReal.ofReal (hfun x.D y) ∂(Motion.band x) := lintegral_congr hsq
      _ = ENNReal.ofReal (∫ y, hfun x.D y ∂(Motion.band x)) :=
          (ofReal_integral_eq_lintegral_ofReal (hfun_integrable x.D _)
            (ae_of_all _ (hfun_nonneg x.D))).symm
      _ ≤ ENNReal.ofReal (Motion.D₀ x j) := ENNReal.ofReal_le_ofReal hg.square

  have hD0j : 0 ≤ Motion.D₀ x j := by unfold Motion.D₀; positivity
  have hD0k : 0 ≤ Motion.D₀ x k := by unfold Motion.D₀; positivity
  have hDjk : Motion.D₀ x j ≤ Motion.D₀ x k := by
    unfold Motion.D₀
    have hj : (j:ℝ) ≤ k := by exact_mod_cast hjk
    have hj0 : (0:ℝ) ≤ j := by positivity
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hj) (add_nonneg hj0 (le_trans hj0 hj)))
      (sq_nonneg x.W)]
  have hspan_bound : ENNReal.ofReal (Motion.span u w) *
      (ENNReal.ofReal (Motion.D₀ x j) * ENNReal.ofReal (Motion.span u w)) ≤
      ENNReal.ofReal ((Motion.span u w) ^ 2 * Motion.D₀ x k) := by
    rcases le_total 0 (Motion.span u w) with hs | hs
    · calc ENNReal.ofReal (Motion.span u w) *
            (ENNReal.ofReal (Motion.D₀ x j) * ENNReal.ofReal (Motion.span u w))
          = ENNReal.ofReal ((Motion.span u w) * (Motion.D₀ x j * Motion.span u w)) := by
            rw [ENNReal.ofReal_mul hs, ENNReal.ofReal_mul hD0j]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            nlinarith [mul_le_mul_of_nonneg_left hDjk (sq_nonneg (Motion.span u w))])
    · rw [ENNReal.ofReal_of_nonpos hs, zero_mul]
      exact zero_le
  have hBound : ∫⁻ z, ENNReal.ofReal (Motion.charge u w θ z ^ 2) ∂u.χ ≤
      ENNReal.ofReal ((Motion.span u w) ^ 2 * Motion.D₀ x k) := by
    calc ∫⁻ z, ENNReal.ofReal (Motion.charge u w θ z ^ 2) ∂u.χ
        ≤ ∫⁻ z, ENNReal.ofReal (Motion.span u w) *
            (∫⁻ y in Ioo (u.base w z) (Motion.cut u w θ z), phiY x.D y ^ 2 ∂(Motion.band x))
            ∂u.χ := hA
      _ = ENNReal.ofReal (Motion.span u w) * ∫⁻ z, (∫⁻ y in Ioo (u.base w z)
            (Motion.cut u w θ z), phiY x.D y ^ 2 ∂(Motion.band x)) ∂u.χ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Motion.span u w) *
            ((∫⁻ y, phiY x.D y ^ 2 ∂(Motion.band x)) * ENNReal.ofReal (Motion.span u w)) := by
          gcongr
      _ ≤ ENNReal.ofReal (Motion.span u w) *
            (ENNReal.ofReal (Motion.D₀ x j) * ENNReal.ofReal (Motion.span u w)) := by
          gcongr
      _ ≤ _ := hspan_bound

  have hfin : ∫⁻ z, ENNReal.ofReal (Motion.charge u w θ z ^ 2) ∂u.χ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound
  have hsqMeas : Measurable (fun z => ENNReal.ofReal (Motion.charge u w θ z ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hchargeMeas.pow_const 2)
  have hI2 : Integrable (fun z => Motion.charge u w θ z ^ 2) u.χ := by
    have h1 := integrable_toReal_of_lintegral_ne_top hsqMeas.aemeasurable hfin
    exact h1.congr (ae_of_all _ fun z => ENNReal.toReal_ofReal (sq_nonneg _))
  have hMem : MemLp (Motion.charge u w θ) 2 u.χ :=
    (memLp_two_iff_integrable_sq hchargeMeas.aestronglyMeasurable).2 hI2
  refine ⟨hMem, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _)
    (hchargeMeas.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sq_nonneg _) hD0k) hBound

public theorem MovingOccupation : SKSharp.MovingOccupationStatement := by
  intro Z _ s j
  filter_upwards [eventually_ge_atTop j] with k hk
  refine Eventually.of_forall (fun n x _ u hu f w _ hF => ?_)
  exact occupation_key x u hu w j k hk hF.2

end SKSharp.Short.Proofs
