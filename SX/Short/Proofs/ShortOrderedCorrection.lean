module
public import SX.Short.Statements.OrderedHigh
public import UShortRecover
public import UShortClip

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank
open scoped Classical

private theorem shortEnd_measurable (b : Bool) : Measurable (SKSharp.shortOrderedEnd b) := by
  cases b
  · exact measurable_snd
  · exact measurable_fst

private theorem imageMultiplier_measurable (D : Trial) (clock : VarianceClockGeometry D) :
    Measurable (fun q : Level => imageMultiplier D (varianceMap D q)) := by
  have hSpeed := clock.2.2.1
  obtain ⟨e, he⟩ := clock.2.2.2.1
  have hv : Continuous (varianceMap D) := (funext he) ▸ e.continuous
  have hEval : Continuous (fun q : Level =>
      HexagonPaper.scalarVarianceK (scalarSpeed D) (imageProfile D) (q : ℝ)) := by
    simp_rw [HexagonPaper.scalarVarianceK_eq_GammaPrime _ hSpeed]
    exact (FRSB.continuousOn_GammaPrime _ (Real.sqrt_pos.mpr hSpeed).ne' _).comp_continuous
      continuous_subtype_val (fun q => q.property)
  exact (hEval.comp hv).measurable

private theorem ends_correction {s : SKSharp.ShortScope} {n : ℕ}
    (hResponse : SKSharp.ResponseCorrectionStatement)
    (d : SKSharp.ShortOrderedData s n) (k : ℕ) (hk1 : 1 ≤ k)
    (hk8 : 8 * s.β ^ 2 ≤ (k : ℝ)) (hGood : d.Good k) : d.Ends d.correction k := by
  have hGeom := hGood.geom
  have hρ : 0 < d.D.ρ := d.f.ht.1
  have hρ1 : d.D.ρ ≤ 1 := d.f.ht.2.le
  have hN : 0 < (d.D.N : ℝ) := Nat.cast_pos.mpr d.D.positiveSize
  have hβ : d.D.β = s.β := d.x.time.2.1
  have hβpos : 0 < d.D.β := by rw [hβ]; linarith [s.beta]
  have hA1 : 1 ≤ d.x.A := d.x.one
  have hA0 : 0 ≤ d.x.A := by linarith
  have hr : 0 ≤ d.x.r := (radius_pos d.D.positiveSize).le
  have hH : 0 ≤ d.H := mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hb0 : 0 ≤ d.x.b₀ := mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hI : 0 ≤ integratedVariance d.D d.x.η :=
    integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _
  have hLge : (1 : ℝ) ≤ 1 + Real.log d.x.A := by linarith [Real.log_nonneg hA1]
  let : IsFiniteMeasure d.χ := hGeom.finite
  have hsmall : d.χ.real univ ≤ 2 * d.x.v := hGeom.small
  have hv0 : 0 ≤ d.x.v := by linarith [measureReal_nonneg (μ := d.χ) (s := univ)]
  have hv1 : d.x.v ≤ 1 := d.x.band
  have hClock : VarianceClockGeometry d.D := by
    obtain ⟨-, hc, -⟩ := d.x.geometry
    exact hc
  have hMeq : d.x.M = (d.D.N : ℝ) * (d.D.β ^ 2 * d.D.ρ) := rfl
  have hMpos : 0 < d.x.M := by
    rw [hMeq]
    exact mul_pos hN (mul_pos (pow_pos hβpos 2) hρ)
  have hMle : d.x.M ≤ (d.D.N : ℝ) * s.β ^ 2 := by
    rw [hMeq, ← hβ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) hρ1) hN.le
  have hInv : ((d.D.N : ℝ))⁻¹ ≤ s.β ^ 2 / d.x.M := by
    rw [← one_div, div_le_div_iff₀ hN hMpos]
    linarith [hMle, mul_comm ((d.D.N : ℝ)) (s.β ^ 2)]
  have hHN : d.H / (d.D.N : ℝ) ≤ s.β ^ 2 * (d.H / d.x.M) := by
    calc d.H / (d.D.N : ℝ) = d.H * ((d.D.N : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ d.H * (s.β ^ 2 / d.x.M) := mul_le_mul_of_nonneg_left hInv hH
      _ = s.β ^ 2 * (d.H / d.x.M) := by ring
  have hcov : Measurable (fun z : Level × Level => clippedCovarianceAt d.D d.H z.1 z.2) :=
    clippedCovarianceAt_measurable d.D hρ d.H
  have hMult := imageMultiplier_measurable d.D hClock
  unfold SKSharp.ShortOrderedData.Ends SKSharp.ShortOrderedData.Cost
  intro b
  have hEnd := shortEnd_measurable b
  have hdom : d.χ.map (SKSharp.shortOrderedEnd b) ≤ d.x.η := hGeom.dom b
  have hIm : ∀ᵐ z ∂d.χ,
      |imageMultiplier d.D (varianceMap d.D (SKSharp.shortOrderedEnd b z))| ≤ 2 := by
    have hq : ∀ᵐ q ∂(d.χ.map (SKSharp.shortOrderedEnd b)),
        |imageMultiplier d.D (varianceMap d.D q)| ≤ 2 :=
      (ae_mono hdom) (hGeom.carrier.mono fun q hq => hq.2.2.2.2.2.2)
    exact ae_of_ae_map hEnd.aemeasurable hq
  have hXbound : ∀ z : SKSharp.ShortOrderedZ, |d.X b z| ≤ 2 * d.H := fun z =>
    clippedCovarianceAt_abs_le d.D hH _ _
  have hXmeas := hcov.comp (Measurable.prodMk hEnd measurable_snd)
  have hgMeas := (hMult.comp hEnd).mul hXmeas
  have hgBound : ∀ᵐ z ∂d.χ,
      ‖imageMultiplier d.D (varianceMap d.D (SKSharp.shortOrderedEnd b z)) * d.X b z‖ ≤ 4 * d.H := by
    filter_upwards [hIm] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ 2 * (2 * d.H) := mul_le_mul hz (hXbound z) (abs_nonneg _) (by norm_num)
      _ = 4 * d.H := by ring
  have hgInt : Integrable (fun z : SKSharp.ShortOrderedZ =>
      imageMultiplier d.D (varianceMap d.D (SKSharp.shortOrderedEnd b z)) * d.X b z) d.χ :=
    Integrable.of_bound hgMeas.aestronglyMeasurable (4 * d.H) hgBound
  obtain ⟨-, -, hCorrect⟩ := hResponse d.D hρ
  have hApply := hCorrect SKSharp.ShortOrderedZ d.χ (SKSharp.shortOrderedEnd b)
    (fun z => d.X b z) hgInt
  have hgAbsBound : ∀ᵐ z ∂d.χ,
      |imageMultiplier d.D (varianceMap d.D (SKSharp.shortOrderedEnd b z)) * d.X b z| ≤ 4 * d.H := by
    filter_upwards [hgBound] with z hz
    simpa only [Real.norm_eq_abs] using hz
  have hgAbs : (∫ z, |imageMultiplier d.D (varianceMap d.D (SKSharp.shortOrderedEnd b z)) * d.X b z|
      ∂d.χ) ≤ 4 * d.H * (2 * d.x.v) := by
    calc _ ≤ ∫ _z, (4 * d.H) ∂d.χ :=
          integral_mono_ae hgInt.abs (integrable_const _) hgAbsBound
      _ = 4 * d.H * d.χ.real univ := by
          rw [integral_const, smul_eq_mul, measureReal_def]; ring
      _ ≤ 4 * d.H * (2 * d.x.v) := mul_le_mul_of_nonneg_left hsmall (by linarith)
  have hCorrAbs : (∫ z, |d.correction b z| ∂d.χ) ≤ 4 * d.H * (2 * d.x.v) / (d.D.N : ℝ) := by
    have h := hApply.2.trans (div_le_div_of_nonneg_right hgAbs hN.le)
    exact h
  have hCorrInt : Integrable (d.correction b) d.χ := hApply.1
  have hkP : (k : ℝ) ≤ ((k : ℝ) * (1 + Real.log d.x.A)) ^ 40 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkL : (k : ℝ) ≤ (k : ℝ) * (1 + Real.log d.x.A) :=
      le_mul_of_one_le_right (by linarith) hLge
    calc (k : ℝ) ≤ (k : ℝ) ^ 40 := le_self_pow₀ hk' (by norm_num)
      _ ≤ ((k : ℝ) * (1 + Real.log d.x.A)) ^ 40 :=
          pow_le_pow_left₀ (by linarith) hkL 40
  have hvP : 8 * d.x.v * s.β ^ 2 ≤ ((k : ℝ) * (1 + Real.log d.x.A)) ^ 40 := by
    have hvb : d.x.v * s.β ^ 2 ≤ s.β ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hv1
    have hexp : 8 * d.x.v * s.β ^ 2 = 8 * (d.x.v * s.β ^ 2) := by ring
    rw [hexp]
    linarith [hk8, hkP, hvb]
  have hMain : 4 * d.H * (2 * d.x.v) / (d.D.N : ℝ) ≤
      ((k : ℝ) * (1 + Real.log d.x.A)) ^ 40 * (d.H / d.x.M) := by
    have hHM : 0 ≤ d.H / d.x.M := div_nonneg hH hMpos.le
    calc 4 * d.H * (2 * d.x.v) / (d.D.N : ℝ) = 8 * d.x.v * (d.H / (d.D.N : ℝ)) := by ring
      _ ≤ 8 * d.x.v * (s.β ^ 2 * (d.H / d.x.M)) :=
          mul_le_mul_of_nonneg_left hHN (by linarith)
      _ = (8 * d.x.v * s.β ^ 2) * (d.H / d.x.M) := by ring
      _ ≤ ((k : ℝ) * (1 + Real.log d.x.A)) ^ 40 * (d.H / d.x.M) :=
          mul_le_mul_of_nonneg_right hvP hHM
  have hgoal : d.H / d.x.M ≤ d.goal := by
    have h1 : 0 ≤ d.x.r ^ 4 * d.x.A ^ (-(3/100:ℝ)) :=
      mul_nonneg (pow_nonneg hr 4) (Real.rpow_nonneg hA0 _)
    have h2 : 0 ≤ d.x.b₀ * d.H * integratedVariance d.D d.x.η :=
      mul_nonneg (mul_nonneg hb0 hH) hI
    have hdef : d.goal = d.x.r ^ 4 * d.x.A ^ (-(3/100:ℝ)) +
        d.x.b₀ * d.H * integratedVariance d.D d.x.η + d.H / d.x.M := rfl
    rw [hdef]
    linarith
  have hbud : d.budget k = ((k : ℝ) * (1 + Real.log d.x.A)) ^ 40 * d.goal := rfl
  have hPnn : 0 ≤ ((k : ℝ) * (1 + Real.log d.x.A)) ^ 40 :=
    pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) _
  refine ⟨hCorrInt, ?_⟩
  show (∫ z, |d.correction b z| ∂d.χ) ≤ d.budget k
  rw [hbud]
  calc (∫ z, |d.correction b z| ∂d.χ) ≤ 4 * d.H * (2 * d.x.v) / (d.D.N : ℝ) := hCorrAbs
    _ ≤ ((k : ℝ) * (1 + Real.log d.x.A)) ^ 40 * (d.H / d.x.M) := hMain
    _ ≤ ((k : ℝ) * (1 + Real.log d.x.A)) ^ 40 * d.goal :=
        mul_le_mul_of_nonneg_left hgoal hPnn

public theorem ShortOrderedCorrection : SKSharp.ShortOrderedCorrectionStatement := by
  intro hNorm
  obtain ⟨-, hResponse⟩ := hNorm
  intro s
  refine Filter.eventually_atTop.2 ⟨⌈8 * s.β ^ 2⌉₊ + 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk8 : 8 * s.β ^ 2 ≤ (k : ℝ) := by
    have h1 : ((⌈8 * s.β ^ 2⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans hk
    linarith [Nat.le_ceil (8 * s.β ^ 2)]
  refine Filter.Eventually.of_forall fun n d _ hGood => ?_
  exact ends_correction hResponse d k hk1 hk8 hGood

end SKSharp.Short.Proofs
