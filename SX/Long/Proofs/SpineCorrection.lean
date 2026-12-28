module
public import SX.Long.Statements.SpineReadout
public import ULongRecovery
public import UShortRecover

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper
open SKSharp.UpperFlank
open scoped Classical ENNReal

private theorem imageMultiplier_comp_measurable (D : Trial)
    (clock : VarianceClockGeometry D) :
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

private theorem responseFactor_bound (D : Trial) (hρ : 0 < D.ρ)
    (hρ1 : D.ρ ≤ 1) : 0 ≤ responseFactor D ∧ responseFactor D ≤ 1 - D.ρ := by
  let n : ℝ := D.N
  let x : ℝ := (n - 1) / n
  have hn : 0 < n := by dsimp [n]; exact Nat.cast_pos.mpr D.positiveSize
  have hn1 : (1 : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt D.positiveSize))
  have hx : x ∈ Icc (0 : ℝ) 1 := by
    dsimp [x]
    constructor
    · exact div_nonneg (by linarith) hn.le
    · exact (div_le_one₀ hn).2 (by linarith)
  have ha : incidentVariance D = D.β ^ 2 * (1 - D.ρ) * x := by
    dsimp [x, n]
    unfold incidentVariance oldTime
    ring
  have hd : scalarSpeed D = D.β ^ 2 * (D.ρ + x * (1 - D.ρ)) := by
    unfold scalarSpeed
    rw [fieldSpeed, ha]
    dsimp [x, n]
    ring
  have hdpos : 0 < scalarSpeed D := by
    rw [hd]
    apply mul_pos (sq_pos_of_pos D.positiveBeta)
    have hx0 := hx.1
    have hρ0 := hρ.le
    have hρ1' : 0 ≤ 1 - D.ρ := by linarith
    positivity
  have ha0 : 0 ≤ incidentVariance D := by rw [ha]; positivity
  have hratio : incidentVariance D / scalarSpeed D ≤ 1 - D.ρ := by
    apply (div_le_iff₀ hdpos).2
    rw [ha, hd]
    have hprod : 0 ≤ D.β ^ 2 * (1 - D.ρ) * D.ρ * (1 - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hρ.le)
        (sub_nonneg.mpr hx.2)
    nlinarith only [hprod]
  have hEq : responseFactor D = x * (incidentVariance D / scalarSpeed D) := by
    unfold responseFactor
    dsimp [x, n]
    ring
  constructor
  · rw [hEq]
    exact mul_nonneg hx.1 (div_nonneg ha0 hdpos.le)
  · rw [hEq]
    exact (mul_le_mul hx.2 hratio (div_nonneg ha0 hdpos.le) (by linarith)).trans_eq (by ring)

private theorem multiplierGap_abs_le_two_of_near (D : Trial) (q : Level)
    (hρ1 : D.ρ ≤ 1) (hRF : 0 ≤ responseFactor D ∧ responseFactor D ≤ 1 - D.ρ)
    (hnear : |imageMultiplier D (varianceMap D q) - 1| ≤ D.ρ / 4) :
    |multiplierGap D q| ≤ 2 := by
  have hnear' := abs_le.mp hnear
  have hm0 : 0 ≤ imageMultiplier D (varianceMap D q) := by
    nlinarith only [hnear'.1, hρ1]
  have hm1 : imageMultiplier D (varianceMap D q) ≤ 1 + D.ρ / 4 := by
    linarith only [hnear'.2]
  have hp0 : 0 ≤ responseFactor D * imageMultiplier D (varianceMap D q) :=
    mul_nonneg hRF.1 hm0
  have hp1 : responseFactor D * imageMultiplier D (varianceMap D q) ≤ 1 := by
    have h₁ := mul_le_mul hRF.2 hm1 hm0 (by linarith)
    have h₂ : (1 - D.ρ) * (1 + D.ρ / 4) ≤ 1 := by
      nlinarith [sq_nonneg D.ρ]
    exact h₁.trans h₂
  change |1 - responseFactor D * imageMultiplier D (varianceMap D q)| ≤ 2
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - responseFactor D * imageMultiplier D (varianceMap D q))]
  linarith

set_option maxHeartbeats 600000 in
private theorem shortDifference_integrable {D : Trial} {H : ℝ}
    {μ : Measure (Level × Level)} [IsFiniteMeasure μ] (hρ : 0 < D.ρ)
    (hH : 0 ≤ H) {w : Level → ℝ} (hw : Measurable w)
    (hW : ∀ᵐ z ∂μ, |w z.1| ≤ 2 ∧ |w z.2| ≤ 2) :
    Integrable (shortCovarianceDifference D H w) μ := by
  let cov : Level × Level → ℝ := fun z => clippedCovarianceAt D H z.1 z.2
  let diagMap : Level × Level → Level × Level := fun z => (z.2, z.2)
  have hCov : Measurable cov := clippedCovarianceAt_measurable D hρ H
  have hDiag : Measurable diagMap := measurable_snd.prodMk measurable_snd
  have hm : Measurable (fun z : Level × Level => w z.2 * cov (diagMap z) - w z.1 * cov z) :=
    ((hw.comp measurable_snd).mul (hCov.comp hDiag)).sub ((hw.comp measurable_fst).mul hCov)
  refine Integrable.of_bound hm.aestronglyMeasurable (8 * H)
    (hW.mono fun z hz => ?_)
  rw [Real.norm_eq_abs, shortCovarianceDifference, shortOrderedCovariance]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul hz.2 (clippedCovarianceAt_abs_le D hH z.2 z.2)
    (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hz.1 (clippedCovarianceAt_abs_le D hH z.1 z.2)
    (abs_nonneg _) (by norm_num)
  linarith

set_option maxHeartbeats 600000 in
private theorem correction_price (d : SKSharp.Long.Row) (hρ : 0 < d.D.ρ)
    (hρ1 : d.D.ρ ≤ 1) (hH : 0 ≤ d.H)
    {μ : Measure SKSharp.LongList} [IsFiniteMeasure μ]
    (hGood : ∀ᵐ z ∂μ, SKSharp.Long.Spine.Good d z)
    (hMass : μ.real univ ≤ 1)
    (hMult : Measurable (fun q : Level => imageMultiplier d.D (varianceMap d.D q)))
    (hResponse : SKSharp.ResponseCorrectionStatement) :
    Integrable
      (fun z => (multiplierGap d.D z.1 - SKSharp.oneSpinGap d.D z.1) *
        clippedCovarianceAt d.D d.H z.1 z.2) μ ∧
      (∫ z, |(multiplierGap d.D z.1 - SKSharp.oneSpinGap d.D z.1) *
        clippedCovarianceAt d.D d.H z.1 z.2| ∂μ) ≤ 4 * d.H / (d.D.N : ℝ) := by
  obtain ⟨_, _, hCorrect⟩ := hResponse d.D hρ
  let f : SKSharp.LongList → ℝ := fun z => clippedCovarianceAt d.D d.H z.1 z.2
  let g : SKSharp.LongList → ℝ := fun z =>
    imageMultiplier d.D (varianceMap d.D z.1) * f z
  have hgMeas : Measurable g := (hMult.comp measurable_fst).mul
    (clippedCovarianceAt_measurable d.D hρ d.H)
  have hgBound : ∀ᵐ z ∂μ, ‖g z‖ ≤ 4 * d.H := hGood.mono fun z hz => by
    have hnear := (hz.2.2.2 z.1 (by simp)).2
    have hnear' := abs_le.mp hnear
    have hm0 : 0 ≤ imageMultiplier d.D (varianceMap d.D z.1) := by
      nlinarith only [hnear'.1, hρ1]
    have hm1 : imageMultiplier d.D (varianceMap d.D z.1) ≤ 2 := by
      linarith only [hnear'.2, hρ1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm0]
    calc
      imageMultiplier d.D (varianceMap d.D z.1) * |f z| ≤ 2 * (2 * d.H) :=
        mul_le_mul hm1 (clippedCovarianceAt_abs_le d.D hH z.1 z.2)
          (abs_nonneg _) (by norm_num)
      _ = 4 * d.H := by ring
  have hgInt : Integrable g μ := Integrable.of_bound hgMeas.aestronglyMeasurable
    (4 * d.H) hgBound
  have hApply := hCorrect SKSharp.LongList μ Prod.fst f hgInt
  have hConst : (∫ z, (4 * d.H) ∂μ) = 4 * d.H * μ.real univ := by
    rw [integral_const, smul_eq_mul, measureReal_def]
    ring
  have hgAbsBound : ∀ᵐ z ∂μ, |g z| ≤ 4 * d.H := by
    filter_upwards [hgBound] with z hz
    simpa only [Real.norm_eq_abs] using hz
  have hgAbs : (∫ z, |g z| ∂μ) ≤ 4 * d.H := by
    calc
      _ ≤ ∫ _z, (4 * d.H) ∂μ := integral_mono_ae hgInt.abs (integrable_const _) hgAbsBound
      _ = 4 * d.H * μ.real univ := hConst
      _ ≤ 4 * d.H := mul_le_of_le_one_right (by positivity) hMass
  have hPrice :
      (∫ z, |(multiplierGap d.D z.1 - SKSharp.oneSpinGap d.D z.1) *
        clippedCovarianceAt d.D d.H z.1 z.2| ∂μ) ≤ 4 * d.H / (d.D.N : ℝ) := by
    have hN : 0 ≤ (d.D.N : ℝ) := Nat.cast_nonneg _
    have h := hApply.2.trans (div_le_div_of_nonneg_right hgAbs hN)
    simpa only [f] using h
  have hCorr : Integrable
      (fun z => (multiplierGap d.D z.1 - SKSharp.oneSpinGap d.D z.1) *
        clippedCovarianceAt d.D d.H z.1 z.2) μ := by
    simpa only [f] using hApply.1
  exact ⟨hCorr, hPrice⟩

set_option maxHeartbeats 600000 in
public theorem SpineCorrection : SKSharp.Long.Spine.CorrectionStatement := by
  intro hNorm d hData
  rcases hNorm with ⟨_, hResponse⟩
  have hρ : 0 < d.D.ρ := d.ht.1
  have hρ1 : d.D.ρ ≤ 1 := d.ht.2.le
  rcases hData.pos with ⟨hHpos, _, _, hMpos, _, _⟩
  have hH : 0 ≤ d.H := hHpos.le
  have hRF := responseFactor_bound d.D hρ hρ1
  have hGapMeas := SKSharp.UpperFlank.longGap_measurable d.D d.geo.clock
  have hMult := imageMultiplier_comp_measurable d.D d.geo.clock
  rcases hData.bounds false with ⟨hFin, hMassOne, _, _, _, hGood⟩
  let : IsFiniteMeasure d.π := hFin
  have hGoodπ : ∀ᵐ z ∂d.π, SKSharp.Long.Spine.Good d z := by
    simpa [SKSharp.Long.Spine.law] using hGood
  have hGapWeight : ∀ᵐ z ∂d.π,
      |multiplierGap d.D z.1| ≤ 2 ∧ |multiplierGap d.D z.2| ≤ 2 := hGood.mono fun z hz => by
    have h₁ := hz.2.2.2 z.1 (by simp)
    have h₂ := hz.2.2.2 z.2 (by simp)
    exact ⟨multiplierGap_abs_le_two_of_near d.D z.1 hρ1 hRF h₁.2,
      multiplierGap_abs_le_two_of_near d.D z.2 hρ1 hRF h₂.2⟩
  have hIntegrable : Integrable
      (shortCovarianceDifference d.D d.H (multiplierGap d.D)) d.π :=
    shortDifference_integrable hρ hH hGapMeas hGapWeight
  rcases hData.bounds true with ⟨hFinDiag, hMassDiag, _, _, _, hGoodDiag⟩
  let : IsFiniteMeasure (d.π.map SKSharp.Long.diag) := hFinDiag
  have hGoodDiag' : ∀ᵐ z ∂(d.π.map SKSharp.Long.diag), SKSharp.Long.Spine.Good d z := by
    simpa [SKSharp.Long.Spine.law] using hGoodDiag
  have hCorrπraw := correction_price d hρ hρ1 hH hGoodπ hMassOne hMult hResponse
  have hCorrDiagRaw := correction_price d hρ hρ1 hH hGoodDiag' hMassDiag hMult hResponse
  have hDiagMeas : Measurable SKSharp.Long.diag := measurable_snd.prodMk measurable_snd
  have hCorrπ : Integrable d.corr d.π := by
    unfold SKSharp.Long.Row.corr
    exact hCorrπraw.1
  have hCorrMap : Integrable d.corr (d.π.map SKSharp.Long.diag) := by
    unfold SKSharp.Long.Row.corr
    exact hCorrDiagRaw.1
  have hCorrπPrice : (∫ z, |d.corr z| ∂d.π) ≤ 4 * d.H / (d.D.N : ℝ) := by
    simpa only [SKSharp.Long.Row.corr] using hCorrπraw.2
  have hCorrDiagPrice :
      (∫ z, |d.corr z| ∂(d.π.map SKSharp.Long.diag)) ≤ 4 * d.H / (d.D.N : ℝ) := by
    simpa only [SKSharp.Long.Row.corr] using hCorrDiagRaw.2
  have hCorrComp : Integrable (fun z => d.corr (SKSharp.Long.diag z)) d.π :=
    hCorrMap.comp_measurable hDiagMeas
  have hCorrDiff : Integrable (SKSharp.Long.diff d.corr) d.π := by
    change Integrable (fun z => d.corr (SKSharp.Long.diag z) - d.corr z) d.π
    exact hCorrComp.sub hCorrπ
  have hDiagPrice : (∫ z, |d.corr (SKSharp.Long.diag z)| ∂d.π) ≤
      4 * d.H / (d.D.N : ℝ) := by
    calc
      _ = ∫ z, |d.corr z| ∂(d.π.map SKSharp.Long.diag) :=
        (integral_map hDiagMeas.aemeasurable hCorrMap.abs.aestronglyMeasurable).symm
      _ ≤ 4 * d.H / (d.D.N : ℝ) := hCorrDiagPrice
  have hDiffPrice : (∫ z, |SKSharp.Long.diff d.corr z| ∂d.π) ≤ 8 * d.H / (d.D.N : ℝ) := by
    change (∫ z, |d.corr (SKSharp.Long.diag z) - d.corr z| ∂d.π) ≤ _
    calc
      _ ≤ ∫ z, (|d.corr (SKSharp.Long.diag z)| + |d.corr z|) ∂d.π := by
        apply integral_mono hCorrDiff.abs (hCorrComp.abs.add hCorrπ.abs)
        intro z
        simpa [SKSharp.Long.diff] using
          (abs_sub (d.corr (SKSharp.Long.diag z)) (d.corr z))
      _ = (∫ z, |d.corr (SKSharp.Long.diag z)| ∂d.π) +
          (∫ z, |d.corr z| ∂d.π) := integral_add hCorrComp.abs hCorrπ.abs
      _ ≤ 4 * d.H / (d.D.N : ℝ) + 4 * d.H / (d.D.N : ℝ) :=
        add_le_add hDiagPrice hCorrπPrice
      _ = 8 * d.H / (d.D.N : ℝ) := by ring
  have hNpos : 0 < (d.D.N : ℝ) := Nat.cast_pos.mpr d.D.positiveSize
  have hBetaSq : 0 ≤ d.β ^ 2 := sq_nonneg _
  have hMUpper : d.M ≤ (d.D.N : ℝ) * d.β ^ 2 := by
    change clockMass d.D.N d.D.β d.D.ρ ≤ (d.D.N : ℝ) * d.β ^ 2
    rw [clockMass, fieldSpeed, d.hDB]
    calc
      (d.D.N : ℝ) * (d.β ^ 2 * d.D.ρ) ≤ (d.D.N : ℝ) * (d.β ^ 2 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left d.ht.2.le hBetaSq) (Nat.cast_nonneg _)
      _ = (d.D.N : ℝ) * d.β ^ 2 := by ring
  have hInv : (d.D.N : ℝ)⁻¹ ≤ d.β ^ 2 / d.M := by
    rw [← one_div]
    apply (div_le_div_iff₀ hNpos hMpos).2
    nlinarith only [hMUpper]
  have hScaled : d.H / (d.D.N : ℝ) ≤ d.β ^ 2 * (d.H / d.M) := by
    calc
      _ = d.H * (d.D.N : ℝ)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ d.H * (d.β ^ 2 / d.M) := mul_le_mul_of_nonneg_left hInv hH
      _ = d.β ^ 2 * (d.H / d.M) := by ring
  have hPaid : SKSharp.Long.Paid d.π (SKSharp.Long.diff d.corr)
      (8 * d.β ^ 2 * d.restScale) := by
    constructor
    · exact hCorrDiff
    · calc
        (∫ z, |SKSharp.Long.diff d.corr z| ∂d.π) ≤ 8 * d.H / (d.D.N : ℝ) := hDiffPrice
        _ ≤ 8 * (d.β ^ 2 * (d.H / d.M)) := by
          calc
            _ = 8 * (d.H / (d.D.N : ℝ)) := by ring
            _ ≤ 8 * (d.β ^ 2 * (d.H / d.M)) :=
              mul_le_mul_of_nonneg_left hScaled (by norm_num)
        _ ≤ 8 * (d.β ^ 2 * d.restScale) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hData.rest hBetaSq)
            (by norm_num)
        _ = 8 * d.β ^ 2 * d.restScale := by ring
  exact ⟨hIntegrable, hPaid⟩

end SKSharp.Long.Proofs
