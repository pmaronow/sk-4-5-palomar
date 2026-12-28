module
public import SX.Short.Statements.TiesLaw

open MeasureTheory Set Filter SKUpper SKSharp SKSharp.UpperFlank
open scoped Classical Topology

namespace SKSharp.Short.Proofs
noncomputable section

private theorem tie_abs (H Δ x : ℝ) (hH : 0 ≤ H) (h0 : 0 < Δ) (h1 : Δ ≤ H) :
    |-(H*Δ)*x| ≤ H*H*|x| := by
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hH, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hH) (abs_nonneg x)

private theorem sdiff_integrable_of_continuous (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H)
    {χ : Measure (Level × Level)} [IsFiniteMeasure χ] {w : Level → ℝ}
    (hw : Continuous w) :
    Integrable (shortCovarianceDifference D H w) χ := by
  obtain ⟨K, hK⟩ := (isCompact_univ (X := Level)).exists_bound_of_continuousOn hw.continuousOn
  have hK' : ∀ q : Level, |w q| ≤ K := fun q => by
    simpa [Real.norm_eq_abs] using hK q (mem_univ q)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK' 0)
  have hwm : Measurable w := hw.measurable
  have hc := clippedCovarianceAt_measurable D hρ H
  have e1 : ∀ z : Level × Level, shortCovarianceDifference D H w z =
      w z.2 * clippedCovarianceAt D H z.2 z.2 - w z.1 * clippedCovarianceAt D H z.1 z.2 :=
    fun z => rfl
  have hmeas : Measurable (shortCovarianceDifference D H w) := by
    have : shortCovarianceDifference D H w = fun z : Level × Level =>
        w z.2 * clippedCovarianceAt D H z.2 z.2 - w z.1 * clippedCovarianceAt D H z.1 z.2 :=
      funext e1
    rw [this]
    exact ((hwm.comp measurable_snd).mul (hc.comp (measurable_snd.prodMk measurable_snd))).sub
      ((hwm.comp measurable_fst).mul hc)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (4*K*H) (ae_of_all _ fun z => ?_)
  have hp : |w z.2| * |clippedCovarianceAt D H z.2 z.2| ≤ K*(2*H) :=
    mul_le_mul (hK' _) (clippedCovarianceAt_abs_le D hH _ _) (abs_nonneg _) hK0
  have hq : |w z.1| * |clippedCovarianceAt D H z.1 z.2| ≤ K*(2*H) :=
    mul_le_mul (hK' _) (clippedCovarianceAt_abs_le D hH _ _) (abs_nonneg _) hK0
  rw [Real.norm_eq_abs, e1 z]
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul]
  linarith [hp, hq]

public theorem ShortTiePayment : SKSharp.ShortTiePaymentStatement := by
  unfold SKSharp.ShortTiePaymentStatement
  intro d χ _ H W hH hW a b J ha hb hid
  have hρ : 0 < d.D.ρ := d.ht.1
  have hH0 : 0 ≤ H := hH.le
  obtain ⟨-, hIV, hSS, ⟨e, he⟩, -, -, -, -, -, -, -, -⟩ : WeakClock d.D := d.hc

  have hvm : varianceMap d.D = ⇑e := funext fun q => (he q).symm
  have hvmC : Continuous (varianceMap d.D) := by
    rw [hvm]
    exact e.continuous
  have hvmR : Measurable (fun q : Level => (varianceMap d.D q : ℝ)) :=
    measurable_subtype_coe.comp hvmC.measurable
  have hΔm : Measurable (fun z : Level × Level =>
      (varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ)) :=
    (hvmR.comp measurable_fst).sub (hvmR.comp measurable_snd)

  have hMult : ContinuousOn (imageMultiplier d.D) (Icc (0:ℝ) 1) := by
    have hG := FRSB.continuousOn_GammaPrime (Real.sqrt (scalarSpeed d.D))
      (Real.sqrt_pos.mpr hSS).ne' (imageProfile d.D)
    exact hG.congr fun q _ =>
      HexagonPaper.scalarVarianceK_eq_GammaPrime (scalarSpeed d.D) hSS (imageProfile d.D) q
  have hMultC : Continuous (fun q : Level => imageMultiplier d.D (varianceMap d.D q : ℝ)) :=
    hMult.comp_continuous (continuous_subtype_val.comp hvmC)
      (fun q => (varianceMap d.D q).property)
  have hgap : Continuous (multiplierGap d.D) := by
    show Continuous (fun q : Level =>
      1 - responseFactor d.D * imageMultiplier d.D (varianceMap d.D q : ℝ))
    exact continuous_const.sub (continuous_const.mul hMultC)
  have hS : Integrable (shortCovarianceDifference d.D H (multiplierGap d.D)) χ :=
    sdiff_integrable_of_continuous d.D hρ hH0 hgap

  have hfs : 0 ≤ fieldSpeed d.D.β d.D.ρ := by
    unfold fieldSpeed
    exact mul_nonneg (sq_nonneg _) hρ.le
  have hb0 : 0 ≤ blend d.D := div_nonneg hIV.le hSS.le
  have hb1 : blend d.D ≤ 1 := by
    unfold blend
    rw [div_le_one hSS]
    have hsum : scalarSpeed d.D = fieldSpeed d.D.β d.D.ρ + incidentVariance d.D := rfl
    linarith

  have hGab : ∀ᵐ z ∂χ, |-(H * ((varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ)))
      * a z| ≤ H*H*|a z| := by
    filter_upwards [hid] with z hz
    obtain ⟨⟨h0, h1⟩, -⟩ := hz
    exact tie_abs H _ (a z) hH0 h0 h1
  have hG1 : Integrable (fun z : Level × Level =>
      -(H * ((varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ))) * a z) χ := by
    refine Integrable.mono' (ha.abs.const_mul (H*H)) ?_ ?_
    · exact ((hΔm.const_mul H).neg.aestronglyMeasurable).mul ha.aestronglyMeasurable
    · exact hGab.mono fun z hz => by rw [Real.norm_eq_abs]; exact hz
  have hBint : Integrable (fun z => blend d.D * (H*W) * b z) χ := hb.const_mul _

  have hJ : Integrable J χ := by
    refine ((hS.sub hG1).sub hBint).congr ?_
    filter_upwards [hid] with z hz
    obtain ⟨-, hEq⟩ := hz
    simp only [Pi.sub_apply]
    rw [hEq]
    ring
  refine ⟨hJ, ?_⟩

  have hcongr : (∫ z, shortCovarianceDifference d.D H (multiplierGap d.D) z ∂χ)
      = ∫ z, (-(H * ((varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ))) * a z
          + blend d.D * (H*W) * b z + J z) ∂χ := by
    apply integral_congr_ae
    filter_upwards [hid] with z hz
    obtain ⟨-, hEq⟩ := hz
    exact hEq
  have hGB : Integrable (fun z : Level × Level =>
      -(H * ((varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ))) * a z
        + blend d.D * (H*W) * b z) χ := hG1.add hBint
  have hsplit : (∫ z, shortCovarianceDifference d.D H (multiplierGap d.D) z ∂χ)
      = (∫ z, -(H * ((varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ))) * a z ∂χ)
        + (∫ z, blend d.D * (H*W) * b z ∂χ) + ∫ z, J z ∂χ := by
    rw [hcongr, integral_add hGB hJ, integral_add hG1 hBint]

  have hGA : (∫ z, -(H * ((varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ))) * a z ∂χ)
      ≤ H*(H*listAbs χ a) := by
    have hm := integral_mono_ae hG1 (ha.abs.const_mul (H*H))
      (hGab.mono fun z hz => (le_abs_self _).trans hz)
    rw [integral_const_mul] at hm
    calc _ ≤ H*H*∫ z, |a z| ∂χ := hm
      _ = H*(H*listAbs χ a) := by unfold listAbs; ring

  have hBb : (∫ z, blend d.D * (H*W) * b z ∂χ) ≤ H*W*listAbs χ b := by
    rw [integral_const_mul]
    have hb1' : ∫ z, b z ∂χ ≤ ∫ z, |b z| ∂χ :=
      integral_mono hb hb.abs (fun z => le_abs_self _)
    have hL : 0 ≤ ∫ z, |b z| ∂χ := integral_nonneg fun z => abs_nonneg _
    have hHW : 0 ≤ H*W := mul_nonneg hH0 hW.le
    have hk : 0 ≤ blend d.D * (H*W) := mul_nonneg hb0 hHW
    show blend d.D * (H*W) * ∫ z, b z ∂χ ≤ H*W*∫ z, |b z| ∂χ
    nlinarith [mul_le_mul_of_nonneg_left hb1' hk, mul_nonneg (mul_nonneg hHW hL) (sub_nonneg.2 hb1)]
  rw [hsplit]
  linarith [hGA, hBb]

end
end SKSharp.Short.Proofs
