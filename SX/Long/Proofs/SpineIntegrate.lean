module
public import SX.Long.Statements.Spine

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper
open scoped Classical ENNReal

private lemma spineIntegrate_varMeasurable {D : Trial} (hc : SKSharp.WeakClock D) :
    Measurable (varianceMap D) := by
  obtain ⟨-, -, -, ⟨e, he⟩, -⟩ := hc
  have hfun : varianceMap D = fun q => e q := funext fun q => (he q).symm
  rw [hfun]
  exact e.continuous.measurable

private lemma spineIntegrate_varMono {D : Trial} (hc : SKSharp.WeakClock D) :
    Monotone (varianceMap D) := by
  obtain ⟨-, -, -, -, hmono, -⟩ := hc
  exact hmono.monotone

private lemma spineIntegrate_widthMeasurable {d : SKSharp.Long.Row}
    (hc : SKSharp.WeakClock d.D) :
    Measurable (SKSharp.Long.Spine.width d) := by
  have hv0 := spineIntegrate_varMeasurable hc
  have hv : Measurable (fun q => (varianceMap d.D q : ℝ)) :=
    measurable_subtype_coe.comp hv0
  unfold SKSharp.Long.Spine.width
  exact (hv.comp measurable_fst).sub (hv.comp measurable_snd)

private lemma spineIntegrate_widthAbs {d : SKSharp.Long.Row}
    (hc : SKSharp.WeakClock d.D) {z : SKSharp.LongList}
    (hz : SKSharp.Long.Spine.Good d z) :
    |SKSharp.Long.Spine.width d z| ≤ d.H := by
  obtain ⟨-, hle, hw, -⟩ := hz
  have hm : varianceMap d.D z.2 ≤ varianceMap d.D z.1 :=
    spineIntegrate_varMono hc hle
  have hm' : (varianceMap d.D z.2 : ℝ) ≤ (varianceMap d.D z.1 : ℝ) := by
    exact_mod_cast hm
  have hnn : (0:ℝ) ≤ SKSharp.Long.Spine.width d z := by
    unfold SKSharp.Long.Spine.width
    linarith
  rw [abs_of_nonneg hnn]
  exact hw

public theorem SpineIntegrate : SKSharp.Long.Spine.IntegrateStatement := by
  intro d t hd hb hR hW hlin
  obtain ⟨-, hF⟩ := hR
  obtain ⟨-, h16, -⟩ := hb
  have ht : (1:ℝ) ≤ t := by linarith
  have hH : 0 < d.H := hd.pos.1
  have hM : 0 < d.M := hd.pos.2.2.2.1
  have hgood : ∀ᵐ z ∂d.π, SKSharp.Long.Spine.Good d z :=
    (hd.bounds false).2.2.2.2.2
  have hfin : IsFiniteMeasure SKSharp.Long.Spine.unitLaw := ⟨by
    unfold SKSharp.Long.Spine.unitLaw
    simp⟩
  have hfinπ : IsFiniteMeasure d.π := (hd.bounds false).1

  have hI : Integrable (fun z => ∫ h, SKSharp.Long.Spine.total d false h .actual z
      ∂SKSharp.Long.Spine.unitLaw) d.π :=
    hF.integral_prod_right
  have hA : Integrable (fun z => ∫ h, ‖SKSharp.Long.Spine.total d false h .actual z‖
      ∂SKSharp.Long.Spine.unitLaw) d.π :=
    hF.integral_norm_prod_right
  have hAh : Integrable (fun h => ∫ z, ‖SKSharp.Long.Spine.total d false h .actual z‖ ∂d.π)
      SKSharp.Long.Spine.unitLaw :=
    hF.norm.integral_prod_left

  have hbound_h : ∀ᵐ h ∂SKSharp.Long.Spine.unitLaw,
      (∫ z, ‖SKSharp.Long.Spine.total d false h .actual z‖ ∂d.π) ≤ t^10 * (1 / d.M) := by
    have hIcc : ∀ᵐ h ∂SKSharp.Long.Spine.unitLaw, h ∈ Icc (0:ℝ) 1 := by
      unfold SKSharp.Long.Spine.unitLaw
      exact ae_restrict_mem measurableSet_Icc
    filter_upwards [hIcc] with h hh
    obtain ⟨-, hle⟩ := hW false h hh false
    have e1 : SKSharp.Long.Spine.law d false = d.π := rfl
    have e2 : SKSharp.Long.Spine.scale d false = 1 / d.M := rfl
    rw [e1, e2] at hle
    simpa only [Real.norm_eq_abs] using hle

  have hswap := integral_integral_swap (μ := SKSharp.Long.Spine.unitLaw) (ν := d.π)
    (f := fun h z => ‖SKSharp.Long.Spine.total d false h .actual z‖) hF.norm
  have hK1 : ∫ z, (∫ h, ‖SKSharp.Long.Spine.total d false h .actual z‖
      ∂SKSharp.Long.Spine.unitLaw) ∂d.π ≤ t^10 * (1 / d.M) := by
    rw [← hswap]
    calc ∫ h, (∫ z, ‖SKSharp.Long.Spine.total d false h .actual z‖ ∂d.π)
          ∂SKSharp.Long.Spine.unitLaw
        ≤ ∫ _h, t^10 * (1 / d.M) ∂SKSharp.Long.Spine.unitLaw :=
          integral_mono_ae hAh (integrable_const _) hbound_h
      _ = t^10 * (1 / d.M) := by
          rw [integral_const]
          have hone : SKSharp.Long.Spine.unitLaw.real univ = 1 := by
            unfold SKSharp.Long.Spine.unitLaw
            simp [Measure.real]
          rw [hone, one_smul]

  have hlinbound : ∀ᵐ z ∂d.π, |d.linear z| ≤
      d.H * (∫ h, ‖SKSharp.Long.Spine.total d false h .actual z‖ ∂SKSharp.Long.Spine.unitLaw) := by
    filter_upwards [hgood] with z hz
    obtain ⟨-, hlz⟩ := hlin z hz
    have hw := spineIntegrate_widthAbs d.hc hz
    have hIb : |∫ h, SKSharp.Long.Spine.total d false h .actual z ∂SKSharp.Long.Spine.unitLaw|
        ≤ ∫ h, ‖SKSharp.Long.Spine.total d false h .actual z‖ ∂SKSharp.Long.Spine.unitLaw := by
      have := norm_integral_le_integral_norm (μ := SKSharp.Long.Spine.unitLaw)
        (fun h => SKSharp.Long.Spine.total d false h .actual z)
      simpa only [Real.norm_eq_abs] using this
    rw [hlz, abs_mul, abs_neg]
    exact mul_le_mul hw hIb (abs_nonneg _) hH.le

  have hlinAE : AEStronglyMeasurable d.linear d.π := by
    have hg : AEStronglyMeasurable (fun z => -SKSharp.Long.Spine.width d z *
        ∫ h, SKSharp.Long.Spine.total d false h .actual z ∂SKSharp.Long.Spine.unitLaw) d.π :=
      ((spineIntegrate_widthMeasurable d.hc).neg.aestronglyMeasurable).mul
        hI.aestronglyMeasurable
    refine hg.congr ?_
    filter_upwards [hgood] with z hz
    exact (hlin z hz).2.symm
  have hlinInt : Integrable d.linear d.π := by
    refine Integrable.mono' (hA.const_mul d.H) hlinAE ?_
    filter_upwards [hlinbound] with z hz
    simpa only [Real.norm_eq_abs] using hz
  refine ⟨hlinInt, ?_⟩
  have h1 : ∫ z, |d.linear z| ∂d.π ≤
      ∫ z, d.H * (∫ h, ‖SKSharp.Long.Spine.total d false h .actual z‖
        ∂SKSharp.Long.Spine.unitLaw) ∂d.π :=
    integral_mono_ae hlinInt.abs (hA.const_mul d.H) hlinbound
  rw [integral_const_mul] at h1
  have hX : 0 ≤ t^10 * (d.H / d.M) :=
    mul_nonneg (pow_nonneg (by linarith) 10) (div_nonneg hH.le hM.le)
  have hfin2 : d.H * (t^10 * (1 / d.M)) ≤ t^11 * d.linScale := by
    unfold SKSharp.Long.Row.linScale
    calc d.H * (t^10 * (1 / d.M)) = t^10 * (d.H / d.M) := by ring
      _ ≤ t^10 * (d.H / d.M) * t := le_mul_of_one_le_right hX (by linarith)
      _ = t^11 * (d.H / d.M) := by ring
  calc ∫ z, |d.linear z| ∂d.π
      ≤ d.H * ∫ z, (∫ h, ‖SKSharp.Long.Spine.total d false h .actual z‖
          ∂SKSharp.Long.Spine.unitLaw) ∂d.π := h1
    _ ≤ d.H * (t^10 * (1 / d.M)) := mul_le_mul_of_nonneg_left hK1 hH.le
    _ ≤ t^11 * d.linScale := hfin2

end SKSharp.Long.Proofs
