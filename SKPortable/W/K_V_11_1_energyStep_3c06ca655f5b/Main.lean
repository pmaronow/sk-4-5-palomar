module

public import SKPortable.Martingales

@[expose] public section

open MeasureTheory
open scoped MeasureTheory

private theorem integral_norm_sq_eq_L2_norm_sq
    {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : Ω →₂[μ] H) :
    (∫ ω, ‖f ω‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  calc
    (∫ ω, ‖f ω‖ ^ 2 ∂μ) = ∫ ω, inner ℝ (f ω) (f ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [real_inner_self_eq_norm_sq]
    _ = inner ℝ f f := by rw [L2.inner_def]
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

theorem SKPortable.W.K_V_11_1_energyStep_3c06ca655f5b.main :
    SKPortable.ConditionalEnergyIncrementStatement := by
  intro Ω m μ hμ H _ _ _ G F' Y hGF hFm hY
  let y : Ω →₂[μ] H := hY.toLp Y
  let pF : Ω →₂[μ] H := condExpL2 H ℝ hFm y
  let pG : Ω →₂[μ] H := condExpL2 H ℝ (hGF.trans hFm) y
  have hpGmeasG : AEStronglyMeasurable[G] (pG : Ω → H) μ := by
    exact aestronglyMeasurable_condExpL2 (hGF.trans hFm) y
  have hpGmeasF : AEStronglyMeasurable[F'] (pG : Ω → H) μ :=
    hpGmeasG.mono hGF
  have hFinner : inner ℝ pF pG = inner ℝ y pG :=
    inner_condExpL2_eq_inner_fun hFm y pG hpGmeasF
  have hGinner : inner ℝ pG pG = inner ℝ y pG :=
    inner_condExpL2_eq_inner_fun (hGF.trans hFm) y pG hpGmeasG
  have horth : inner ℝ (pF - pG) pG = 0 := by
    rw [inner_sub_left, hFinner, hGinner]
    ring
  have hpyth : ‖pF‖ ^ 2 = ‖pF - pG‖ ^ 2 + ‖pG‖ ^ 2 := by
    have h := norm_add_sq_real (pF - pG) pG
    rw [sub_add_cancel] at h
    rw [horth] at h
    nlinarith
  have hFae : (pF : Ω → H) =ᵐ[μ] μ[Y | F'] := by
    exact hY.condExpL2_ae_eq_condExp hFm
  have hGae : (pG : Ω → H) =ᵐ[μ] μ[Y | G] := by
    exact hY.condExpL2_ae_eq_condExp (hGF.trans hFm)
  have hDae : (pF - pG : Ω →₂[μ] H) =ᵐ[μ]
      fun ω => μ[Y | F'] ω - μ[Y | G] ω := by
    filter_upwards [Lp.coeFn_sub pF pG, hFae, hGae] with ω hsub hF hG
    calc
      (pF - pG : Ω →₂[μ] H) ω = (pF : Ω → H) ω - (pG : Ω → H) ω := hsub
      _ = μ[Y | F'] ω - μ[Y | G] ω := by rw [hF, hG]
  have hFint : (∫ ω, ‖μ[Y | F'] ω‖ ^ 2 ∂μ) = ‖pF‖ ^ 2 := by
    calc
      (∫ ω, ‖μ[Y | F'] ω‖ ^ 2 ∂μ) = ∫ ω, ‖pF ω‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hFae] with ω hω
        simp [hω]
      _ = ‖pF‖ ^ 2 := @integral_norm_sq_eq_L2_norm_sq Ω H m μ _ _ _ pF
  have hGint : (∫ ω, ‖μ[Y | G] ω‖ ^ 2 ∂μ) = ‖pG‖ ^ 2 := by
    calc
      (∫ ω, ‖μ[Y | G] ω‖ ^ 2 ∂μ) = ∫ ω, ‖pG ω‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hGae] with ω hω
        simp [hω]
      _ = ‖pG‖ ^ 2 := @integral_norm_sq_eq_L2_norm_sq Ω H m μ _ _ _ pG
  have hDint :
      (∫ ω, ‖μ[Y | F'] ω - μ[Y | G] ω‖ ^ 2 ∂μ) = ‖pF - pG‖ ^ 2 := by
    calc
      (∫ ω, ‖μ[Y | F'] ω - μ[Y | G] ω‖ ^ 2 ∂μ) =
          ∫ ω, ‖(pF - pG) ω‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hDae] with ω hω
        rw [← hω]
      _ = ‖pF - pG‖ ^ 2 := @integral_norm_sq_eq_L2_norm_sq Ω H m μ _ _ _ (pF - pG)
  calc
    (∫ ω, ‖μ[Y | F'] ω - μ[Y | G] ω‖ ^ 2 ∂μ) = ‖pF - pG‖ ^ 2 := hDint
    _ = ‖pF‖ ^ 2 - ‖pG‖ ^ 2 := by linarith [hpyth]
    _ = (∫ ω, ‖μ[Y | F'] ω‖ ^ 2 ∂μ) -
        (∫ ω, ‖μ[Y | G] ω‖ ^ 2 ∂μ) := by rw [← hFint, ← hGint]
