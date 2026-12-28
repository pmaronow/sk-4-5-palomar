module
public import SX.Lower.Statements.MeanOff

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup SKSharp.UpperFlank

section Abstract

private theorem meanE_condExp_aesm {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) (hm : m ≤ mΩ) :
    AEStronglyMeasurable (μ[F|m]) μ :=
  ((stronglyMeasurable_condExp : StronglyMeasurable[m] (μ[F|m])).mono hm).aestronglyMeasurable

private theorem meanE_condExp_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {F : Ω → ℝ} {R : NNReal}
    (hR : ∀ x, ‖F x‖ ≤ (R : ℝ)) : ∀ᵐ x ∂μ, ‖μ[F|m] x‖ ≤ (R : ℝ) := by
  have hb : ∀ᵐ x ∂μ, |F x| ≤ (R : ℝ) :=
    .of_forall fun x => by simpa only [Real.norm_eq_abs] using hR x
  filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := m) (μ := μ) (R := (R : ℝ)) (f := F) hb]
    with x hx
  simpa only [Real.norm_eq_abs] using hx

private theorem meanE_integrable_mul {Ω : Type*} {m m' : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {F : Ω → ℝ} {R : NNReal}
    (hR : ∀ x, ‖F x‖ ≤ (R : ℝ)) (hm : m ≤ mΩ) :
    Integrable (fun x => μ[F|m] x * μ[F|m'] x) μ :=
  (integrable_condExp : Integrable (μ[F|m']) μ).bdd_mul
    (meanE_condExp_aesm μ F hm) (meanE_condExp_bound μ hR)

private theorem meanE_orth {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) {F Y : Ω → ℝ} (hF : Measurable F)
    {C K : ℝ} (hFb : ∀ x, ‖F x‖ ≤ C) (hY : StronglyMeasurable[m] Y)
    (hYb : ∀ᵐ x ∂μ, ‖Y x‖ ≤ K) :
    ∫ x, Y x * F x ∂μ = ∫ x, Y x * (μ[F|m]) x ∂μ := by
  have hFi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable C (.of_forall hFb)
  have hYm : AEStronglyMeasurable Y μ := (hY.mono hm).aestronglyMeasurable
  have hYF : Integrable (Y * F) μ := hFi.bdd_mul hYm hYb
  have h1 : μ[Y * F|m] =ᵐ[μ] Y * μ[F|m] := condExp_mul_of_stronglyMeasurable_left hY hYF hFi
  calc ∫ x, Y x * F x ∂μ = ∫ x, (μ[Y * F|m]) x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, (Y * μ[F|m]) x ∂μ := integral_congr_ae h1
    _ = ∫ x, Y x * (μ[F|m]) x ∂μ := rfl

private theorem meanE_identity {Ω : Type*} {m1 m2 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (h12 : m1 ≤ m2)
    (h2 : m2 ≤ mΩ) {F : Ω → ℝ} (hF : Measurable F) {R : NNReal}
    (hR : ∀ x, ‖F x‖ ≤ (R : ℝ)) :
    ∫ x, (μ[F|m2] x) ^ 2 ∂μ =
      ∫ x, (μ[F|m2] x - μ[F|m1] x) ^ 2 ∂μ + ∫ x, (μ[F|m1] x) ^ 2 ∂μ := by
  have h1 : m1 ≤ mΩ := h12.trans h2
  have hs1 : StronglyMeasurable[m2] (μ[F|m1]) :=
    (stronglyMeasurable_condExp : StronglyMeasurable[m1] (μ[F|m1])).mono h12
  have hcross : ∫ x, μ[F|m1] x * μ[F|m2] x ∂μ = ∫ x, μ[F|m1] x * μ[F|m1] x ∂μ := by
    have e1 := meanE_orth μ h2 hF hR hs1 (meanE_condExp_bound (m := m1) μ hR)
    have e2 := meanE_orth μ h1 hF hR
      (stronglyMeasurable_condExp : StronglyMeasurable[m1] (μ[F|m1]))
      (meanE_condExp_bound (m := m1) μ hR)
    exact e1.symm.trans e2
  have hA : ∫ x, (μ[F|m2] x) ^ 2 ∂μ = ∫ x, μ[F|m2] x * μ[F|m2] x ∂μ :=
    integral_congr_ae (.of_forall fun x => sq _)
  have hB : ∫ x, (μ[F|m1] x) ^ 2 ∂μ = ∫ x, μ[F|m1] x * μ[F|m1] x ∂μ :=
    integral_congr_ae (.of_forall fun x => sq _)
  have hC : ∫ x, (μ[F|m2] x - μ[F|m1] x) ^ 2 ∂μ =
      ∫ x, (μ[F|m2] x * μ[F|m2] x - 2 * (μ[F|m1] x * μ[F|m2] x) + μ[F|m1] x * μ[F|m1] x) ∂μ :=
    integral_congr_ae (.of_forall fun x => by ring)
  have hI : Integrable (fun x => μ[F|m2] x * μ[F|m2] x - 2 * (μ[F|m1] x * μ[F|m2] x)) μ :=
    (meanE_integrable_mul μ hR h2).sub ((meanE_integrable_mul μ hR h1).const_mul 2)
  have hJ : Integrable (fun x => μ[F|m1] x * μ[F|m1] x) μ := meanE_integrable_mul μ hR h1
  have e_add : ∫ x, (μ[F|m2] x * μ[F|m2] x - 2 * (μ[F|m1] x * μ[F|m2] x) + μ[F|m1] x * μ[F|m1] x) ∂μ
      = ∫ x, (μ[F|m2] x * μ[F|m2] x - 2 * (μ[F|m1] x * μ[F|m2] x)) ∂μ
        + ∫ x, μ[F|m1] x * μ[F|m1] x ∂μ :=
    integral_add hI hJ
  have e_sub : ∫ x, (μ[F|m2] x * μ[F|m2] x - 2 * (μ[F|m1] x * μ[F|m2] x)) ∂μ
      = ∫ x, μ[F|m2] x * μ[F|m2] x ∂μ - 2 * ∫ x, μ[F|m1] x * μ[F|m2] x ∂μ := by
    rw [integral_sub (meanE_integrable_mul μ hR h2) ((meanE_integrable_mul μ hR h1).const_mul 2),
      integral_const_mul]
  rw [hA, hB, hC, e_add, e_sub, hcross]
  ring

end Abstract

section Trial

private instance meanE_prob (D : Trial) : IsProbabilityMeasure (SKSharp.Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  unfold SKSharp.Path.law
  infer_instance

private theorem meanE_fluct_meas (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (z : Level) :
    Measurable (Moving.fluctuation D z) :=
  Measurable.of_uncurry_left (Moving.fluctuation_meas hN ht)

private theorem meanE_fluct_bound (D : Trial) (z : Level) (ω : SKSharp.Path.Point D) :
    ‖Moving.fluctuation D z ω‖ ≤ ((8 : NNReal) : ℝ) := by
  have hY := abs_le.mp (SKSharp.Path.Y_bound D z ω)
  have hX := abs_le.mp (SKSharp.Path.xi_bound D z ω)
  have h8 : ((8 : NNReal) : ℝ) = 8 := by norm_num
  rw [h8, Real.norm_eq_abs, Moving.fluctuation_eq, abs_le]
  constructor <;> linarith [hY.1, hY.2, hX.1, hX.2]

private theorem meanE_fluct_sq (D : Trial) (z : Level) :
    ∫ ω, (Moving.fluctuation D z ω) ^ 2 ∂SKSharp.Path.law D = varianceIntegrand D z := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  have hm : Measurable (fun s : Sample D => (centeredSelf D z s) ^ 2) :=
    (((QuantitativeFollowup.measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D) z).sub measurable_const)).pow_const 2
  exact SKSharp.Energy.integral_measure_completion (physicalLaw D)
    (fun s => (centeredSelf D z s) ^ 2) hm

private theorem meanE_pot_eq (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {z p : Level}
    (hp : p ≤ z) :
    ∫ ω, (Moving.forecast hN ht p z ω) ^ 2 ∂SKSharp.Path.law D =
      ∫ ω, ((SKSharp.Path.law D)[Moving.fluctuation D z | SKSharp.Path.past D p] ω) ^ 2
        ∂SKSharp.Path.law D := by
  refine integral_congr_ae ?_
  filter_upwards [Moving.forecast_ae hN ht hp] with ω hω
  rw [hω]

private theorem meanE_pot_mono (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {z p1 p2 : Level}
    (h1 : p1 ≤ p2) (h2 : p2 ≤ z) :
    ∫ ω, (Moving.forecast hN ht p1 z ω) ^ 2 ∂SKSharp.Path.law D ≤
      ∫ ω, (Moving.forecast hN ht p2 z ω) ^ 2 ∂SKSharp.Path.law D := by
  rw [meanE_pot_eq D hN ht (h1.trans h2), meanE_pot_eq D hN ht h2]
  have hid := meanE_identity (SKSharp.Path.law D) (SKSharp.Path.pastMono D h1)
    (SKSharp.Path.pastLe hN ht p2) (meanE_fluct_meas D hN ht z) (R := 8)
    (fun ω => meanE_fluct_bound D z ω)
  have hnn : 0 ≤ ∫ ω, ((SKSharp.Path.law D)[Moving.fluctuation D z | SKSharp.Path.past D p2] ω -
      (SKSharp.Path.law D)[Moving.fluctuation D z | SKSharp.Path.past D p1] ω) ^ 2
        ∂SKSharp.Path.law D :=
    integral_nonneg fun _ => sq_nonneg _
  linarith

private theorem meanE_pot_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (z q : Level) :
    ∫ ω, (Moving.forecast hN ht (min q z) z ω) ^ 2 ∂SKSharp.Path.law D ≤
      varianceIntegrand D z := by
  have hmin : min q z ≤ z := min_le_right q z
  rw [meanE_pot_eq D hN ht hmin]
  have hid := meanE_identity (SKSharp.Path.law D) (SKSharp.Path.pastLe hN ht (min q z))
    (le_refl _) (meanE_fluct_meas D hN ht z) (R := 8) (fun ω => meanE_fluct_bound D z ω)
  have hcond : (SKSharp.Path.law D)[Moving.fluctuation D z |
      (inferInstance : MeasurableSpace (SKSharp.Path.Point D))] = Moving.fluctuation D z :=
    condExp_of_stronglyMeasurable le_rfl (meanE_fluct_meas D hN ht z).stronglyMeasurable
      (Integrable.of_bound (meanE_fluct_meas D hN ht z).aestronglyMeasurable ((8 : NNReal) : ℝ)
        (.of_forall fun ω => meanE_fluct_bound D z ω))
  rw [hcond] at hid
  have hnn : 0 ≤ ∫ ω, (Moving.fluctuation D z ω - (SKSharp.Path.law D)[Moving.fluctuation D z |
      SKSharp.Path.past D (min q z)] ω) ^ 2 ∂SKSharp.Path.law D :=
    integral_nonneg fun _ => sq_nonneg _
  linarith [meanE_fluct_sq D z]

private theorem meanE_clk_zero (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (z q : Level)
    (hq : q ≤ z) : exteriorEnergyClock D hN ht z q = 0 := by
  show exteriorResidualEnergy D z z - exteriorResidualEnergy D z (max z q) = 0
  rw [max_eq_left hq, sub_self]

private theorem meanE_clk_nonneg (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (z q : Level) :
    0 ≤ exteriorEnergyClock D hN ht z q := by
  have h := (exteriorEnergyClock D hN ht z).mono (bot_le : (⊥ : Level) ≤ q)
  have h0 : exteriorEnergyClock D hN ht z ⊥ = 0 := meanE_clk_zero D hN ht z ⊥ bot_le
  linarith

private theorem meanE_clk_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (z q : Level) :
    exteriorEnergyClock D hN ht z q ≤ physicalThermalSquare D z := by
  have h1 := (exteriorEnergyClock D hN ht z).mono (le_top : q ≤ ⊤)
  have h2 := Moving.variation_mass (exteriorEnergyClock D hN ht z)
  have h3 := exteriorEnergyClock_mass D hN ht z
  have h0 : exteriorEnergyClock D hN ht z ⊥ = 0 := meanE_clk_zero D hN ht z ⊥ bot_le
  linarith

private theorem meanE_main (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    SKSharp.Low.MeanEnergy D hN ht := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z q1 q2 hq
    unfold SKSharp.Low.meanPotential
    have hp := meanE_pot_mono D hN ht (min_le_min hq le_rfl) (min_le_right q2 z)
    have hc := (exteriorEnergyClock D hN ht z).mono hq
    linarith
  · intro z q
    rw [Set.mem_Icc]
    unfold SKSharp.Low.meanPotential
    change 0 ≤ _ ∧ _ ≤ varianceIntegrand D z + physicalThermalSquare D z
    have hP0 : 0 ≤ ∫ ω, (Moving.forecast hN ht (min q z) z ω) ^ 2 ∂SKSharp.Path.law D :=
      integral_nonneg fun _ => sq_nonneg _
    have hPv := meanE_pot_le D hN ht z q
    have hc0 := meanE_clk_nonneg D hN ht z q
    have hc1 := meanE_clk_le D hN ht z q
    exact ⟨by linarith, by linarith⟩
  · intro z a b hza hab
    have hloc := exteriorEnergyClock_Ioc D hN ht hza hab
    rw [measureReal_def, StieltjesFunction.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ((exteriorEnergyClock D hN ht z).mono hab))] at hloc
    have hb : min b z = z := min_eq_right (hza.trans hab)
    have ha : min a z = z := min_eq_right hza
    unfold SKSharp.Low.meanPotential
    rw [hb, ha, ← hloc]
    ring
  · intro z a b hab hbz
    have haz : a ≤ z := hab.trans hbz
    have hdiff : ∫ ω, (Moving.forecastDiff hN ht a b z ω) ^ 2 ∂SKSharp.Path.law D =
        ∫ ω, ((SKSharp.Path.law D)[Moving.fluctuation D z | SKSharp.Path.past D b] ω -
          (SKSharp.Path.law D)[Moving.fluctuation D z | SKSharp.Path.past D a] ω) ^ 2
            ∂SKSharp.Path.law D := by
      refine integral_congr_ae ?_
      filter_upwards [Moving.forecast_ae hN ht haz, Moving.forecast_ae hN ht hbz] with ω h1 h2
      unfold Moving.forecastDiff
      rw [h1, h2]
    have hid := meanE_identity (SKSharp.Path.law D) (SKSharp.Path.pastMono D hab)
      (SKSharp.Path.pastLe hN ht b) (meanE_fluct_meas D hN ht z) (R := 8)
      (fun ω => meanE_fluct_bound D z ω)
    unfold SKSharp.Low.meanPotential
    rw [min_eq_left hbz, min_eq_left haz, meanE_clk_zero D hN ht z b hbz,
      meanE_clk_zero D hN ht z a haz, hdiff, meanE_pot_eq D hN ht haz, meanE_pot_eq D hN ht hbz]
    linarith

end Trial

public theorem MeanEnergy : SKSharp.Low.MeanEnergyStatement := by
  unfold SKSharp.Low.MeanEnergyStatement
  intro D hN ht
  exact meanE_main D hN ht

end SKSharp.Lower.Proofs
