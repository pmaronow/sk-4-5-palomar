module
public import UQMixedExterior
public import MovingForecastDiff
public import EnergyThermalWeightedFieldReadout
public import ShortThermalLaterRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Moving SKSharp.Thermal
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private instance (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  unfold Path.law
  infer_instance

theorem forecastDiff_pair_centered (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (r : Level) {Z : Path.Point D → ℝ}
    (hZ : MemLp Z ⊤ (Path.law D)) (hZp : StronglyMeasurable[Path.past D p] Z)
    (hZ0 : (Path.law D)[Z|Path.past D q] =ᵐ[Path.law D] 0) :
    (∫ ω, Z ω * forecastDiff hN hρ q p r ω ∂Path.law D) =
      ∫ ω, Z ω * planted D r ω ∂Path.law D := by
  let P := Path.law D
  let Y := planted D r
  have hY : MemLp Y ⊤ P :=
    MemLp.of_bound ((planted_joint_measurable D hN hρ).comp (measurable_prodMk_left (x := r))).aestronglyMeasurable
      4 (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (planted_abs_le D r ω))
  have unf (t : Level) : forecast hN hρ t r =ᵐ[P] P[Y|Path.past D t] := by
    have he : Y = Path.Y D r := funext (Energy.thermal_planted_eq_Y D r)
    rw [he]
    exact forecast_score hN hρ t r
  have hs := (unf p).sub (unf q)
  unfold forecastDiff
  calc
    _ = ∫ ω, Z ω * (P[Y|Path.past D p] ω - P[Y|Path.past D q] ω) ∂P :=
      integral_congr_ae (hs.mono fun ω h => congrArg (Z ω * ·) h)
    _ = (∫ ω, Z ω * P[Y|Path.past D p] ω ∂P) -
        ∫ ω, Z ω * P[Y|Path.past D q] ω ∂P := by
      simp_rw [mul_sub]
      exact integral_sub ((Delay.bounded_mul hZ (hY.condExp le_top)).integrable le_top)
        ((Delay.bounded_mul hZ (hY.condExp le_top)).integrable le_top)
    _ = ∫ ω, Z ω * Y ω ∂P := by
      rw [← Delay.pull (Path.pastLe hN hρ p) hZp hZ hY,
        ← Delay.reverse_pull (Path.pastLe hN hρ q) hZ hY]
      have he : (∫ ω, P[Z|Path.past D q] ω * Y ω ∂P) = 0 := by
        apply integral_eq_zero_of_ae
        exact hZ0.mono fun ω hw => by
          change P[Z|Path.past D q] ω = (0:ℝ) at hw
          change P[Z|Path.past D q] ω * Y ω = 0
          rw [hw,zero_mul]
      rw [he,sub_zero]

def mixedArmPairing (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (z q p : Level) (G : Path.Branch D → ℝ) (r : Level) : ℝ :=
  ∫ ω, averagedExteriorIncrement D z q p G ω * forecastDiff hN hρ q p r ω ∂Path.law D

theorem mixedArm_pairing_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hzq : z ≤ q) (hqp : q ≤ p) {G : Path.Branch D → ℝ}
    (hG : Measurable G) (hGq : ∀ σ, Measurable[Path.past D q] (fun ω => G (ω,σ)))
    {L : ℝ} (hL : ∀ x, |G x| ≤ L) (r : Level) :
    mixedArmPairing D hN hρ z q p G r =
      ∫ ω, averagedExteriorIncrement D z q p G ω * planted D r ω ∂Path.law D :=
  forecastDiff_pair_centered D hN hρ r (averagedExteriorIncrement_memLp D hN hρ z q p hG hL)
    (averagedExteriorIncrement_known D hN hρ hzq hqp hGq)
    (averagedExteriorIncrement_condExp_zero D hN hρ hzq hqp hGq hL)

theorem mixedArm_tail_price (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hzq : z ≤ q) (hqp : q ≤ p) {G : Path.Branch D → ℝ}
    (hG : Measurable G) (hGq : ∀ σ, Measurable[Path.past D q] (fun ω => G (ω,σ)))
    {L : ℝ} (hL : ∀ x, |G x| ≤ L)
    {v K : ℝ} (hp : p ∈ cutoffBand v) {f : Level → ℝ} (hf : Measurable f)
    (hK : 0 ≤ K) (hb : ∀ r, |f r| ≤ K) :
    |∫ r in Ioi p, f r * mixedArmPairing D hN hρ z q p G r ∂freeMeasure D| ≤
      2*K*√(∫ ω, (averagedExteriorIncrement D z q p G ω)^2 ∂Path.law D) *
        √(bandScoreEnergy D v) := by
  let Z := averagedExteriorIncrement D z q p G
  let e := (Ioi p).indicator f
  have hem : Measurable e := hf.indicator measurableSet_Ioi
  have heb (r : Level) : |e r| ≤ K := by
    by_cases hr : r ∈ Ioi p
    · simpa only [e, indicator_of_mem hr] using hb r
    · simpa only [e, indicator_of_notMem hr, abs_zero] using hK
  have he0 (r : Level) (hr : r ∉ cutoffBand v) : e r = 0 := by
    refine indicator_of_notMem ?_ _
    exact fun (h : r ∈ Ioi p) => hr ((show v ≤ (p:ℝ) from hp).trans h.le)
  have hZ := averagedExteriorIncrement_memLp D hN hρ z q p hG hL
  have hZi := hZ.integrable le_top
  have hZ0 : (∫ ω, Z ω ∂Path.law D) = 0 := by
    rw [← integral_condExp (Path.pastLe hN hρ q)]
    exact integral_eq_zero_of_ae (averagedExteriorIncrement_condExp_zero D hN hρ hzq hqp hGq hL)
  simp_rw [mixedArm_pairing_eq D hN hρ hzq hqp hG hGq hL]
  rw [plantedPairing_tail_eq D hN hρ hf hK hb hZi]
  exact plantedPairing_bound D hN hρ hem hK heb he0 (hZ.mono_exponent le_top) hZ0

theorem mixedArm_tail_thermal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hzq : z ≤ q) (hqp : q ≤ p) {G : Path.Branch D → ℝ}
    (hG : Measurable G) (hGq : ∀ σ, Measurable[Path.past D q] (fun ω => G (ω,σ)))
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ x, |G x| ≤ L)
    {v K : ℝ} (hp : p ∈ cutoffBand v) {f : Level → ℝ} (hf : Measurable f)
    (hK : 0 ≤ K) (hb : ∀ r, |f r| ≤ K) :
    |∫ r in Ioi p, f r * mixedArmPairing D hN hρ z q p G r ∂freeMeasure D| ≤
      4*K*L*√(physicalThermalSquare D z)*√(bandScoreEnergy D v) := by
  have hE := terminalIncrement_earlier_thermal D hN hρ hzq hqp
  have hZ := (averagedExteriorIncrement_sq_le D hN hρ z q p hL).trans
    (mul_le_mul_of_nonneg_left hE (sq_nonneg L))
  refine (mixedArm_tail_price D hN hρ hzq hqp hG hGq hL hp hf hK hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ)
    (mul_nonneg (by norm_num) hK)) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [show L^2*(4*physicalThermalSquare D z) = (2*L)^2*physicalThermalSquare D z by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by norm_num) hL₀)]
  ring

end
end SKSharp.UpperFlank
