module
public import SX.Long.Statements.Pin
import all SKUpper.Assemblies.II.UnaryPlantedGradientPriceV2
import Batteries.Tactic.OpenPrivate

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set SKUpper
open private trace_price_of_moment pin_trace_bounded physical_trace_measurable
  from SKUpper.Assemblies.II.UnaryPlantedGradientPriceV2

noncomputable section

private theorem support_trace_native : SupportTraceStatement :=
  supportTrace_of_deps native.spin
    (SKUpper.W.K_II_4_slope_206324a1540e.main spinMomentsBracketsMeanEvolution_of_base)
    (SKUpper.W.K_II_4_trace_8eac066918e0.main native.spin.2.1)

private theorem trace_integrable_sq (D : Trial) (hD : MomentTrial D) (f : Level → ℝ)
    (hf : MemLp f 2 (freeMeasure D)) :
    Integrable (fun q => (f q) ^ 2 * plantedPinTrace D q) (freeMeasure D) := by
  have hs : Integrable (fun q => (f q) ^ 2) (freeMeasure D) := hf.integrable_sq
  obtain ⟨B, hB⟩ := pin_trace_bounded D
  apply (hs.mul_const B).mono'
    (hs.aestronglyMeasurable.mul
      (physical_trace_measurable markedLimitNative D hD.1 hD.2.2.1).aestronglyMeasurable)
  exact .of_forall fun q => by
    change ‖f q ^ 2 * plantedPinTrace D q‖ ≤ f q ^ 2 * B
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f q))]
    exact mul_le_mul_of_nonneg_left (hB q) (sq_nonneg (f q))

private theorem clock_mass_pos_of_moment (D : Trial) (hD : MomentTrial D) :
    0 < clockMass D.N D.β D.ρ := by
  unfold clockMass fieldSpeed
  exact mul_pos (by exact_mod_cast D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hD.2.2.1)

public theorem TraceBound : SKSharp.Long.TraceBoundStatement := by
  unfold SKSharp.Long.TraceBoundStatement
  intro D i χ hD _hL hDD L hL0
  dsimp only [SKSharp.Long.DensityData] at hDD
  obtain ⟨hL2, -, hBound⟩ := hDD
  refine ⟨trace_integrable_sq D hD (SKSharp.Long.density D χ) hL2, ?_⟩
  have hPrice := trace_price_of_moment support_trace_native markedLimitNative D hD
    L.toNNReal (SKSharp.Long.density D χ) hL2
  rw [Real.coe_toNNReal L hL0] at hPrice
  have hM : 0 < clockMass D.N D.β D.ρ := clock_mass_pos_of_moment D hD
  have hJ : 0 ≤ 16 * L ^ 2 / clockMass D.N D.β D.ρ := div_nonneg (by positivity) hM.le
  unfold SKSharp.Long.traceCost SKSharp.Long.rate SKSharp.Long.mass
  calc 4 * L ^ 2 / (D.N : ℝ) ^ 2 *
        ∫ q, SKSharp.Long.density D χ q ^ 2 * plantedPinTrace D q ∂freeMeasure D
      ≤ 16 * L ^ 2 / clockMass D.N D.β D.ρ *
          ∫ q, SKSharp.Long.density D χ q ^ 2 / cdf D q ∂freeMeasure D := hPrice
    _ ≤ 16 * L ^ 2 / clockMass D.N D.β D.ρ * (4 * χ.real univ / bandValue D.s i) :=
        mul_le_mul_of_nonneg_left hBound hJ
    _ = 64 * (L ^ 2 * χ.real univ / (clockMass D.N D.β D.ρ * bandValue D.s i)) := by ring

end

end SKSharp.Long.Proofs
