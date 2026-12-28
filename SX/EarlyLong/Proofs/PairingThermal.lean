module
public import SX.EarlyLong.Statements.Pairing
import all SKUpper.Assemblies.III.ColumnPrivateFreePriceV3
import UActualMoments
import Batteries.Tactic.OpenPrivate

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter SKUpper
open private thermal_root_integral from SKUpper.Assemblies.III.ColumnPrivateFreePriceV3
open private measurable_thermal from SKUpper.Assemblies.III.ColumnPrivateFreePriceV3
open private measurable_longitudinal from SKUpper.Assemblies.III.ColumnPrivateFreePriceV3

private theorem el01_paid_of_dominated {μ : Measure Level} {f g : Level → ℝ} {b : ℝ}
    (hf : Measurable f) (hnn : ∀ q, 0 ≤ f q) (hle : ∀ q, f q ≤ g q)
    (hg : Integrable g μ) (hgb : ∫ q, g q ∂μ ≤ b) : SKSharp.EL.Paid μ f b := by
  have hfi : Integrable f μ :=
    hg.mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (hnn q)]
        exact hle q)
  refine ⟨hfi, ?_⟩
  calc
    ∫ q, |f q| ∂μ = ∫ q, f q ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun q => abs_of_nonneg (hnn q))
    _ ≤ ∫ q, g q ∂μ := integral_mono_ae hfi hg (Filter.Eventually.of_forall hle)
    _ ≤ b := hgb

public theorem PairingThermal : SKSharp.EL.PairingThermalStatement := by
  intro β hβ
  obtain ⟨B, b, hB, hb, hbound⟩ :=
    thermal_root_integral SKSharp.closedMomentInputs.thermal (zero_lt_one.trans hβ)
  refine ⟨B, b, hB, hb, ?_⟩
  intro s hs hM
  obtain ⟨hint, hle⟩ := hbound s.D hs hM
  have hρ : 0 < s.D.ρ := hM.2.2.1
  have hphys : ∀ q, 0 ≤ physicalThermalSquare s.D q :=
    fun q => integral_nonneg fun _ => sq_nonneg _
  have hlong : ∀ q, 0 ≤ longitudinal s.D q :=
    fun q => integral_nonneg fun _ => sq_nonneg _
  have hmeasP : Measurable (physicalThermalSquare s.D) := by
    have e : physicalThermalSquare s.D =
        fun q => (longitudinal s.D q + physicalThermalSquare s.D q) - longitudinal s.D q :=
      funext fun q => by ring
    rw [e]
    exact (measurable_thermal s.D hρ).sub (measurable_longitudinal s.D)
  have hmeasL : Measurable (longitudinal s.D) := measurable_longitudinal s.D
  refine ⟨el01_paid_of_dominated hmeasP.sqrt (fun q => Real.sqrt_nonneg _)
      (fun q => Real.sqrt_le_sqrt
        (show physicalThermalSquare s.D q ≤ longitudinal s.D q + physicalThermalSquare s.D q by
          linarith [hlong q]))
      hint hle, ?_⟩
  exact el01_paid_of_dominated hmeasL.sqrt (fun q => Real.sqrt_nonneg _)
    (fun q => Real.sqrt_le_sqrt
      (show longitudinal s.D q ≤ longitudinal s.D q + physicalThermalSquare s.D q by
        linarith [hphys q]))
    hint hle

end SKSharp.EarlyLong.Proofs
