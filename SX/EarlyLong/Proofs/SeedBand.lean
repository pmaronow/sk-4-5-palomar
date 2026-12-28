module
public import SX.EarlyLong.Statements.Seed
import all SKUpper.Assemblies.III.SingleForkNearThermalV4
import Batteries.Tactic.OpenPrivate
import UNativeLongKeep

open Filter MeasureTheory Set SKUpper

namespace SKSharp.EarlyLong.Proofs

open private traceIntegrand_integrable from SKUpper.Assemblies.III.SingleForkNearThermalV4

private theorem cdf_add_varianceMap_le {D : Trial} {i : ℕ} {far : ℝ} {q : Level}
    (hq : q ∈ hardNear D i far) :
    cdf D q + (varianceMap D q : ℝ) ≤ (2 + far) * bandValue D.s i := by
  have hV : (varianceMap D q : ℝ) ≤ far * bandValue D.s i := hq.2
  rcases hq.1.2.2 with h | ⟨h, hOne⟩
  · linarith
  · linarith

private theorem thermalSquare_nonneg (D : Trial) (q : Level) : 0 ≤ physicalThermalSquare D q :=
  integral_nonneg fun _ => sq_nonneg _

private theorem longitudinal_nonneg (D : Trial) (q : Level) : 0 ≤ longitudinal D q :=
  integral_nonneg fun _ => sq_nonneg _

public theorem SeedBand : SKSharp.EL.SeedBandStatement := by
  intro β R far hfar x C H hC hmeas hpt hint
  have hint' : (∫ q in {q : Level | bandValue x.s.D.s x.i ≤ cdf x.s.D q},
      longitudinal x.s.D q + physicalThermalSquare x.s.D q ∂freeMeasure x.s.D) ≤
      H / (x.s.M * bandValue x.s.D.s x.i) := hint
  have hρ : 0 < x.s.D.ρ := x.s.time.1
  have hv : 0 < bandValue x.s.D.s x.i := Geometry.bandValue_pos x.s.D x.i
  have hM : 0 < x.s.M := SKSharp.Energy.clockMass_pos x.s.D hρ
  have hvne : bandValue x.s.D.s x.i ≠ 0 := hv.ne'
  have hMne : x.s.M ≠ 0 := hM.ne'
  have hS : MeasurableSet (hardNear x.s.D x.i far ∩ physicalInterior) :=
    (SKSharp.UpperFlank.hardNear_measurable x.s.clock x.i far).inter
      (measurable_subtype_coe measurableSet_Ioo)
  have hηS : ∀ᵐ q ∂x.η, q ∈ hardNear x.s.D x.i far ∩ physicalInterior :=
    ae_mono x.dom (ae_restrict_mem hS)
  have hsupp : ∀ᵐ q ∂x.η, q ∈ freeSupport x.s.D :=
    ae_mono (x.dom.trans Measure.restrict_le_self)
      (Measure.support_mem_ae (μ := freeMeasure x.s.D))
  have hP : Integrable (fun q => longitudinal x.s.D q + physicalThermalSquare x.s.D q)
      (freeMeasure x.s.D) :=
    traceIntegrand_integrable x.s.D hρ
  have hPη : Integrable (fun q => longitudinal x.s.D q + physicalThermalSquare x.s.D q) x.η :=
    hP.mono_measure (x.dom.trans Measure.restrict_le_self)
  have hK : 0 ≤ C * (2 + far) * bandValue x.s.D.s x.i :=
    mul_nonneg (mul_nonneg hC (by linarith)) hv.le
  have hpt' : ∀ᵐ q ∂x.η, |x.s.thermal q| ≤ (C * (2 + far) * bandValue x.s.D.s x.i) *
      (longitudinal x.s.D q + physicalThermalSquare x.s.D q) := by
    filter_upwards [hηS, hsupp] with q hq hqs
    have h1 := hpt q (show q ∈ physicalInterior ∩ freeSupport x.s.D from ⟨hq.2, hqs⟩)
    have h2 := cdf_add_varianceMap_le hq.1
    have hPth := thermalSquare_nonneg x.s.D q
    have hL := longitudinal_nonneg x.s.D q
    calc |x.s.thermal q|
        ≤ C * (cdf x.s.D q + (varianceMap x.s.D q : ℝ)) * physicalThermalSquare x.s.D q := h1
      _ ≤ C * ((2 + far) * bandValue x.s.D.s x.i) * physicalThermalSquare x.s.D q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) hPth
      _ = (C * (2 + far) * bandValue x.s.D.s x.i) * physicalThermalSquare x.s.D q := by ring
      _ ≤ (C * (2 + far) * bandValue x.s.D.s x.i) *
          (longitudinal x.s.D q + physicalThermalSquare x.s.D q) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
  have hG : Integrable (fun q => (C * (2 + far) * bandValue x.s.D.s x.i) *
      (longitudinal x.s.D q + physicalThermalSquare x.s.D q)) x.η :=
    hPη.const_mul _
  have hi : Integrable x.s.thermal x.η :=
    hG.mono' hmeas (hpt'.mono fun q hq => by rw [Real.norm_eq_abs]; exact hq)
  have hP₀ : ∀ q, 0 ≤ longitudinal x.s.D q + physicalThermalSquare x.s.D q := fun q =>
    add_nonneg (longitudinal_nonneg x.s.D q) (thermalSquare_nonneg x.s.D q)
  have hsubset : x.η ≤
      (freeMeasure x.s.D).restrict {q : Level | bandValue x.s.D.s x.i ≤ cdf x.s.D q} :=
    x.dom.trans (Measure.restrict_mono (fun q hq => hq.1.1.2.1) le_rfl)
  have hMass : ∫ q, (longitudinal x.s.D q + physicalThermalSquare x.s.D q) ∂x.η ≤
      H / (x.s.M * bandValue x.s.D.s x.i) :=
    (integral_mono_measure (f := fun q => longitudinal x.s.D q + physicalThermalSquare x.s.D q)
      hsubset (.of_forall hP₀) hP.restrict).trans hint'
  unfold SKSharp.EL.Paid
  refine ⟨hi, ?_⟩
  calc ∫ q, |x.s.thermal q| ∂x.η
      ≤ ∫ q, (C * (2 + far) * bandValue x.s.D.s x.i) *
          (longitudinal x.s.D q + physicalThermalSquare x.s.D q) ∂x.η :=
        integral_mono_ae hi.abs hG hpt'
    _ = (C * (2 + far) * bandValue x.s.D.s x.i) *
        ∫ q, (longitudinal x.s.D q + physicalThermalSquare x.s.D q) ∂x.η :=
        integral_const_mul _ _
    _ ≤ (C * (2 + far) * bandValue x.s.D.s x.i) * (H / (x.s.M * bandValue x.s.D.s x.i)) :=
        mul_le_mul_of_nonneg_left hMass hK
    _ = C * (2 + far) * H / x.s.M := by
        field_simp

end SKSharp.EarlyLong.Proofs
