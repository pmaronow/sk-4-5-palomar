module
public import SX.EarlyShort.Statements.Band
public import UWindowListDensity

namespace SKSharp.EarlyShort.Proofs

open MeasureTheory Set SKUpper
open SKSharp.UpperFlank

public theorem Line : SKSharp.ESLineStatement := by
  intro n β ρ hn hρ O hO μ hP D r A hCap v hv
  have hN : D.N = n := hO.1
  have hT : D.ρ = ρ := hO.2.2.1
  have hStart : hardStart D.N ≤ D.ρ := by rw [hN, hT]; exact hρ
  have hr : 0 < r := radius_pos D.positiveSize
  have hr₁ : r ≤ 1 := radius_le D.positiveSize
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).mpr hStart
  have hScales := cappedBand_scales hr hr₁ hA hCap hv
  have hAeq : A = ρ / hardStart n := by
    show D.ρ / hardStart D.N = ρ / hardStart n
    rw [hN, hT]
  have hrn : r = radius n := by
    show radius D.N = radius n
    rw [hN]
  have hEarly : ρ / hardStart n ≤ (radius n)^(-(7/20:ℝ)) := by
    rw [← hAeq, ← hrn]
    exact hCap
  have hV : rankCut (ρ / hardStart n) ≤ v := by
    rw [← hAeq]
    exact hv
  have hW : rankWidth (radius n) (ρ / hardStart n) ≤ v := by
    rw [← hAeq, ← hrn]
    exact hScales.2
  have hFine := fineMeasure_density hn hO hρ hEarly hV hW hP
  refine ⟨hScales.2, ?_⟩
  rw [hAeq]
  exact hFine

end SKSharp.EarlyShort.Proofs
