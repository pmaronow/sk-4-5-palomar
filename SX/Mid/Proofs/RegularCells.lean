module
public import SX.Mid.Statements.Band

open MeasureTheory Set SKUpper

namespace SKSharp.Mid.Proofs
noncomputable section
open UpperFlank

public theorem RegularCells : SKSharp.MidRegularCellsStatement := by
  intro D i far Creg hfar hCreg hphys hsurv
  have hN : 2 ≤ D.N := hphys.moment.1
  have ht : D.ρ ≤ 1/2 := hphys.time.2.2
  have hA : 1 ≤ D.ρ / hardStart D.N := (SKSharp.centerScales D hphys.time.1).1
  have hApos : 0 < D.ρ / hardStart D.N := lt_of_lt_of_le zero_lt_one hA
  have hr : 0 < SKSharp.radius D.N := SKSharp.radius_pos D.positiveSize
  have hH : 0 < SKSharp.rankWidth (SKSharp.radius D.N) (D.ρ / hardStart D.N) :=
    mul_pos hr (Real.rpow_pos_of_pos hApos _)
  have hB : 0 < SKSharp.nativeNearHeight D := by
    unfold SKSharp.nativeNearHeight
    exact mul_pos hr (Real.rpow_pos_of_pos hApos _)
  have hQ : 0 ≤ 3*far+1 := by linarith
  have hSub : nativeLongKeep D i far ⊆ hardNear D i far ∩ freeSupport D :=
    fun q hq => (hsurv.point q hq).1.1
  have hPhys : ∀ q ∈ nativeLongKeep D i far, (q:ℝ) ≤ (3*far+1)*bandValue D.s i :=
    fun q hq => hq.2
  have hη : (freeMeasure D).restrict (nativeLongKeep D i far) ≤ freeMeasure D :=
    Measure.restrict_le_self
  have hκ : |responseFactor D| ≤ 1 := responseFactor_abs_le_one hN hphys.clock
  have key := actualOrderedBand hN ht hphys.clock hphys.mass i hQ hfar.le hCreg hH hH hB
    (nativeLongKeep D i far) hsurv.measurable hSub hPhys (hphys.regular i) hκ
    (fun q hq => hsurv.outside q hq) ((freeMeasure D).restrict (nativeLongKeep D i far)) hη
    hsurv.supported
  intro H B S η F j
  exact key.2.1 j

end
end SKSharp.Mid.Proofs
