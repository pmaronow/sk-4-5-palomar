module
public import UCurvaturePairCells
import all UCurvaturePairCells
import all UActualPairAxes
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper
open scoped Classical ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open private commonCell_axisIndex_eq from UCurvaturePairCells
open private actualPairAxes_monotone from UActualPairAxes

theorem actualCurvaturePairCell_WIndex {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (i : ℕ) {Q far C H W B : ℝ} {S : Set Level}
    (hC : 0 < C) (hH : 0 ≤ H) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hSub : S ⊆ hardNear D i far ∩ freeSupport D) (hNear : ScalarNearBandOn D i far C)
    {a : Fin (actualCurvaturePairCount Q far (bandValue D.s i) C H W B)} {p q : Level}
    (hp : p ∈ actualCurvaturePairCell D i S Q far C H W B a)
    (hq : q ∈ actualCurvaturePairCell D i S Q far C H W B a) (hqp : q ≤ p) :
    cellIndex W (q:ℝ) = cellIndex W (p:ℝ) := by
  let I := scalarNearBand D i far
  let f := actualCurvaturePairAxes D i far
  let w := actualCurvaturePairWidths H W B
  obtain ⟨_,hMon,_,_⟩ := curvatureCutsVariationThresholdMesh_of_deps D I C (bandValue D.s i)
    hC (Geometry.bandValue_pos D i) hNear.1
  have hSc {p : Level} (hp : p ∈ S) : varianceMap D p ∈ I := ⟨p,(hSub hp).1,rfl⟩
  have he {p : Level} (hp : p ∈ S) : f none p = nearVariation D I (varianceMap D p) :=
    indicator_of_mem (subset_closure (hSc hp)) _
  have hf (j : Option (Fin 5)) : MonotoneOn (f j) S := by
    cases j with
    | some j => exact (actualPairAxes_monotone hN clock j).monotoneOn S
    | none =>
      intro p hp q hq hpq
      rw [he hp,he hq]
      exact hMon (subset_closure (hSc hp)) (subset_closure (hSc hq)) (hNear.2.1.monotone hpq)
  have hw (j : Option (Fin 5)) : 0 ≤ w j := by
    cases j with
    | none => exact div_nonneg hB (by norm_num)
    | some j => fin_cases j <;> first | exact hH | exact hW
  exact commonCell_axisIndex_eq hw hf hq hp hqp (some 1)

end
end SKSharp.UpperFlank
