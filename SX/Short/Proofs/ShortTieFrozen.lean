module
public import SX.Short.Statements.TiesExterior
public import UQExteriorFrozen

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper Paper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape
open scoped Classical

noncomputable section

public theorem ShortTieFrozen : SKSharp.ShortTieFrozenStatement := by
  intro X D hfree q old x y J hJ S F f B G hB hG hS hSb hrun hF hCold hGood
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let T := CompactTree.twig old
  let U (V : CompactTree X) := F V * S V
  let V (V : CompactTree X) := f * S V
  let E (V : CompactTree X) := (F V - f) * S V
  have hU : TreeTestMeasurable (fun (_ : Unit) => U) := fun A => (hF A).mul (hS A)
  have hVm : TreeTestMeasurable (fun (_ : Unit) => V) := fun A => (hS A).const_mul _
  have hEm : TreeTestMeasurable (fun (_ : Unit) => E) := fun A => ((hF A).sub_const _).mul (hS A)
  have hErr (W : CompactTree X) : |E W| ≤ |F W - f| := by
    change |(F W - f) * S W| ≤ _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hSb W)
  have hMass : D.s + ν.real univ ≤ 1 := (Sites.freeMass D).le
  have hp := SKSharp.UpperFlank.exterior_twig_run_price q old x y ν hfree D.s D.floorRange.1.le
    hMass J hJ E hEm hB hG (fun W => (hErr W).trans (hCold W))
    (fun W h => (hErr W).trans (hGood W h))
  have hFree : w.free.real univ ≤ 1 := by
    change ν.real univ ≤ 1
    linarith [D.floorRange.1]
  have hw := CompactTree.bounded_one w (CompactWeights.ofFree_cdf_eq D.s ν hfree) hFree
    (CompactWeights.ofFree_cdf_range D.s ν D.floorRange.1.le hMass)
  have hVb (W : CompactTree X) : ‖V W‖ ≤ |f| := by
    change ‖f * S W‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hSb W)
  have hUb (W : CompactTree X) : ‖U W‖ ≤ B + |f| := by
    have h := abs_add_le (E W) (V W)
    have he : E W + V W = U W := by dsimp [E, V, U]; ring
    rw [he, ← Real.norm_eq_abs (V W)] at h
    rw [Real.norm_eq_abs]
    exact h.trans (add_le_add ((hErr W).trans (hCold W)) (hVb W))
  have hLin := T.run_static_sub w hw (add_nonneg hB (abs_nonneg _))
    (CompactWeights.ofFree_left_measurable D.s ν) (CompactWeights.ofFree_right_measurable D.s ν)
    q [x, y] U V hU hVm hUb hVb
  have hEq : (fun W => U W - V W) = E := by
    ext W
    dsimp [U, V, E]
    ring
  rw [hEq] at hLin
  change |T.run w q [x, y] U| ≤ _
  have hfrozen : |T.run w q [x, y] V| ≤ |f| * cdf D q := by
    have h : T.run w q [x, y] S ∈ Icc 0 (cdf D q) := hrun
    change |T.run w q [x, y] (fun W => f * S W)| ≤ _
    rw [CompactTree.run_mulConst, abs_mul, abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)
  rw [show T.run w q [x, y] U = T.run w q [x, y] E + T.run w q [x, y] V by
    rw [hLin, sub_add_cancel]]
  exact (abs_add_le _ _).trans (add_le_add hp hfrozen)

end

end SKSharp.Short.Proofs
