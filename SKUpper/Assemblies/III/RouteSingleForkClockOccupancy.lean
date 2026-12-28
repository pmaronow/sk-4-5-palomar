module
public import SKUpper.Assemblies.III.RouteSingleForkFinalReadout
import all SKUpper.Assemblies.III.RouteSingleForkClockCoefficient
import QuantitativePaper.ScalarFloorContinuity
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set QuantitativePaper

namespace SKUpper.Route
open Marked.NativeSchedule
open private scheduled_occupied_iff from SKUpper.Assemblies.III.RouteSingleForkClockCoefficient

theorem singleForkClockCell_occupied {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)
    (w v : ℝ × ℝ) (active : ∃ q : SingleForkExterior, ((q,w),v) ∈ J.occupied)
    {q : SingleForkExterior} :
    ((q,w),v) ∈ J.occupied ↔ q ∈ singleForkScheduledClockCell J w v := by
  obtain ⟨a,ha⟩ := active
  have ha' := (scheduled_occupied_iff g J a w v).mp ha
  refine ⟨fun h => ((scheduled_occupied_iff g J q w v).mp h).1,fun hq => ?_⟩
  obtain ⟨c,n,_,monomial⟩ := singleForkScheduledWeight_monomial_on g J ⟨_,ha⟩ w v ha'.2.1
  apply (scheduled_occupied_iff g J q w v).mpr
  refine ⟨hq,ha'.2.1,ha'.2.2.1,?_⟩
  have coeff {x : SingleForkExterior} (hx : x ∈ singleForkScheduledClockCell J w v) :
      (J.row g).coefficient ((x,w),v) = c * (cdf D x.val)^n := monomial hx
  have hC : c ≠ 0 := by
    intro hc
    apply ha'.2.2.2
    rw [coeff ha'.1,hc,zero_mul]
  have hF : 0 < cdf D q.val :=
    D.floorRange.1.trans_le (scalarFloor_cdf_lower D.profile.property q.val.property.1)
  rw [coeff hq]
  exact mul_ne_zero hC (pow_ne_zero n (ne_of_gt hF))

end SKUpper.Route
