module
public import WeakClock
public import ShortThermalRetainedUnit
public import ShortThermalUnweightedStem
public import SitesFourPrefix
public import ShortThermalPrefixGates

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def thermalRetainedUnit (D : Trial) (p : Level) : ℝ :=
  let β := thermalBeta D
  let μ := imageProfile D
  let q := varianceMap D p
  scalarDiagonalCoefficient β μ q (cdf D p)*longitudinal D p +
    (∫ u in Ioi p, coefficientSameFuture β μ q (varianceMap D u)*residualVariance D p u ∂freeMeasure D) +
    sameLevelTrace D β p

theorem run_unweighted_exact (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (νnoAtom : ∀ p, freeMeasure D {p} = 0) {p : Level} (hp : p < 1) :
    (observedFour p).run (.ofFree D.s (freeMeasure D)) 0 [4,5] (guardedThermalCharge D h ht) =
      2*thermalRetainedUnit D p+thermalLaterRaw D p +
        2*(∫ q in Iio p, thermalEarlierPair D (thermalBeta D) q p ∂freeMeasure D) := by
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let A := prefixSixNameThermalCharge D h ht p (fun _ => 1)
  rw [run_unweighted_stem_read D h hN ht νnoAtom p,Sites.guard_prefix D ht h p]
  have hs : (observedFour p).run w p [4,5] A =
      (observedFour p).run w p [4,5] (retainedSplitTest p 4 5 A)+thermalLaterRaw D p :=
    prefixUnit_run_split D h hN ht νnoAtom hp
  have hr := run_current_retained_exact D h hN ht νnoAtom hp (H := fun _ => 1) measurable_const
    zero_le_one (.of_forall fun _ => norm_one.le)
  change (observedFour p).run w p [4,5] (retainedSplitTest p 4 5 A) = _ at hr
  change (observedFour p).run w p [4,5] A+2*(∫ q in Ioo 0 p, thermalEarlierPair D (thermalBeta D) q p ∂freeMeasure D) = _
  rw [hs,hr,retainedLocalPrice_unit D h hN ht p]
  have hsets : (Ioo 0 p : Set Level) =ᵐ[freeMeasure D] Iio p := by
    filter_upwards [show ∀ᵐ q ∂freeMeasure D, q ∉ ({0} : Set Level) from ae_iff.mpr (by simpa using νnoAtom 0)] with q hq
    have hpos : (0:Level) < q := lt_of_le_of_ne q.property.1 (by simpa [eq_comm] using hq)
    simp [hpos]
  rw [Measure.restrict_congr_set hsets]
  rfl

end
end SKSharp.Thermal
