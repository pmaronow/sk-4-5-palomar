module
public import HeatCubicRestrict
public import KCompactRetimingTrim

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical ENNReal

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem CompactWeights.ofFree_cdf_eq (s : ℝ) (ν : Measure ClockLevel)
    (hν : ∀ q,ν {q}=0) : (CompactWeights.ofFree s ν).left=(CompactWeights.ofFree s ν).right := by
  funext q
  have H : Iio q =ᵐ[ν] Iic q := by
    have he : ∀ᵐ u ∂ν,u≠q := by
      rw [ae_iff]
      simpa only [not_not,← Set.ofPred_eq_eq_singleton] using hν q
    filter_upwards [he] with u hu
    exact propext (lt_iff_le_and_ne.trans ⟨And.left,fun h => ⟨h,fun e => hu (Subtype.ext e)⟩⟩)
  change s+ν.real (Iio q)=s+ν.real (Iic q)
  rw [measureReal_def,measureReal_def,measure_congr H]

theorem omitWindow_cdf_error (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (J : Set ClockLevel) (hJ : MeasurableSet J) (q : ClockLevel) :
    |((CompactWeights.ofFree s ν).omitWindow J).right q-
      (CompactWeights.ofFree s (ν.restrict Jᶜ)).right q| ≤ ν.real J := by
  have h := congrArg (fun η : Measure ClockLevel => η (Iic q)) (Measure.restrict_compl_add_restrict (μ := ν) hJ)
  rw [Measure.add_apply] at h
  have e := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at e
  change (ν.restrict Jᶜ).real (Iic q)+(ν.restrict J).real (Iic q)=ν.real (Iic q) at e
  change |s+ν.real (Iic q)-(s+(ν.restrict Jᶜ).real (Iic q))|≤ν.real J
  rw [←e,show s+((ν.restrict Jᶜ).real (Iic q)+(ν.restrict J).real (Iic q))-(s+(ν.restrict Jᶜ).real (Iic q)) =
    (ν.restrict J).real (Iic q) by ring,abs_of_nonneg measureReal_nonneg]
  rw [measureReal_restrict_apply measurableSet_Iic]
  exact measureReal_mono inter_subset_right

theorem CompactTree.run_move_empty_pocket (s : ℝ) (ν : Measure ClockLevel)
    (J : Set ClockLevel) (hJ : MeasurableSet J) {p q a : ClockLevel}
    (hpq : uIcc p q⊆J) (ha : a≠p) (xs : List X) (T : CompactTree X)
    (F : CompactTree X → ℝ) :
    let w := CompactWeights.ofFree s (ν.restrict Jᶜ)
    T.run w a xs (fun U => F (U.retimeClocks (Function.update id p q))) =
      (T.retimeClocks (Function.update id p q)).run w a xs F := by
  have hν : ν.restrict Jᶜ (uIcc p q)=0 := by
    have h := (CompactWeights.ofFree s ν).omitWindow_null J hJ
    change ν.restrict Jᶜ J=0 at h
    exact measure_mono_null hpq h
  have h := (RetimesSignedWeights.ofFree_update s (ν.restrict Jᶜ) p q hν).run a xs T F
  rw [Function.update_of_ne ha,id_eq] at h
  exact h

end
end SKSharp.Heat
