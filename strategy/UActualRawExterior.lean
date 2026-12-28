module
public import UTrialRows
public import SKUpper.W.K_III_7_3_raw_exterior_chart_V4_0f7fdcd1ede7.Main
import all SKUpper.W.K_III_7_3_raw_exterior_chart_V4_0f7fdcd1ede7.Main
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper FourPapersCommon
open scoped Classical ENNReal BigOperators

namespace SKSharp
noncomputable section

open private scalar_row_admissible free_measure_atom_zero from SKUpper.Assemblies.III.SingleForkRawParityV4
open private measurable_freeQuantile chartSource taggedReadout
  currentStep forkHistory currentStep_chart taggedReadout_chart forkHistory_chart forkRelabel chartSource_geometry
  currentStep_invariant taggedReadout_invariant carryNames bothOriginal_current from SKUpper.W.K_III_7_3_raw_exterior_chart_V4_0f7fdcd1ede7.Main

theorem actualBothOriginal_measurable (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D) :
    AEStronglyMeasurable S.bothOriginal ((freeMeasure D).restrict physicalInterior) := by
  let row := Marked.normalizedRowLawsV3.1
  have hS := scalar_row_admissible D clock mass
  have hVar : Measurable (varianceMap D) := clock.2.2.2.2.1.monotone.measurable
  have atom (q : Level) : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ q := by
    rw [ae_iff]
    have hm := free_measure_atom_zero D clock mass q
    rw [freeMeasure, ← QuantitativeFollowup.parisiFreeQuantile_printed_open_map] at hm
    change ((freeRanks D.s).map (freeQuantile D)) {q} = 0 at hm
    rw [Measure.map_apply (measurable_freeQuantile D) (measurableSet_singleton q)] at hm
    have e : {w | ¬ freeQuantile D w ≠ q} = freeQuantile D ⁻¹' {q} := by
      ext w
      simp
    rwa [e]
  let C := chartSource S.choices
  let P := taggedReadout D
  let F (q : physicalInterior) :=
    sourcePrefactor D false *
      currentStep C (currentStep C P) 2 (forkHistory q) [(0,1)]
  have hm : Measurable F :=
    ((currentStep_chart S.choices (currentStep_chart S.choices
      (taggedReadout_chart D row hS hVar))) forkHistory_chart [(0,1)]).const_mul _
  have he (q : physicalInterior) : S.bothOriginal q = F q := by
    have data := (Marked.singleForkRealizedAppendsV4 q S.choices S.realized).property
    obtain ⟨R,names⟩ := forkRelabel q (S.appends q).base data.1 data.2.1
    have original (k : ℕ) (H : HistoryTree k) (hk : 0 < k) :
        CanonicalAppendGeometry (S.choices k H) := (S.realized k H hk).1
    have chart (k : ℕ) (H : HistoryTree k) (hk : 0 < k) :
        CanonicalAppendGeometry (C k H) := chartSource_geometry S.realized H hk
    have eq := currentStep_invariant original chart (currentStep_invariant original chart
      (taggedReadout_invariant D clock hS)) R [(0,1)]
    have eq' : carryNames R.spin [(0,1)] = [(0,1)] := by
      simp [carryNames, names]
    rw [eq'] at eq
    rw [bothOriginal_current S q (atom q), eq]
  have hI : MeasurableSet physicalInterior :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  let g (q : Level) := if h : q ∈ physicalInterior then F ⟨q,h⟩ else 0
  have hg : Measurable g := by
    apply measurable_of_restrict_of_restrict_compl hI
    · change Measurable (fun q : physicalInterior => g q)
      have e : (fun q : physicalInterior => g q) = F :=
        funext fun q => dite_eq_left q.property
      rw [e]
      exact hm
    · change Measurable (fun q : (physicalInteriorᶜ : Set Level) => g q)
      have e (q : (physicalInteriorᶜ : Set Level)) : g q = 0 := dite_eq_right q.property
      simp_rw [e]
      exact measurable_const
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := freeMeasure D) hI] with q hq
  exact (dite_eq_left hq).trans (he ⟨q,hq⟩).symm

end
end SKSharp
