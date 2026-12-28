module
public import SKUpper.Statements.VI.ReservedClassReadoutV5
public import SKUpper.Marked.ComparisonJetMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace SKUpper

theorem ae_reservedClassExteriorV5 {D : Trial} {i : ℕ} {X : IndexedTest} {B : ℝ}
    (h : ReservedExteriorOn D i X B) :
    ∀ᵐ z ∂orderedTest X, z ∈ reservedClassExteriorV5 := by
  obtain ⟨_, _, _, _, _, _, _, marks, _⟩ := h
  filter_upwards [marks] with z hz
  exact ⟨hz.2.2.2.2.1.1, hz.1, hz.2.2.2.1.2⟩

theorem measurableSet_reservedClassExteriorV5 : MeasurableSet reservedClassExteriorV5 := by
  change MeasurableSet {z : Level × Level | 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < z.1 ∧ (z.1 : ℝ) < 1}
  have fstLevel : Measurable (fun z : Level × Level => (z.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have sndLevel : Measurable (fun z : Level × Level => (z.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  exact (measurableSet_lt measurable_const sndLevel).inter
    ((measurableSet_lt sndLevel fstLevel).inter (measurableSet_lt fstLevel measurable_const))

namespace ReservedClassRankRowV5
variable {D : Trial} {P : ReservedPairedAppendsV3 D reservedClassExteriorV5}
  {r : ReservedClassReadoutV5} (row : ReservedClassRankRowV5 D P r)

theorem integrand_measurable : Measurable row.integrand := by
  have h := ((row.measurableCoefficient.const_mul (sourcePrefactor D true)).mul
    row.measurableScalar).mul row.measurablePhysical
  exact h.dite measurable_const row.domainBorel

theorem rankIntegral_measurable : Measurable row.rankIntegral := by
  let _ : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
  exact row.integrand_measurable.stronglyMeasurable.integral_prod_right'.measurable

end ReservedClassRankRowV5

theorem ReservedClassRankChartsV5.measurable_value {D : Trial} {π : Measure (Level × Level)}
    {P : ReservedPairedAppendsV3 D reservedClassExteriorV5}
    (charts : ReservedClassRankChartsV5 D π P) (r : ReservedClassReadoutV5) :
    AEStronglyMeasurable (reservedPairedClassReadoutV5 P r) π := by
  have total : Measurable (fun z => ∑ j, (charts.row r j).rankIntegral z) :=
    Finset.measurable_sum _ (fun j _ => (charts.row r j).rankIntegral_measurable)
  apply total.aestronglyMeasurable.congr
  filter_upwards [charts.exhausted r] with z h
  exact h.symm

theorem reservedClassReadoutMeasurableV4_of_rankCharts
    (cover : ReservedClassReadoutChartCoverV5Statement)
    (reference : ReservedClassReadoutChoiceAgreementV5Statement) :
    ReservedClassReadoutMeasurableV4Statement := by
  intro D K i E precision X test nonzero B exterior
  obtain ⟨P,⟨charts⟩⟩ := cover D K i E precision X test nonzero B exterior
  have values (r : ReservedClassReadoutV5) : AEStronglyMeasurable (r.reference D) (orderedTest X) :=
    (charts.measurable_value r).congr
      (reference D K i E precision X test nonzero B exterior P charts r).symm
  exact ⟨values .strictFour, values .strictSeven, values .tiedSeven⟩

end SKUpper
