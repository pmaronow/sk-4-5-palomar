module
public import SKUpper.Assemblies.III.PairedOriginalThermalReadoutV6
public import SKUpper.Assemblies.VI.ReservedPhaseReferenceV15
public import SKUpper.Assemblies.VI.ReservedOriginalReferenceClockV14
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Route

theorem protectedComponent_eq_of_selection {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (A B : ProtectedReuseSelectionV2 D)
    (strict : Bool) (c : Fin 13) :
    pairedComponentClassValueV2 A strict c = pairedComponentClassValueV2 B strict c := by
  funext z
  have native (p q : Level) (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1)
      (S T : protectedAppendsChoice D p q) (c : Fin 13) :
      componentClassValueWith D q S.val (decide (q < p)) c =
        componentClassValueWith D q T.val (decide (q < p)) c := by
    rcases hqp.eq_or_lt with rfl | hlt
    · obtain ⟨R⟩ := reservedInvertibleTiedClassTransportV14 hq hp S T c
      simpa only [lt_irrefl, decide_false] using R.classValue_of_trialV14 q domain
        Marked.trialVarianceTransportV4 Marked.matchLabelledAncestorLevelsV3
    · obtain ⟨span⟩ := reservedStrictClassTransportSpanV14_of_nativePaddingV15 D hq hlt hp S T c
      simpa only [hlt,decide_true] using (span.fromReference.classValue_of_trialV14 q domain
        Marked.trialVarianceTransportV4 Marked.matchLabelledAncestorLevelsV3).trans
        (span.fromPaired.classValue_of_trialV14 q domain Marked.trialVarianceTransportV4
          Marked.matchLabelledAncestorLevelsV3).symm
  by_cases hz : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  · let a := A z.1 z.2 hz.1 hz.2.1 hz.2.2
    let b := B z.1 z.2 hz.1 hz.2.1 hz.2.2
    cases strict
    · simpa [pairedComponentClassValueV2,protectedReuseOnV2,hz,a,b] using
        native z.2 z.2 hz.1 le_rfl (hz.2.1.trans hz.2.2) a.tied b.tied c
    · simpa [pairedComponentClassValueV2,protectedReuseOnV2,hz,hz.2.1,a,b] using
        native z.1 z.2 hz.1 hz.2.1.le hz.2.2 a.strict b.strict c
  · simp [pairedComponentClassValueV2,protectedReuseOnV2,hz]

def exteriorChartOfMeasurable {D : Trial} {value : Level × Level → ℝ}
    (h : Measurable value) : PairedAppendExteriorChartV5 D value where
  cellCount := 1
  firstSlots := fun _ => (false,false)
  secondSlots := fun _ => (false,false)
  density := fun _ z => value z.1.1
  measurableDensity := fun _ => h.comp (measurable_fst.comp measurable_fst)
  expand := by
    intro x
    simp [pairedAppendRankMeasureV5, integral_const]

def MeasuredProtectedThermalPhasesV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∃ A : ProtectedReuseSelectionV2 D, ∀ strict : Bool, ∀ c : Fin 13,
      c = 0 ∨ c = 4 ∨ c = 5 → Measurable (pairedComponentClassValueV2 A strict c)

theorem originalThermalCharts_of_oneSelection
    (supply : MeasuredProtectedThermalPhasesV1Statement) : PairedOriginalThermalChartsV6Statement := by
  intro D K tag dom source realized
  obtain ⟨A,h⟩ := supply D K tag dom
  refine ⟨?_⟩
  intro strict c hc
  refine ⟨exteriorChartOfMeasurable ?_⟩
  rw [← protectedComponent_eq_of_selection dom.2.2 A
    (protectedReuseSelectionOfRealizedV6 D source realized) strict c]
  exact h strict c hc

end SKUpper.Route
