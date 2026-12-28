module
public import SKUpper.Statements.III.PairedCrossingReusePrice
public import SKUpper.Statements.III.PairedFusionWeightV5
public import SKUpper.Statements.III.PairedMatchedReuseV5
public import SKUpper.Assemblies.III.PairedProtectedRawCornerV5
public import SKUpper.Marked.ComparisonJetMass

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper

def pairedAppendRankMeasureV5 (D : Trial) (slots : Bool × Bool) : Measure (ℝ × ℝ) :=
  (if slots.1 then freeRanks D.s else Measure.dirac 0).prod
    (if slots.2 then freeRanks D.s else Measure.dirac 0)

instance (D : Trial) (slots : Bool × Bool) :
    IsFiniteMeasure (pairedAppendRankMeasureV5 D slots) := by
  let _ := Marked.freeRanks_finite D
  rcases slots with ⟨a,b⟩
  cases a <;> cases b <;> simp only [pairedAppendRankMeasureV5, Bool.false_eq_true,
    ite_false, ite_true] <;> infer_instance

structure PairedAppendExteriorChartV5 (D : Trial) (value : Level × Level → ℝ) where
  cellCount : ℕ
  firstSlots : Fin cellCount → Bool × Bool
  secondSlots : Fin cellCount → Bool × Bool
  density : Fin cellCount → ((Level × Level) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ
  measurableDensity : ∀ c, Measurable (density c)
  expand : ∀ x, value x = ∑ c, ∫ u, (∫ v, density c ((x,u),v)
    ∂pairedAppendRankMeasureV5 D (secondSlots c)) ∂pairedAppendRankMeasureV5 D (firstSlots c)

theorem PairedAppendExteriorChartV5.measurable {D : Trial} {value : Level × Level → ℝ}
    (chart : PairedAppendExteriorChartV5 D value) : Measurable value := by
  rw [funext chart.expand]
  exact Finset.measurable_sum _ fun c _ =>
    ((chart.measurableDensity c).stronglyMeasurable.integral_prod_right'
      (ν := pairedAppendRankMeasureV5 D (chart.secondSlots c))).integral_prod_right'
      (ν := pairedAppendRankMeasureV5 D (chart.firstSlots c)) |>.measurable

theorem PairedAppendExteriorChartV5.integrate_product {D : Trial}
    {value : Level × Level → ℝ} (chart : PairedAppendExteriorChartV5 D value)
    (x : Level × Level) (h : ∀ c, Integrable (fun r : (ℝ × ℝ) × (ℝ × ℝ) =>
      chart.density c ((x,r.1),r.2))
      ((pairedAppendRankMeasureV5 D (chart.firstSlots c)).prod
        (pairedAppendRankMeasureV5 D (chart.secondSlots c)))) :
    value x = ∑ c, ∫ r, chart.density c ((x,r.1),r.2)
      ∂(pairedAppendRankMeasureV5 D (chart.firstSlots c)).prod
        (pairedAppendRankMeasureV5 D (chart.secondSlots c)) := by
  rw [chart.expand]
  exact Finset.sum_congr rfl fun c _ => (integral_prod _ (h c)).symm

def pairedReusePhaseValueV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (strict : Bool) (c : Fin 4) (x : Level × Level) : ℝ :=
  protectedReuseOnV2 selection (fun {p q} choice =>
    let A := if strict then choice.strict.val else choice.tied.val
    if c = 0 then firstCrossingReuseWith D p q A
    else if c = 1 then secondCrossingReuseWith D p q A
    else if c = 2 then offStripReuseWith D p q A
      (if strict then collapsedReuseMoment D p q A else rawReuseMoment D q A)
    else if strict then offStripReuseWith D p q A (fun u v =>
      collapsedReuseMoment D p q A u v - rawReuseMoment D q A u v)
    else 0) x.1 x.2

private theorem pairedCrossing_eq_reusePhaseValueV5 {D : Trial}
    (selection : ProtectedReuseSelectionV2 D) (second : Bool) (x : Level × Level) :
    pairedCrossingReuseDifferenceV2 selection x.1 x.2 second =
      pairedReusePhaseValueV5 selection false (if second then 1 else 0) x -
        pairedReusePhaseValueV5 selection true (if second then 1 else 0) x := by
  by_cases hx : 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 1 <;> cases second <;>
    simp [pairedCrossingReuseDifferenceV2, pairedReusePhaseValueV5, protectedReuseOnV2,
      ProtectedReuseChoiceV2.crossing, hx]

private theorem pairedFusion_eq_reusePhaseValueV5 {D : Trial}
    (selection : ProtectedReuseSelectionV2 D) (x : Level × Level) :
    pairedFusionReuseDifferenceV2 selection x.1 x.2 =
      pairedReusePhaseValueV5 selection false 2 x - pairedReusePhaseValueV5 selection true 2 x := by
  by_cases hx : 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 1 <;>
    simp [pairedFusionReuseDifferenceV2, pairedReusePhaseValueV5, protectedReuseOnV2,
      ProtectedReuseChoiceV2.fusion, hx]

private theorem pairedMatched_eq_reusePhaseValueV5 {D : Trial}
    (selection : ProtectedReuseSelectionV2 D) (x : Level × Level) :
    pairedMatchedReuseDifferenceV2 selection x.1 x.2 = pairedReusePhaseValueV5 selection true 3 x := by
  by_cases hx : 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 1 <;>
    simp [pairedMatchedReuseDifferenceV2, pairedReusePhaseValueV5, protectedReuseOnV2,
      ProtectedReuseChoiceV2.matched, hx]

def FusionUnitMoveMeasurableV5 {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : Prop :=
  (∀ i, Measurable (F ∘ WithinMove.oldFresh i)) ∧
  Measurable (fun z : AddressChoice H.vertices × AddressChoice H.vertices =>
    F (.separate z.1 z.2)) ∧
  Measurable (F ∘ WithinMove.same) ∧
  Measurable (fun z : AddressChoice H.vertices × ℝ =>
    if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 then F (.branch z.1 z.2) else 0)

private theorem boundedSection_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (bound : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using bound x)

private theorem finite_fusionUnitAddressMeasure {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k) :
    IsFiniteMeasure (fusionUnitAddressMeasure D T) := by
  let _ := Marked.freeRanks_finite D
  unfold fusionUnitAddressMeasure
  let _ : ∀ i : Fin (v + 1), IsFiniteMeasure
      ((if 2 ≤ outgoingCount T i then Measure.dirac (Sum.inl i : AddressChoice v) else 0) +
        ((freeRanks D.s).restrict {w | legalAddress T (i, freeQuantile D w)}).map
          (fun w => (Sum.inr (i,w) : AddressChoice v))) := fun i => by split_ifs <;> infer_instance
  infer_instance

theorem fusionUnitMoveIntegrable_of_bounded_measurableV5 {D : Trial} {k : ℕ}
    {H : HistoryTree k} {F : WithinMove H.vertices k → ℝ}
    (sections : FusionUnitMoveMeasurableV5 (D := D) H F)
    {B : ℝ} (hB : 0 ≤ B) (bound : ∀ u, |F u| ≤ B) :
    FusionUnitMoveIntegrable (D := D) H F := by
  let _ := finite_fusionUnitAddressMeasure (D := D) H.skeleton
  let _ := Marked.freeRanks_finite D
  obtain ⟨oldFresh, separate, same, branch⟩ := sections
  exact ⟨fun i => boundedSection_integrable (oldFresh i) (fun a => bound (.oldFresh i a)),
    boundedSection_integrable separate (fun a => bound (.separate a.1 a.2)),
    boundedSection_integrable same (fun a => bound (.same a)),
    boundedSection_integrable branch (B := B) (fun a => by
      split_ifs
      · exact bound (.branch a.1 a.2)
      · simpa using hB)⟩

theorem fusionUnitMoveIntegral_eq_productsV5 {D : Trial} {k : ℕ}
    (H : HistoryTree k) (F : WithinMove H.vertices k → ℝ)
    (sections : FusionUnitMoveIntegrable (D := D) H F) :
    let ω := fusionUnitAddressMeasure D H.skeleton
    fusionUnitMoveIntegral (D := D) H F =
      (∑ i : Fin k, ∑ j : Fin k, if h : i ≠ j then F (.oldPair i j h) else 0) +
      (∑ i : Fin k, ∫ a, F (.oldFresh i a) ∂ω) +
      (∫ z, F (.separate z.1 z.2) ∂ω.prod ω) +
      (∫ a, F (.same a) ∂ω) +
      (∫ z, (if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 then
        F (.branch z.1 z.2) else 0) ∂ω.prod (freeRanks D.s)) := by
  intro ω
  let _ : IsFiniteMeasure ω := finite_fusionUnitAddressMeasure (D := D) H.skeleton
  let _ := Marked.freeRanks_finite D
  obtain ⟨_, separate, _, branch⟩ := sections
  have hmask (a : AddressChoice H.vertices) :
      MeasurableSet {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w} :=
    measurableSet_lt measurable_const
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  have hbranch :
      (∫ a, ∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
        F (.branch a w) ∂freeRanks D.s ∂ω) =
      ∫ z, (if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 then
        F (.branch z.1 z.2) else 0) ∂ω.prod (freeRanks D.s) := by
    rw [integral_prod _ branch]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by
      change (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
        F (.branch a w) ∂freeRanks D.s) = ∫ w,
          ({r | (choiceAddress D H.skeleton a).2 < freeQuantile D r} : Set ℝ).indicator
            (fun r => F (.branch a r)) w ∂freeRanks D.s
      exact (integral_indicator (hmask a)).symm
  change _ + (∫ a, ∫ b, F (.separate a b) ∂ω ∂ω) + _ + _ = _
  rw [← integral_prod _ separate, hbranch]

def PairedFusionUnitSectionsV5 {D : Trial} {p q : Level}
    (choice : ProtectedReuseChoiceV2 D p q) : Prop :=
  let A := choice.tied.val
  let F := pairedFusionCubePayoffV5 choice
  (∀ u, FusionUnitMoveMeasurableV5 (D := D) (u.apply A.first).after (F u)) ∧
  FusionUnitMoveMeasurableV5 (D := D) A.base (fun u =>
    fusionUnitMoveIntegral (D := D) (u.apply A.first).after (F u)) ∧
  ∃ B : ℝ, 0 ≤ B ∧ (∀ u v, |F u v| ≤ B) ∧ ∀ u,
    |fusionUnitMoveIntegral (D := D) (u.apply A.first).after (F u)| ≤ B

structure PairedExteriorChartsOnV5 (D : Trial) (selection : ProtectedReuseSelectionV2 D) : Prop where
  signed : ∀ strict : Bool, ∀ c : Fin 4,
    Nonempty (PairedAppendExteriorChartV5 D (pairedReusePhaseValueV5 selection strict c))
  cube : Nonempty (PairedAppendExteriorChartV5 D (pairedFusionCubeEnvelopeV5 selection))
  cubeSections : ∀ (p q : Level) (hq : 0 < q) (hqp : q < p) (hp : p < 1),
    IsPrescribed D p → IsPrescribed D q → PairedFusionUnitSectionsV5 (selection p q hq hqp hp)

def PairedExteriorChartsV5Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∃ (source : SourceChoices D) (realized : RealizedSourceChoices D source),
      PairedExteriorChartsOnV5 D (protectedReuseSelectionOfRealizedV5 D source realized)

theorem pairedExteriorReceipts_of_chartsV5 (source : PairedSignedPartitionSourceStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (sectionFive : SectionFive D K tag)
    {π : Measure (Level × Level)} {selection : ProtectedReuseSelectionV2 D}
    (charts : PairedExteriorChartsOnV5 D selection) (gap : Measurable (multiplierGap D))
    (prescribed : ∀ᵐ x ∂π, IsPrescribed D x.1 ∧ IsPrescribed D x.2) :
    (∀ second, AEStronglyMeasurable (fun x => responseWeight D x *
      pairedCrossingReuseDifferenceV2 selection x.1 x.2 second) π) ∧
    PairedFusionExteriorOnV5 D π selection ∧ PairedMatchedExteriorOnV5 D π selection := by
  have hm (strict c) : Measurable (pairedReusePhaseValueV5 selection strict c) := by
    obtain ⟨chart⟩ := charts.signed strict c
    exact chart.measurable
  have hw : Measurable (responseWeight D) :=
    measurable_const.div (gap.comp measurable_snd)
  have cross (second : Bool) :
      Measurable (fun x : Level × Level => pairedCrossingReuseDifferenceV2 selection x.1 x.2 second) := by
    simp_rw [pairedCrossing_eq_reusePhaseValueV5]
    exact (hm false _).sub (hm true _)
  have fusion :
      Measurable (fun x : Level × Level => pairedFusionReuseDifferenceV2 selection x.1 x.2) := by
    simp_rw [pairedFusion_eq_reusePhaseValueV5]
    exact (hm false 2).sub (hm true 2)
  have matched :
      Measurable (fun x : Level × Level => pairedMatchedReuseDifferenceV2 selection x.1 x.2) := by
    simp_rw [pairedMatched_eq_reusePhaseValueV5]
    exact hm true 3
  obtain ⟨cube⟩ := charts.cube
  refine ⟨fun second => (hw.mul (cross second)).aestronglyMeasurable,
    ⟨(hw.mul fusion).aestronglyMeasurable, cube.measurable.aestronglyMeasurable, ?_⟩,
    ⟨(hw.mul matched).aestronglyMeasurable, ?_⟩⟩
  · filter_upwards [prescribed] with x hx h
    obtain ⟨strict, tied, _⟩ :=
      source D K tag x.1 x.2 h.1 h.2.1 h.2.2 selection sectionFive hx.1 hx.2
    obtain ⟨inner, outer, B, hB, hin, hout⟩ := charts.cubeSections x.1 x.2 h.1 h.2.1 h.2.2 hx.1 hx.2
    exact ⟨strict.reuse 2, tied.reuse 2,
      fun u => fusionUnitMoveIntegrable_of_bounded_measurableV5 (inner u) hB (hin u),
      fusionUnitMoveIntegrable_of_bounded_measurableV5 outer hB hout⟩
  · filter_upwards [prescribed] with x hx h
    obtain ⟨strict, _, _⟩ :=
      source D K tag x.1 x.2 h.1 h.2.1 h.2.2 selection sectionFive hx.1 hx.2
    exact strict.reuse 3

theorem pairedExteriorReceipts_of_actualBandV5 (source : PairedSignedPartitionSourceStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {E : ExtractionInput}
    {Kext Δ Cw Cg : ℝ} {selection : ProtectedReuseSelectionV2 D}
    (charts : PairedExteriorChartsOnV5 D selection) (gap : Measurable (multiplierGap D))
    (domain : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg) :
    let π := orderedTest (extractIndexedV2 D E Kext)
    (∀ second, AEStronglyMeasurable (fun x => responseWeight D x *
      pairedCrossingReuseDifferenceV2 selection x.1 x.2 second) π) ∧
    PairedFusionExteriorOnV5 D π selection ∧ PairedMatchedExteriorOnV5 D π selection := by
  obtain ⟨sectionFive, _, _, _, _, _, _, _, _, _, prescribed, _, _⟩ := domain.1
  exact pairedExteriorReceipts_of_chartsV5 source sectionFive charts gap
    (prescribed.mono fun _ h => ⟨h.1,h.2.1⟩)

end SKUpper
