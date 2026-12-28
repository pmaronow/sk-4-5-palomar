module
public import SKUpper.Assemblies.III.SignedDistinctCreationV4

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators Classical

namespace SKUpper

structure SignedDistinctRankTermV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (r : ℕ) (c : Fin 13) where
  term : SignedDistinctNativeTerm selection r c
  rankFirst : Bool
  rankMatches : ∀ z : term.occupied,
    let X := term.summand z
    ∃ name, X.history.testedOrigin (if rankFirst then X.first else X.second) =
      .drawn name (z.1.2 term.slot)

namespace SignedDistinctRankTermV5

variable {D : Trial} {selection : ProtectedReuseSelectionV2 D} {r : ℕ} {c : Fin 13}
  (P : SignedDistinctRankTermV5 selection r c)

def readout (z : P.term.occupied) (y : ObservedTreeSample D.N (P.term.summand z).arity 3) :
    PUnit.{1} × ℝ × ℝ :=
  let X := P.term.summand z
  let G := X.history.original
  let clip := physicalProtectedPart z.1.1.2 X y .whole
  let left := physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) P.term.leftPart
  let right := physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) P.term.rightPart
  if P.rankFirst then (PUnit.unit, clip * right, left)
  else (PUnit.unit, clip * left, right)

def BindsRaw {B : Type} [MeasurableSpace B] {u : ℕ}
    (π : Measure (Level × Level))
    (Q : Marked.RawNativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)) : Prop :=
  Q.finite.base = π ∧ Q.finite.original = id ∧ Q.finite.occupied = P.term.occupied ∧
  Q.finite.slot = P.term.slot ∧
  ∀ y, ∀ hy : y ∈ P.term.occupied,
    let z : P.term.occupied := ⟨y,hy⟩
    Q.finite.source y = P.term.moves z ∧ Q.finite.outside y = P.term.outside z ∧
    Measurable (P.readout z) ∧
    Q.finite.paying.testLaw y = (physicalSummandLaw D (P.term.summand z) 2 3).map (P.readout z)

theorem integral_eq_paying {B : Type} [MeasurableSpace B] {u : ℕ}
    {π : Measure (Level × Level)}
    {Q : Marked.RawNativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)}
    (bind : P.BindsRaw π Q) :
    P.term.integral π =
      ∫ z, Q.paying.coefficient z * (∫ x, x.2.1 * x.2.2 ∂Q.paying.testLaw z) ∂Q.paying.law := by
  obtain ⟨hbase, _, hoccupied, _, hsource⟩ := bind
  have hLaw : Q.paying.law = Marked.creationMeasure π D.s r P.term.occupied := by
    change Q.finite.toNativeSourcePiece.paying.law = _
    rw [Marked.NativeSourcePiece.paying_law, hbase, hoccupied]
  unfold SignedDistinctNativeTerm.integral
  rw [hLaw]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem P.term.occupiedMeasurable] with z hz
  obtain ⟨hmove, hout, hmeas, hlaw⟩ := hsource z hz
  have hq : z ∈ Q.finite.occupied := hoccupied.symm ▸ hz
  let mulRead := fun b : PUnit.{1} × ℝ × ℝ => b.2.1 * b.2.2
  have hm : Measurable mulRead := measurable_snd.fst.mul measurable_snd.snd
  have hproject := Q.finite_test_projection hq
  have he :
      (∫ x, x.2.1 * x.2.2 ∂Q.paying.testLaw z) =
        physicalComponentMoment (D := D) z.1.2 (P.term.summand ⟨z,hz⟩) P.term.leftPart P.term.rightPart .whole := by
    calc
      _ = ∫ x, mulRead x ∂Q.finite.paying.testLaw z := by
        rw [← hproject, integral_map (measurable_const.prodMk measurable_snd).aemeasurable
          hm.aestronglyMeasurable]
      _ = _ := by
        rw [hlaw, integral_map hmeas.aemeasurable hm.aestronglyMeasurable]
        apply integral_congr_ae
        exact .of_forall fun x => by
          cases hr : P.rankFirst <;> simp [mulRead, readout, hr]
          ring
  simp only [SignedDistinctNativeTerm.integrand, SignedDistinctNativeTerm.coefficient, dite_eq_left hz, he]
  change _ * _ = (Q.finite.outside z * (Q.finite.source z).coefficient) * _
  rw [hmove, hout]

theorem integral_eq_chart {J Ω B : Type} [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace B]
    {u : ℕ} {π : Measure (Level × Level)}
    {Q : Marked.RawNativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)}
    {A : TwoAppendChart D J 4} {ν : ProbabilityMeasure Ω}
    {record : J × ℝ → Marked.CreationLabels (Level × Level) r}
    {X : ChartObservation A ν (physicalRow D) u 3}
    {Z : Marked.RawChartObservation Q A ν record}
    {read : J × ℝ → Ω → B × ℝ × ℝ}
    (native : P.BindsRaw π Q) (chart : Marked.RawSourceChartBound X Z read) :
    P.term.integral π =
      ∫ iw in A.orderPiece, A.coefficient iw.1 iw.2 *
        (∫ x, (read iw x).2.1 * (read iw x).2.2 ∂(ν : Measure Ω)) ∂A.base.prod (freeRanks D.s) := by
  rw [P.integral_eq_paying native]
  symm
  apply rawPayingProductIntegral_eq_chart _ _ _ _ _ _
    chart.recordMeasurable chart.coefficientMeasurable chart.payingLaw
  · exact chart.payingCoordinates.mono fun _ h => h.1
  · filter_upwards [ae_restrict_mem A.orderMeasurable] with iw hiw
    exact ⟨chart.readout_measurable hiw, chart.readout_law hiw⟩

section Moving

variable {J Ω Γ B E : Type} [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace Γ]
  [MeasurableSpace B] [MeasurableSpace E]
  {u n : ℕ} {π : Measure (Level × Level)}
  {Q : Marked.RawNativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)}
  {A : TwoAppendChart D J 4} {record : J × ℝ → Marked.CreationLabels (Level × Level) r}
  {modelRow : CascadeRow n} {C : ChronologyChoice J} {payBand rankBand K : ℕ}
  {basePrice price variation ε T : ℝ}

theorem integral_eq_forward
    {R : RetainedData (J × ℝ) Ω Γ B} {X : ChartObservation A R.actual (physicalRow D) u 3}
    {Z : Marked.RawChartObservation Q A R.actual record}
    {H : RepresentativeHistory R.model modelRow E}
    {F : Marked.ReceivingExperiment J ℝ Ω Γ B E}
    {data : J × ℝ → H.Sample → B} {pay : J → H.Sample → ℝ} {test : ℝ → H.Sample → ℝ}
    {v a : J × ℝ → B → ℝ} (native : P.BindsRaw π Q)
    (recv : Marked.BoundForwardChartReceivesV3 Q A record R X Z modelRow H F data pay test C
      payBand rankBand K π basePrice price variation ε T P.term.tied v a)
    (hprod : ∀ iw ∈ A.orderPiece, Integrable
      (fun x => a iw (R.observe iw x) * F.terminal iw x) (R.actual : Measure Ω)) :
    P.term.integral π = ∫ iw in A.orderPiece, A.coefficient iw.1 iw.2 *
      (∫ x, F.pay iw.1 x * (R.model : Measure Γ)[F.test iw.2 | R.modelPrefix
        (C.exteriorDeparture iw.1)] x ∂(R.model : Measure Γ)) ∂A.base.prod (freeRanks D.s) := by
  rw [P.integral_eq_chart native recv.chart]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem A.orderMeasurable] with iw hiw
  simp only [Marked.moving_family_transfer_at recv.family recv.retainedFactor hiw (hprod iw hiw)]

theorem integral_eq_reverse
    {R : RetainedData (ℝ × J) Ω Γ B} {X : ChartObservation A R.actual (physicalRow D) u 3}
    {Z : Marked.RawChartObservation Q A R.actual record}
    {H : RepresentativeHistory R.model modelRow E}
    {F : Marked.ReceivingExperiment ℝ J Ω Γ B E}
    {data : ℝ × J → H.Sample → B} {pay : ℝ → H.Sample → ℝ} {test : J → H.Sample → ℝ}
    {v a : ℝ × J → B → ℝ} (native : P.BindsRaw π Q)
    (recv : Marked.BoundReverseChartReceivesV3 Q A record R X Z modelRow H F data pay test C
      payBand rankBand K π basePrice price variation ε T P.term.tied v a)
    (hprod : ∀ iw ∈ A.orderPiece, Integrable
      (fun x => a iw.swap (R.observe iw.swap x) * F.terminal iw.swap x) (R.actual : Measure Ω)) :
    P.term.integral π = ∫ iw in A.orderPiece, A.coefficient iw.1 iw.2 *
      (∫ x, F.pay iw.2 x * (R.model : Measure Γ)[F.test iw.1 | R.modelPrefix
        (C.rankDeparture iw.2)] x ∂(R.model : Measure Γ)) ∂A.base.prod (freeRanks D.s) := by
  rw [P.integral_eq_chart native recv.chart]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem A.orderMeasurable] with iw hiw
  have hwi : (iw.2, iw.1) ∈ Prod.swap ⁻¹' A.orderPiece := by simpa using hiw
  have he := Marked.moving_family_transfer_at recv.family recv.retainedFactor hwi (hprod iw hiw)
  simpa only [mul_comm (F.terminal _ _)] using congrArg (A.coefficient iw.1 iw.2 * ·) he

end Moving
end SignedDistinctRankTermV5

def DistinctCreationSelectionAgreementV5Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
    (Kext Δ Cw Cg : ℝ),
    NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
    let π := orderedTest (extractIndexedV2 D E Kext)
    ∃ selection : ProtectedReuseSelectionV2 D,
      ∀ c : Fin 13, 7 ≤ c.val → c.val ≤ 10 →
        (fun z => responseWeight D z * signedClassIntegrand D c z) =ᵐ[π]
          (fun z => responseWeight D z * pairedSignedClassV2 selection c z)

theorem classifyDistinctCreationV3_of_selectionAgreementV5
    (newPrice : ClassifySignedTermsDistinctCreationTermsV4Statement)
    (agreement : DistinctCreationSelectionAgreementV5Statement) :
    ClassifySignedTermsDistinctCreationTermsV3Statement := by
  intro β Cw Cg hβ hw hg
  obtain ⟨C, hC, hprice⟩ := newPrice β Cw Cg hβ hw hg
  refine ⟨C, hC, ?_⟩
  intro D K tag i E Kext Δ hD hdom
  obtain ⟨selection, hSelection⟩ := agreement D K tag i E Kext Δ Cw Cg hdom
  obtain ⟨h₇, h₈⟩ := hprice D K tag i E Kext Δ selection hD hdom
  have hEq (c : Fin 13) (hlo : 7 ≤ c.val) (hhi : c.val ≤ 10) :
      signedClassIntegral D c (orderedTest (extractIndexedV2 D E Kext)) =
        pairedSignedClassIntegralV2 selection c (orderedTest (extractIndexedV2 D E Kext)) :=
    integral_congr_ae (hSelection c hlo hhi)
  refine ⟨?_, fun c hlo hhi => ?_⟩
  · rw [hEq 7 (by decide) (by decide)]
    exact h₇
  · rw [hEq c (by omega) hhi]
    exact h₈ c hlo hhi

structure SignedDistinctRankCoverV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (c : Fin 13) (π : Measure (Level × Level)) where
  cover : SignedDistinctNativeCover selection c π
  rankTerm : (j : Fin cover.count) → SignedDistinctRankTermV5 selection (cover.row j).ranks c
  term_eq : ∀ j, (rankTerm j).term = (cover.row j).term

def SignedDistinctRankRowPricesV5Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ) (selection : ProtectedReuseSelectionV2 D),
      D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      ∀ c : Fin 13, 7 ≤ c.val → c.val ≤ 10 →
        ∃ (R : SignedDistinctRankCoverV5 selection c π) (price : Fin R.cover.count → ℝ),
          (∀ j, |(R.rankTerm j).term.integral π| ≤ price j) ∧
          (∑ j, price j) ≤ C * logSize D.N ^ C *
            (signedMesh D / (signedMass D * if c = 7 then signedBand D i else 1))

theorem signedDistinctNativeRowPrices_of_rankRowsV5 (native : SignedDistinctRankRowPricesV5Statement) :
    SignedDistinctNativeRowPricesStatement := by
  intro β Cw Cg hβ hw hg
  obtain ⟨C, hC, hRows⟩ := native β Cw Cg hβ hw hg
  refine ⟨C, hC, ?_⟩
  intro D K tag i E Kext Δ selection hD hd π c hlo hhi
  obtain ⟨R, price, hprice, htotal⟩ := hRows D K tag i E Kext Δ selection hD hd c hlo hhi
  exact ⟨R.cover, price, fun j => R.term_eq j ▸ hprice j, htotal⟩

theorem classifyDistinctCreationV4_of_rankRowsV5 (native : SignedDistinctRankRowPricesV5Statement) :
    ClassifySignedTermsDistinctCreationTermsV4Statement :=
  classifyDistinctCreationV4_of_rows (signedDistinctNativeRowPrices_of_rankRowsV5 native)

end SKUpper
