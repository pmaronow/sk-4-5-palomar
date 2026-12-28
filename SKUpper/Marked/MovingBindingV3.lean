module
public import SKUpper.Marked.RawSourceBinding

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

structure RawChartObservation {D : Trial} {I J Ω B : Type}
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace B]
    {k m c u l : ℕ} {row : CascadeRow m} (P : RawNativeSourcePiece D I B k m c u l row)
    (A : TwoAppendChart D J k) (Q : ProbabilityMeasure Ω) (record : J × ℝ → CreationLabels I c) where
  sample : (iw : J × ℝ) → Ω → RepresentativeNativeSample m (P.finite.rawTree (record iw))
  sampleMeasurable : ∀ iw ∈ A.orderPiece, Measurable (sample iw)
  actualLaw : ∀ iw ∈ A.orderPiece, let G := P.finite.rawTree (record iw)
    (Q : Measure Ω).map (sample iw) = rawLaw row G.level G.tree
  entryLevel : CreationLabels I c → Level
  stem : (y : CreationLabels I c) → Fin (P.finite.source y).second.arity
  sideCount : CreationLabels I c → ℕ
  side : (y : CreationLabels I c) → Fin (sideCount y) → Fin (P.finite.source y).second.arity
  sideLeavesStem : ∀ y a, side y a ≠ stem y

@[instance_reducible] def RawChartObservation.rawPrefix {D : Trial} {I J Ω B : Type}
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace B]
    {k m c u l : ℕ} {row : CascadeRow m} {P : RawNativeSourcePiece D I B k m c u l row}
    {A : TwoAppendChart D J k} {Q : ProbabilityMeasure Ω} {record : J × ℝ → CreationLabels I c}
    (Z : RawChartObservation P A Q record) (iw : J × ℝ) (q : Level) : MeasurableSpace Ω :=
  let y := record iw
  let G := P.finite.rawTree y
  revealedRawPrefix (fun x => (Z.sample iw x).1)
    (fun r x => fieldAlong row G.level G.tree (G.labels (Z.stem y)) 0 (Z.sample iw x).2 r)
    (Z.sideCount y) (fun a => meetLevel G.level (G.labels (Z.stem y)) (G.labels (Z.side y a)))
    (fun a x => spinAt (E := VectorBrownianSample m) (S := Configuration m)
      (G.labels (Z.side y a)) (Z.sample iw x).2) q

structure RawSourceChartBound {D : Trial} {I J Ω B : Type}
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace B]
    {k m c u l : ℕ} {row : CascadeRow m} {P : RawNativeSourcePiece D I B k m c u l row}
    {A : TwoAppendChart D J k} {Q : ProbabilityMeasure Ω} {record : J × ℝ → CreationLabels I c}
    (X : ChartObservation A Q row u l) (Z : RawChartObservation P A Q record)
    (readout : J × ℝ → Ω → B × ℝ × ℝ) : Prop where
  recordMeasurable : Measurable record
  coefficientMeasurable : Measurable P.paying.coefficient
  exteriorMeasurable : Measurable P.paying.exterior
  rankMeasurable : Measurable P.paying.rank
  payingLaw : ((A.base.prod (freeRanks D.s)).restrict A.orderPiece).map record = P.paying.law
  payingCoordinates : ∀ᵐ iw ∂((A.base.prod (freeRanks D.s)).restrict A.orderPiece),
    A.coefficient iw.1 iw.2 = P.paying.coefficient (record iw) ∧
    A.original iw.1 = P.paying.exterior (record iw) ∧ iw.2 = P.paying.rank (record iw)
  source : CarriesSource A P.finite.source record P.finite.slot.val
  path : X.path = P.finite.path
  occupied : ∀ iw ∈ A.orderPiece, record iw ∈ P.finite.occupied
  outside : ∀ iw ∈ A.orderPiece, A.outside iw.1 iw.2 = P.finite.outside (record iw)
  draw : ∀ iw ∈ A.orderPiece, ∀ i, (X.draw iw.1 iw.2 i).val = (P.finite.draw (record iw) i).val
  mark : ∀ iw ∈ A.orderPiece, X.mark iw.1 iw.2 = P.finite.mark (record iw)
  finiteSample : ∀ iw ∈ A.orderPiece, ∀ x,
    X.sample iw x = P.finite.finiteRead (record iw) (Z.sample iw x)
  readout_eq : ∀ iw ∈ A.orderPiece, ∀ x,
    readout iw x = (P.observe (record iw) (Z.sample iw x), (P.finite.test (record iw) (X.sample iw x)).2)

namespace RawSourceChartBound

variable {D : Trial} {I J Ω B : Type}
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace B]
  {k m c u l : ℕ} {row : CascadeRow m} {P : RawNativeSourcePiece D I B k m c u l row}
  {A : TwoAppendChart D J k} {Q : ProbabilityMeasure Ω} {record : J × ℝ → CreationLabels I c}
  {X : ChartObservation A Q row u l} {Z : RawChartObservation P A Q record}
  {readout : J × ℝ → Ω → B × ℝ × ℝ} (h : RawSourceChartBound X Z readout)

include h

theorem readout_comp {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) :
    readout iw = P.read (record iw) ∘ Z.sample iw := by
  funext x
  rw [h.readout_eq iw hiw x, h.finiteSample iw hiw x]
  rfl

theorem retained_read {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) :
    (fun x => (readout iw x).1) = P.observe (record iw) ∘ Z.sample iw := by
  funext x
  exact congrArg Prod.fst (h.readout_eq iw hiw x)

theorem readout_measurable {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) : Measurable (readout iw) := by
  rw [h.readout_comp hiw]
  exact (P.measurable_read (h.occupied iw hiw)).comp (Z.sampleMeasurable iw hiw)

theorem readout_law {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) :
    (Q : Measure Ω).map (readout iw) = P.paying.testLaw (record iw) := by
  rw [h.readout_comp hiw, ← Measure.map_map (P.measurable_read (h.occupied iw hiw))
    (Z.sampleMeasurable iw hiw), Z.actualLaw iw hiw]
  rfl

theorem finite_test_projection {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) :
    (Q : Measure Ω).map (fun x => (PUnit.unit, (readout iw x).2)) =
      P.finite.paying.testLaw (record iw) := by
  change (Q : Measure Ω).map ((fun z : B × ℝ × ℝ => (PUnit.unit, z.2)) ∘ readout iw) = _
  rw [← Measure.map_map (measurable_const.prodMk measurable_snd) (h.readout_measurable hiw),
    h.readout_law hiw, P.finite_test_projection (h.occupied iw hiw)]

theorem realizes : A.Realizes P.paying record (fun iw => (Q : Measure Ω).map (readout iw)) := by
  refine ⟨h.recordMeasurable, h.coefficientMeasurable, h.exteriorMeasurable, h.rankMeasurable,
    h.payingLaw, ?_⟩
  filter_upwards [h.payingCoordinates, ae_restrict_mem A.orderMeasurable] with iw hc hiw
  exact ⟨hc.1, hc.2.1, hc.2.2, h.readout_law hiw⟩

theorem finite_chart : P.finite.ChartBound A Q X record
    (fun iw x => (PUnit.unit, (readout iw x).2)) := by
  refine ⟨?_, h.source, h.path, ?_⟩
  · refine ⟨h.recordMeasurable, h.coefficientMeasurable, h.exteriorMeasurable, h.rankMeasurable,
      h.payingLaw, ?_⟩
    filter_upwards [h.payingCoordinates, ae_restrict_mem A.orderMeasurable] with iw hc hiw
    exact ⟨hc.1, hc.2.1, hc.2.2, h.finite_test_projection hiw⟩
  · intro iw hiw
    refine ⟨h.occupied iw hiw, h.outside iw hiw, h.draw iw hiw, h.mark iw hiw, fun x => ?_⟩
    have hs : (readout iw x).2 = (P.finite.test (record iw) (X.sample iw x)).2 :=
      congrArg (fun z : B × ℝ × ℝ => z.2) (h.readout_eq iw hiw x)
    exact Prod.ext (Subsingleton.elim _ _) hs

end RawSourceChartBound

structure BoundForwardChartReceivesV3 {D : Trial} {I J Ω Γ B E : Type}
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace B] [MeasurableSpace E] {k m n c u l : ℕ} {row : CascadeRow m}
    (P : RawNativeSourcePiece D I B k m c u l row) (A : TwoAppendChart D J k)
    (record : J × ℝ → CreationLabels I c) (R : RetainedData (J × ℝ) Ω Γ B)
    (X : ChartObservation A R.actual row u l) (Z : RawChartObservation P A R.actual record)
    (modelRow : CascadeRow n) (H : RepresentativeHistory R.model modelRow E)
    (F : ReceivingExperiment J ℝ Ω Γ B E) (data : J × ℝ → H.Sample → B)
    (pay : J → H.Sample → ℝ) (test : ℝ → H.Sample → ℝ)
    (C : ChronologyChoice J) (payBand rankBand K : ℕ) (π : Measure (Level × Level))
    (basePrice price variation ε T : ℝ) (tied : Bool) (v a : J × ℝ → B → ℝ) : Prop where
  chart : RawSourceChartBound X Z (fun iw x => (R.observe iw x, a iw (R.observe iw x), F.terminal iw x))
  plan : F.plan.realized H
  designated : DesignatedReceiverOn R A.orderPiece F.entry (fun iw => F.departure iw.1)
    F.actualData F.representativeData F.terminal F.terminal
  actualPrefix : ∀ iw ∈ A.orderPiece,
    F.entry iw = augmentedPast (R.actual : Measure Ω) (Z.rawPrefix iw) (Z.entryLevel (record iw))
  departure : ∀ iw ∈ A.orderPiece, C.exteriorDeparture iw.1 = F.departure iw.1
  representative : RepresentativeReceiverOn R modelRow H A.orderPiece data pay test F.pay F.test
  selectors : EvaluatedSelectorsV2 D payBand rankBand A.base A.original π basePrice price variation
    A.coefficient .forward C tied
  onRankBand : A.OnRankBand rankBand
  family : FamilyReceiver R A.base (freeRanks D.s) A.orderPiece C.exteriorDeparture F.terminal F.test v
  retainedFactor : FamilyRetainedFactor R A.orderPiece a F.pay
  precision : GridAtPrecision R.model R.modelPrefix C D.N K ε T
    (fun d h => forwardRankTerminal D rankBand d h F.test)

structure BoundReverseChartReceivesV3 {D : Trial} {I J Ω Γ B E : Type}
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace B] [MeasurableSpace E] {k m n c u l : ℕ} {row : CascadeRow m}
    (P : RawNativeSourcePiece D I B k m c u l row) (A : TwoAppendChart D J k)
    (record : J × ℝ → CreationLabels I c) (R : RetainedData (ℝ × J) Ω Γ B)
    (X : ChartObservation A R.actual row u l) (Z : RawChartObservation P A R.actual record)
    (modelRow : CascadeRow n) (H : RepresentativeHistory R.model modelRow E)
    (F : ReceivingExperiment ℝ J Ω Γ B E) (data : ℝ × J → H.Sample → B)
    (pay : ℝ → H.Sample → ℝ) (test : J → H.Sample → ℝ)
    (C : ChronologyChoice J) (payBand rankBand K : ℕ) (π : Measure (Level × Level))
    (basePrice price variation ε T : ℝ) (tied : Bool) (v a : ℝ × J → B → ℝ) : Prop where
  chart : RawSourceChartBound X Z (fun iw x => let wi := (iw.2, iw.1)
    (R.observe wi x, F.terminal wi x, a wi (R.observe wi x)))
  plan : F.plan.realized H
  designated : DesignatedReceiverOn R (Prod.swap ⁻¹' A.orderPiece) F.entry
    (fun wi => F.departure wi.1) F.actualData F.representativeData F.terminal F.terminal
  actualPrefix : ∀ iw ∈ A.orderPiece,
    F.entry iw.swap = augmentedPast (R.actual : Measure Ω) (Z.rawPrefix iw) (Z.entryLevel (record iw))
  departure : ∀ wi ∈ Prod.swap ⁻¹' A.orderPiece, C.rankDeparture wi.1 = F.departure wi.1
  representative : RepresentativeReceiverOn R modelRow H (Prod.swap ⁻¹' A.orderPiece) data pay test F.pay F.test
  selectors : EvaluatedSelectorsV2 D payBand rankBand A.base A.original π basePrice price variation
    A.coefficient .reverse C tied
  onRankBand : A.OnRankBand rankBand
  family : FamilyReceiver R (freeRanks D.s) A.base (Prod.swap ⁻¹' A.orderPiece) C.rankDeparture
    F.terminal F.test v
  retainedFactor : FamilyRetainedFactor R (Prod.swap ⁻¹' A.orderPiece) a F.pay
  precision : GridAtPrecision R.model R.modelPrefix C D.N K ε T
    (fun d h => reverseRankTerminal A d h F.test)

namespace BoundForwardChartReceivesV3

variable {D : Trial} {I J Ω Γ B E : Type}
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace Γ]
  [MeasurableSpace B] [MeasurableSpace E] {k m n c u l : ℕ} {row : CascadeRow m}
  {P : RawNativeSourcePiece D I B k m c u l row} {A : TwoAppendChart D J k}
  {record : J × ℝ → CreationLabels I c} {R : RetainedData (J × ℝ) Ω Γ B}
  {X : ChartObservation A R.actual row u l} {Z : RawChartObservation P A R.actual record}
  {modelRow : CascadeRow n} {H : RepresentativeHistory R.model modelRow E}
  {F : ReceivingExperiment J ℝ Ω Γ B E} {data : J × ℝ → H.Sample → B}
  {pay : J → H.Sample → ℝ} {test : ℝ → H.Sample → ℝ}
  {C : ChronologyChoice J} {payBand rankBand K : ℕ} {π : Measure (Level × Level)}
  {basePrice price variation ε T : ℝ} {tied : Bool} {v a : J × ℝ → B → ℝ}
  (h : BoundForwardChartReceivesV3 P A record R X Z modelRow H F data pay test C payBand rankBand K
    π basePrice price variation ε T tied v a)

include h

theorem paying_transport : R.pay.map record = P.paying.law ∧
    Function.uncurry A.coefficient =ᵐ[R.pay] P.paying.coefficient ∘ record := by
  rw [h.family.2.1]
  exact ⟨h.chart.payingLaw, h.chart.payingCoordinates.mono (fun _ hc => hc.1)⟩

theorem prefixes {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) :
    F.entry iw = (R.separatorField iw).comap (P.observe (record iw) ∘ Z.sample iw) ⊔
      MeasurableSpace.generateFrom {S : Set Ω | (R.actual : Measure Ω) S = 0} ∧
    ∀ q, R.modelPrefix q = augmentedPast (R.model : Measure Γ) H.rawPrefix q := by
  have hobs : R.observe iw = P.observe (record iw) ∘ Z.sample iw := h.chart.retained_read hiw
  refine ⟨?_, fun q => ?_⟩
  · rw [← (h.designated iw hiw).1, actualSeparator, hobs]
  · rw [R.usualPrefix, h.representative.1]

theorem actual_separator {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) :
    actualSeparator R iw = augmentedPast (R.actual : Measure Ω) (Z.rawPrefix iw) (Z.entryLevel (record iw)) :=
  (h.designated iw hiw).1.trans (h.actualPrefix iw hiw)

end BoundForwardChartReceivesV3

namespace BoundReverseChartReceivesV3

variable {D : Trial} {I J Ω Γ B E : Type}
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace Γ]
  [MeasurableSpace B] [MeasurableSpace E] {k m n c u l : ℕ} {row : CascadeRow m}
  {P : RawNativeSourcePiece D I B k m c u l row} {A : TwoAppendChart D J k}
  {record : J × ℝ → CreationLabels I c} {R : RetainedData (ℝ × J) Ω Γ B}
  {X : ChartObservation A R.actual row u l} {Z : RawChartObservation P A R.actual record}
  {modelRow : CascadeRow n} {H : RepresentativeHistory R.model modelRow E}
  {F : ReceivingExperiment ℝ J Ω Γ B E} {data : ℝ × J → H.Sample → B}
  {pay : ℝ → H.Sample → ℝ} {test : J → H.Sample → ℝ}
  {C : ChronologyChoice J} {payBand rankBand K : ℕ} {π : Measure (Level × Level)}
  {basePrice price variation ε T : ℝ} {tied : Bool} {v a : ℝ × J → B → ℝ}
  (h : BoundReverseChartReceivesV3 P A record R X Z modelRow H F data pay test C payBand rankBand K
    π basePrice price variation ε T tied v a)

include h

theorem paying_transport [SFinite A.base] : R.pay.map (record ∘ Prod.swap) = P.paying.law ∧
    Function.uncurry A.coefficient ∘ Prod.swap =ᵐ[R.pay] P.paying.coefficient ∘ record ∘ Prod.swap := by
  have hfinite : IsFiniteMeasure (freeRanks D.s) := by
    constructor
    rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hswap : R.pay.map Prod.swap = (A.base.prod (freeRanks D.s)).restrict A.orderPiece := by
    rw [h.family.2.1, ← Measure.restrict_map measurable_swap A.orderMeasurable, Measure.prod_swap]
  constructor
  · rw [← Measure.map_map h.chart.recordMeasurable measurable_swap, hswap, h.chart.payingLaw]
  · have hc := h.chart.payingCoordinates.mono (fun _ he => he.1)
    rw [← hswap] at hc
    exact ae_of_ae_map measurable_swap.aemeasurable hc

theorem prefixes {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) :
    F.entry iw.swap = (R.separatorField iw.swap).comap (P.observe (record iw) ∘ Z.sample iw) ⊔
      MeasurableSpace.generateFrom {S : Set Ω | (R.actual : Measure Ω) S = 0} ∧
    ∀ q, R.modelPrefix q = augmentedPast (R.model : Measure Γ) H.rawPrefix q := by
  have hiw' : iw.swap ∈ Prod.swap ⁻¹' A.orderPiece := by simpa only [mem_preimage, Prod.swap_swap]
  have hobs : R.observe iw.swap = P.observe (record iw) ∘ Z.sample iw := h.chart.retained_read hiw
  refine ⟨?_, fun q => ?_⟩
  · rw [← (h.designated iw.swap hiw').1, actualSeparator, hobs]
  · rw [R.usualPrefix, h.representative.1]

theorem actual_separator {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) :
    actualSeparator R iw.swap = augmentedPast (R.actual : Measure Ω) (Z.rawPrefix iw) (Z.entryLevel (record iw)) := by
  have hiw' : iw.swap ∈ Prod.swap ⁻¹' A.orderPiece := by simpa only [mem_preimage, Prod.swap_swap]
  exact (h.designated iw.swap hiw').1.trans (h.actualPrefix iw hiw)

end BoundReverseChartReceivesV3

theorem moving_family_transfer_at {I J Ω Γ B : Type}
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace B] {R : RetainedData (I × J) Ω Γ B} {p : Measure I} {q : Measure J}
    {S : Set (I × J)} {d : I → Level} {Y : I × J → Ω → ℝ} {U : I → Γ → ℝ} {V : J → Γ → ℝ}
    {v a : I × J → B → ℝ} (family : FamilyReceiver R p q S d Y V v)
    (retained : FamilyRetainedFactor R S a U) {ij : I × J} (hij : ij ∈ S)
    (hprod : Integrable (fun x => a ij (R.observe ij x) * Y ij x) (R.actual : Measure Ω)) :
    (∫ x, a ij (R.observe ij x) * Y ij x ∂(R.actual : Measure Ω)) =
      ∫ x, U ij.1 x * (R.model : Measure Γ)[V ij.2 | R.modelPrefix (d ij.1)] x ∂(R.model : Measure Γ) := by
  let μ := (R.actual : Measure Ω)
  let ν := (R.model : Measure Γ)
  let f := fun b => a ij b * v ij b
  obtain ⟨_, _, _, _, _, hv, hfamily⟩ := family
  obtain ⟨_, hmatch, hY, _, hactual, hmodel⟩ := hfamily ij hij
  obtain ⟨ha, _, hfactor⟩ := retained
  obtain ⟨hf, hU⟩ := hfactor ij hij
  have hpair : Measurable (fun b : B => (ij, b)) := measurable_const.prodMk measurable_id
  have hm : Measurable f := (ha.comp hpair).mul (hv.comp hpair)
  have hobs : Measurable (R.observe ij) := R.observedMeasurable.comp (measurable_const.prodMk measurable_id)
  have hrep : Measurable (R.represent ij) := R.representedMeasurable.comp (measurable_const.prodMk measurable_id)
  have hpull := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hprod hY
  calc
    (∫ x, a ij (R.observe ij x) * Y ij x ∂μ) =
        ∫ x, μ[(fun x => a ij (R.observe ij x) * Y ij x) | R.actualField ij] x ∂μ :=
      (integral_condExp (R.actualSub ij)).symm
    _ = ∫ x, f (R.observe ij x) ∂μ := by
      apply integral_congr_ae (hpull.trans ?_)
      filter_upwards [hactual] with x hx
      exact congrArg (a ij (R.observe ij x) * ·) hx
    _ = ∫ x, f (R.represent ij x) ∂ν := by
      rw [← integral_map hobs.aemeasurable hm.aestronglyMeasurable, hmatch,
        integral_map hrep.aemeasurable hm.aestronglyMeasurable]
    _ = ∫ x, U ij.1 x * ν[V ij.2 | R.modelPrefix (d ij.1)] x ∂ν := by
      apply integral_congr_ae
      filter_upwards [hU, hmodel] with x hu hz
      exact congrArg₂ (· * ·) hu hz.symm

end SKUpper.Marked
