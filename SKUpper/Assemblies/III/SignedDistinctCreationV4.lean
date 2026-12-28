module
public import SKUpper.Assemblies.III.PairedSignedPartition
public import SKUpper.Statements.III.ClassifySignedTermsV3
public import SKUpper.Assemblies.III.ReceiveProjectionRawLawV3

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators Classical

namespace SKUpper

structure SignedDistinctNativeTerm {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (r : ℕ) (c : Fin 13) where
  occupied : Set (Marked.CreationLabels (Level × Level) r)
  occupiedMeasurable : MeasurableSet occupied
  active : ∀ z ∈ occupied, 0 < z.1.2 ∧ z.1.2 < z.1.1 ∧ z.1.1 < 1
  tied : Bool
  leftPart : OverlapPart
  rightPart : OverlapPart
  slot : Fin r
  first : ∀ z : occupied,
    let h := active z.1 z.2
    let A := selection z.1.1.1 z.1.1.2 h.1 h.2.1 h.2.2
    (if tied then A.tied.val else A.strict.val).FirstChoice
  second : ∀ z : occupied,
    let h := active z.1 z.2
    let A := selection z.1.1.1 z.1.1.2 h.1 h.2.1 h.2.2
    (if tied then A.tied.val else A.strict.val).SecondChoice (first z)
  attached : ∀ z : occupied,
    let h := active z.1 z.2
    let A := selection z.1.1.1 z.1.1.2 h.1 h.2.1 h.2.2
    let X := (if tied then A.tied.val else A.strict.val).summand (first z) (second z)
    (first z).creationRanks ++ (second z).creationRanks = List.ofFn z.1.2 ∧
    componentClass (!tied) (X.history.testedOrigin X.first)
      (X.history.testedOrigin X.second) leftPart rightPart .whole = some c ∧
    ∃ name, X.history.testedOrigin X.first = .drawn name (z.1.2 slot) ∨
      X.history.testedOrigin X.second = .drawn name (z.1.2 slot)

namespace SignedDistinctNativeTerm

variable {D : Trial} {selection : ProtectedReuseSelectionV2 D} {r : ℕ} {c : Fin 13}
  (P : SignedDistinctNativeTerm selection r c)

abbrev appends (z : P.occupied) : ConnectedAppends D 4 :=
  let h := P.active z.1 z.2
  let A := selection z.1.1.1 z.1.1.2 h.1 h.2.1 h.2.2
  if P.tied then A.tied.val else A.strict.val

def moves (z : P.occupied) : Marked.SourceMoves D 4 :=
  let A := P.appends z
  ⟨A.base, A.first, P.first z, A.second (P.first z), P.second z⟩

def summand (z : P.occupied) := (P.appends z).summand (P.first z) (P.second z)

def outside (z : P.occupied) : ℝ :=
  (if P.tied then 1 else -1) * responseWeight D z.1.1 * sourcePrefactor D true *
    scalarSourceCumulant D (P.summand z) 0 1

def coefficient (z : Marked.CreationLabels (Level × Level) r) : ℝ :=
  if h : z ∈ P.occupied then P.outside ⟨z,h⟩ * (P.moves ⟨z,h⟩).coefficient else 0

def readout (z : P.occupied) (y : ObservedTreeSample D.N (P.summand z).arity 3) :
    PUnit.{1} × ℝ × ℝ :=
  let X := P.summand z
  let G := X.history.original
  (PUnit.unit, physicalProtectedPart z.1.1.2 X y .whole *
    physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) P.leftPart,
    physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) P.rightPart)

def integrand (z : Marked.CreationLabels (Level × Level) r) : ℝ :=
  if h : z ∈ P.occupied then P.coefficient z *
    physicalComponentMoment (D := D) z.1.2 (P.summand ⟨z,h⟩) P.leftPart P.rightPart .whole
  else 0

def integral (π : Measure (Level × Level)) : ℝ :=
  ∫ z, P.integrand z ∂Marked.creationMeasure π D.s r P.occupied

def BindsRaw {B : Type} [MeasurableSpace B] {u : ℕ}
    (π : Measure (Level × Level))
    (Q : Marked.RawNativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)) : Prop :=
  Q.finite.base = π ∧ Q.finite.original = id ∧ Q.finite.occupied = P.occupied ∧
  Q.finite.slot = P.slot ∧
  ∀ y, ∀ hy : y ∈ P.occupied,
    let z : P.occupied := ⟨y,hy⟩
    Q.finite.source y = P.moves z ∧ Q.finite.outside y = P.outside z ∧
    Measurable (P.readout z) ∧
    Q.finite.paying.testLaw y = (physicalSummandLaw D (P.summand z) 2 3).map (P.readout z)

theorem integral_eq_paying {B : Type} [MeasurableSpace B] {u : ℕ}
    {π : Measure (Level × Level)}
    {Q : Marked.RawNativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)}
    (bind : P.BindsRaw π Q) :
    P.integral π =
      ∫ z, Q.paying.coefficient z * (∫ x, x.2.1 * x.2.2 ∂Q.paying.testLaw z) ∂Q.paying.law := by
  obtain ⟨hbase, _, hoccupied, _, hsource⟩ := bind
  have hLaw : Q.paying.law = Marked.creationMeasure π D.s r P.occupied := by
    change Q.finite.toNativeSourcePiece.paying.law = _
    rw [Marked.NativeSourcePiece.paying_law, hbase, hoccupied]
  unfold integral
  rw [hLaw]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem P.occupiedMeasurable] with z hz
  obtain ⟨hmove, hout, hmeas, hlaw⟩ := hsource z hz
  have hq : z ∈ Q.finite.occupied := hoccupied.symm ▸ hz
  let mulRead := fun b : PUnit.{1} × ℝ × ℝ => b.2.1 * b.2.2
  have hm : Measurable mulRead := measurable_snd.fst.mul measurable_snd.snd
  have hproject := Q.finite_test_projection hq
  have he :
      (∫ x, x.2.1 * x.2.2 ∂Q.paying.testLaw z) =
        physicalComponentMoment (D := D) z.1.2 (P.summand ⟨z,hz⟩) P.leftPart P.rightPart .whole := by
    calc
      _ = ∫ x, mulRead x ∂Q.finite.paying.testLaw z := by
        rw [← hproject, integral_map (measurable_const.prodMk measurable_snd).aemeasurable
          hm.aestronglyMeasurable]
      _ = _ := by
        rw [hlaw, integral_map hmeas.aemeasurable hm.aestronglyMeasurable]
        rfl
  simp only [integrand, coefficient, dite_eq_left hz, he]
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
    P.integral π =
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
      payBand rankBand K π basePrice price variation ε T P.tied v a)
    (hprod : ∀ iw ∈ A.orderPiece, Integrable
      (fun x => a iw (R.observe iw x) * F.terminal iw x) (R.actual : Measure Ω)) :
    P.integral π = ∫ iw in A.orderPiece, A.coefficient iw.1 iw.2 *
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
      payBand rankBand K π basePrice price variation ε T P.tied v a)
    (hprod : ∀ iw ∈ A.orderPiece, Integrable
      (fun x => a iw.swap (R.observe iw.swap x) * F.terminal iw.swap x) (R.actual : Measure Ω)) :
    P.integral π = ∫ iw in A.orderPiece, A.coefficient iw.1 iw.2 *
      (∫ x, F.pay iw.2 x * (R.model : Measure Γ)[F.test iw.1 | R.modelPrefix
        (C.rankDeparture iw.2)] x ∂(R.model : Measure Γ)) ∂A.base.prod (freeRanks D.s) := by
  rw [P.integral_eq_chart native recv.chart]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem A.orderMeasurable] with iw hiw
  have hwi : (iw.2, iw.1) ∈ Prod.swap ⁻¹' A.orderPiece := by simpa using hiw
  have he := Marked.moving_family_transfer_at recv.family recv.retainedFactor hwi (hprod iw hiw)
  simpa only [mul_comm (F.terminal _ _)] using congrArg (A.coefficient iw.1 iw.2 * ·) he

end Moving
end SignedDistinctNativeTerm

def ClassifySignedTermsDistinctCreationTermsV4Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ) (selection : ProtectedReuseSelectionV2 D),
      D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      let L := C * logSize D.N ^ C
      |pairedSignedClassIntegralV2 selection 7 π| ≤
        L * (signedMesh D / (signedMass D * signedBand D i)) ∧
      ∀ c : Fin 13, 8 ≤ c.val → c.val ≤ 10 →
        |pairedSignedClassIntegralV2 selection c π| ≤ L * (signedMesh D / signedMass D)

structure SignedDistinctNativeRow {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (c : Fin 13) (π : Measure (Level × Level)) where
  ranks : ℕ
  term : SignedDistinctNativeTerm selection ranks c
  integrable : Integrable term.integrand (Marked.creationMeasure π D.s ranks term.occupied)

namespace SignedDistinctNativeRow

variable {D : Trial} {selection : ProtectedReuseSelectionV2 D} {c : Fin 13}
  {π : Measure (Level × Level)} (R : SignedDistinctNativeRow selection c π)

def fiber (z : Level × Level) : ℝ :=
  ∫ y, R.term.integrand (z,y) ∂Measure.pi (fun _ : Fin R.ranks => freeRanks D.s)

private theorem full_integrable :
    Integrable R.term.integrand (π.prod (Measure.pi fun _ : Fin R.ranks => freeRanks D.s)) := by
  have he : R.term.occupied.indicator R.term.integrand = R.term.integrand := by
    funext z
    by_cases hz : z ∈ R.term.occupied <;>
      simp [hz, SignedDistinctNativeTerm.integrand]
  rw [← he]
  exact (integrable_indicator_iff R.term.occupiedMeasurable).2 R.integrable

theorem fiber_integrable [SFinite π] : Integrable R.fiber π := by
  have : IsFiniteMeasure (freeRanks D.s) := ⟨by simp [freeRanks, Real.volume_Ioo]⟩
  exact R.full_integrable.integral_prod_left

theorem integrate_fiber [SFinite π] : (∫ z, R.fiber z ∂π) = R.term.integral π := by
  have : IsFiniteMeasure (freeRanks D.s) := ⟨by simp [freeRanks, Real.volume_Ioo]⟩
  unfold fiber SignedDistinctNativeTerm.integral
  rw [← integral_prod _ R.full_integrable]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by simp [SignedDistinctNativeTerm.integrand, hz])).symm

end SignedDistinctNativeRow

structure SignedDistinctNativeCover {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (c : Fin 13) (π : Measure (Level × Level)) where
  count : ℕ
  row : Fin count → SignedDistinctNativeRow selection c π
  exactRows : ∀ᵐ z ∂π, responseWeight D z * pairedSignedClassV2 selection c z =
    ∑ j : Fin count, (row j).fiber z

theorem SignedDistinctNativeCover.integral_eq_sum {D : Trial}
    {selection : ProtectedReuseSelectionV2 D} {c : Fin 13}
    {π : Measure (Level × Level)} [SFinite π] (Q : SignedDistinctNativeCover selection c π) :
    pairedSignedClassIntegralV2 selection c π = ∑ j : Fin Q.count, (Q.row j).term.integral π := by
  unfold pairedSignedClassIntegralV2 weightedResponseIntegral
  rw [integral_congr_ae Q.exactRows, integral_finsetSum _ (fun j _ => (Q.row j).fiber_integrable)]
  simp_rw [SignedDistinctNativeRow.integrate_fiber]

def SignedDistinctNativeRowPricesStatement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ) (selection : ProtectedReuseSelectionV2 D),
      D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      ∀ c : Fin 13, 7 ≤ c.val → c.val ≤ 10 →
        ∃ (cover : SignedDistinctNativeCover selection c π) (price : Fin cover.count → ℝ),
          (∀ j, |(cover.row j).term.integral π| ≤ price j) ∧
          (∑ j, price j) ≤ C * logSize D.N ^ C *
            (signedMesh D / (signedMass D * if c = 7 then signedBand D i else 1))

theorem classifyDistinctCreationV4_of_rows (native : SignedDistinctNativeRowPricesStatement) :
    ClassifySignedTermsDistinctCreationTermsV4Statement := by
  intro β Cw Cg hβ hw hg
  obtain ⟨C, hC, hRows⟩ := native β Cw Cg hβ hw hg
  refine ⟨C, hC, ?_⟩
  intro D K tag i E Kext Δ selection hD domain
  let π := orderedTest (extractIndexedV2 D E Kext)
  have hdom := domain.1
  obtain ⟨_, _, _, _, _, _, ⟨src, phys, cdf₀, edge⟩, _, hsnd, _⟩ := hdom
  have hfin : IsFiniteMeasure π := ⟨by
    rw [← Set.preimage_univ (f := Prod.snd), ← Measure.map_apply measurable_snd MeasurableSet.univ]
    exact (hsnd.trans (edge.1.trans Measure.restrict_le_self) univ).trans_lt (freeMeasure_univ_lt_top D)⟩
  have h (c : Fin 13) (hlo : 7 ≤ c.val) (hhi : c.val ≤ 10) :
      |pairedSignedClassIntegralV2 selection c π| ≤ C * logSize D.N ^ C *
        (signedMesh D / (signedMass D * if c = 7 then signedBand D i else 1)) := by
    obtain ⟨cover, price, hprice, htot⟩ := hRows D K tag i E Kext Δ selection hD domain c hlo hhi
    rw [cover.integral_eq_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hprice j).trans htot)
  refine ⟨?_, fun c hlo hhi => ?_⟩
  · simpa using h 7 (by decide) (by decide)
  · have hne : c ≠ 7 := by
      rintro rfl
      omega
    simpa [hne] using h c (by omega) hhi

end SKUpper
