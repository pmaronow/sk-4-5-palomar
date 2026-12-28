module
public import SKUpper.MarkedAdapters.NativeThermalRawLawV3
public import SKUpper.MarkedAdapters.NativePhysicalTerminalV3
public import SKUpper.MarkedAdapters.ReservedThermalRetentionV3
public import SKUpper.MarkedAdapters.RetainedConditionalKernelV3
public import SKUpper.Definitions.Local.VI.ReservedReceivingV2

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.ReservedPairedNativePieceV3
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper Marked

theorem unusedThermalKernel_of_departureV3 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a false paired key)
    (y : P.native.occupied) (hρ : 0 < D.ρ) (retainStemSpin : Bool)
    (h : P.thermalDeparture y retainStemSpin) : P.unusedThermalKernel y retainStemSpin := by
  let R := physicalRow D
  let G := P.native.rawTree y
  let F := P.thermalPair y
  let leafA := G.labels F.1
  let b := G.labels F.2
  let c := P.thermalLevel y
  let fields := P.thermalSubfields y retainStemSpin
  let kept := P.thermalRetainedSampleV3 y
  let κ := rawThermalContinuationV3 R G.level G.tree leafA b
  let hR := physicalSourceRow_admissible D
  have hDistinct : leafA ≠ b := by
    let M := P.native.source y
    intro eq
    have hf : F.1 = F.2 := G.labels.injective eq
    cases hside : key.originalFirst
    · exact M.first.distinct (M.second.keep.spin_injective (by
        simpa only [F, thermalPair, hside, Bool.false_eq_true, ite_false, SourceMoves.reservedSummand] using hf))
    · exact M.second.distinct (by
        simpa only [F, thermalPair, hside, ite_true, SourceMoves.reservedSummand] using hf)
  let _ : IsProbabilityMeasure (P.thermalLaw y) :=
    (normalizedRowLawsV3.1 D.N R hR).2.2.2.2.2.2.2 G.depth G.level G.tree
      G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let Q : ProbabilityMeasure (P.ThermalSample y) := (P.thermalLaw y).toProbabilityMeasure
  let := rawThermalContinuationV3_markov R hR G.level G.tree leafA b
  refine ⟨Q,rfl,?_⟩
  have hJoint : (Q : Measure (P.ThermalSample y)).map (fun z => (kept z, P.thermalDraw y z)) =
      (Q : Measure (P.ThermalSample y)).map kept ⊗ₘ κ :=
    rawLaw_retainedThermalPairV3 R hR G.level G.schedule.2.1 G.schedule.1 G.schedule.2.2
      G.tree leafA b hDistinct
  have hState : Measurable[fields.entering] (fun z : P.ThermalSample y => (z.1,P.thermalEntry y z)) :=
    Measurable.of_comap_le le_sup_right
  have hκ (z : P.ThermalSample y) : κ (kept z) =
      thermalPairFromV3 R c (z.1,P.thermalEntry y z) := by
    change rawThermalContinuationV3 R G.level G.tree leafA b (rawThermalRetainedV3 G.level G.tree leafA b z) = _
    rw [rawThermalContinuationV3, Kernel.comap_apply, rawThermalEntryV3_retained R G.level G.schedule.1]
    rfl
  have hκFrom : Measurable[fields.entering] (fun z => κ (kept z)) := by
    simp_rw [hκ]
    exact (thermalPairFromV3 R c).measurable.comp hState
  have hField : fields.entering ≤ fields.kept := le_sup_left.trans le_sup_left
  have hFinal := compatibleContinuation_of_retainedKernelV3 Q kept (P.thermalDraw y)
    (P.measurable_thermalRetainedSampleV3 y) (measurable_rawThermalDrawV3 G.tree leafA b)
    κ hJoint fields.entering fields.kept hField (P.thermalSubfields_kept_le_retainedV3 y retainStemSpin h) hκFrom
  have hNative (z : P.ThermalSample y) : κ (kept z) =
      receivingPairKernel D c z.1 (P.thermalEntry y z) := by
    let := rowTerminalFromV3_markov R hR c
    rw [hκ, thermalPairFromV3, Kernel.prod_apply, receivingPairKernel,
      physicalRowTerminalFromV3_eq_receivingSpinKernel D hρ]
  have hNativeLaw : (fun z => κ (kept z)) =
      (fun z : P.ThermalSample y => receivingPairKernel D c z.1 (P.thermalEntry y z)) := funext hNative
  rw [hNativeLaw] at hFinal
  exact hFinal

end SKUpper.ReservedPairedNativePieceV3

namespace SKUpper

theorem reservedCoverUnusedThermalV3 {D : Trial} {π : Measure (Level × Level)}
    {payBand : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π payBand C V a) :
    ReservedCoverUnusedThermalV3 cover := by
  intro rawError K j piece hPay hRoute y
  rcases piece with ⟨key,term,bands,occurs,route,tiny,selected,parent,receives⟩
  change route = .unusedThermal at hRoute
  subst route
  change term.native.paying.law ≠ 0 at hPay
  simp only [ite_eq_right hPay] at receives
  obtain ⟨hRaw, _, _, hDeparture⟩ := receives
  subst rawError
  obtain ⟨keepStem, hKeepStem⟩ := hDeparture y
  exact ⟨keepStem, hKeepStem,
    term.unusedThermalKernel_of_departureV3 y cover.moment.2.2.1 keepStem hKeepStem⟩

end SKUpper
