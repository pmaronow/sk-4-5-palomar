module
public import SKUpper.Assemblies.III.SingleForkNearThermalV4
public import SKUpper.Statements.III.SingleForkRankChartsV4
public import SKUpper.Statements.III.SingleForkFarShellV2
public import SKUpper.Assemblies.III.SingleForkRawParityV4
import all SKUpper.Assemblies.III.SingleForkRawParityV4

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

structure SingleForkRestoredBindingV4 (D : Trial) where
  source : SingleForkRealizedSourceV4 D
  fresh : EqOn (oneOriginalBothFreshQuadratic D) source.bothFresh physicalInterior
  full : source.full =ᵐ[(freeMeasure D).restrict physicalInterior] oneOriginalQuadratic D
  original : source.bothOriginal =ᵐ[(freeMeasure D).restrict physicalInterior]
    singleForkFarBothOriginalQuadratic D
  prefixAgreement : source.taggedPrefix =ᵐ[(freeMeasure D).restrict physicalInterior]
    singleForkTaggedPrefixQuadratic D

def SingleForkRestoredBindingV4Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary → SectionFive D K tag →
    Nonempty (SingleForkRestoredBindingV4 D)

theorem singleForkBothFreshAlignmentV4_of_restored (binding : SingleForkRestoredBindingV4Statement) :
    SingleForkBothFreshAlignmentV4Statement := by
  intro D K tag htag hD
  obtain ⟨B⟩ := binding D K tag htag hD
  exact ⟨B.source, B.fresh⟩

private theorem SingleForkRestoredBindingV4.ae_fresh {D : Trial} (B : SingleForkRestoredBindingV4 D) :
    B.source.bothFresh =ᵐ[(freeMeasure D).restrict physicalInterior]
      oneOriginalBothFreshQuadratic D := by
  have hval : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  have hm : MeasurableSet physicalInterior :=
    (measurableSet_lt measurable_const hval).inter (measurableSet_lt hval measurable_const)
  exact (ae_restrict_mem hm).mono fun _ h => (B.fresh h).symm

private theorem SingleForkRestoredBindingV4.ae_mixed {D : Trial} (B : SingleForkRestoredBindingV4 D) :
    B.source.mixed =ᵐ[(freeMeasure D).restrict physicalInterior] singleForkFarMixedQuadratic D := by
  filter_upwards [B.full, B.ae_fresh, B.original] with q hq hf ho
  simp only [SingleForkRealizedSourceV4.mixed, singleForkFarMixedQuadratic, singleForkNearQuadratic,
    quadraticCorner, hq, hf, ho]

private theorem SingleForkRestoredBindingV4.ae_near {D : Trial} (B : SingleForkRestoredBindingV4 D) :
    B.source.nearRemainder =ᵐ[(freeMeasure D).restrict physicalInterior]
      singleForkNearPhysicalRemainder D := by
  filter_upwards [B.full, B.ae_fresh, B.prefixAgreement] with q hq hf hp
  simp only [SingleForkRealizedSourceV4.nearRemainder, singleForkNearPhysicalRemainder,
    singleForkNearQuadratic, quadraticCorner, hq, hf, hp]

theorem singleForkMixedThermalQuadraticPrice_of_realizedV4
    (binding : SingleForkRestoredBindingV4Statement) (price : SingleForkNearThermalPriceV4Statement) :
    SingleForkMixedThermalQuadraticPriceStatement := by
  intro β hβ
  obtain ⟨C, k, hC, hk, N₀, hPrice⟩ := price β hβ
  refine ⟨C, k, hC, hk, N₀, ?_⟩
  intro D K tag hβD hN htag hD j J hJ hband
  obtain ⟨B⟩ := binding D K tag htag hD
  obtain ⟨hInt, hBound⟩ := hPrice D K tag hβD hN htag hD B.source j J hJ hband
  have heq : B.source.nearRemainder =ᵐ[(freeMeasure D).restrict J] singleForkNearPhysicalRemainder D :=
    ae_mono (Measure.restrict_mono (hband.trans inter_subset_right) le_rfl) B.ae_near
  refine ⟨hInt.congr heq, ?_⟩
  rw [integral_congr_ae (heq.symm.mono fun _ h => congrArg abs h)]
  exact hBound

theorem singleForkFarShellMixedPrice_of_realizedV4
    (clock : VarianceMapTransportStatement) (binding : SingleForkRestoredBindingV4Statement)
    (price : SingleForkMixedPriceV4Statement) : SingleForkFarShellMixedPriceStatement := by
  intro β hβ
  obtain ⟨C, k, hC, hk, N₀, hPrice⟩ := price β hβ
  refine ⟨1, C, k, le_rfl, hC, hk, N₀, ?_⟩
  intro D K tag hβD hN _ htag hD j m hm
  obtain ⟨B⟩ := binding D K tag htag hD
  let I := farShell D j m K.far
  have hclock : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have h := clock D K tag hD
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact h
    | middle => exact h
  have hMap : Measurable (varianceMap D) := hclock.1.2.2.2.2.1.monotone.measurable
  have hI : MeasurableSet I := measurable_far_shell D j m K.far hclock.2.2.2.2.1.measurable hMap
  have hband : I ⊆ cdfBand D j ∩ physicalInterior := by
    rintro q ⟨hBand, _, hPos, hBelow, _⟩
    exact ⟨hBand, hPos, hBelow⟩
  obtain ⟨hInt, hBound⟩ := hPrice D K tag hβD hN htag hD B.source j I hI hband
  have heq : B.source.mixed =ᵐ[(freeMeasure D).restrict I] singleForkFarMixedQuadratic D :=
    ae_mono (Measure.restrict_mono (hband.trans inter_subset_right) le_rfl) B.ae_mixed
  refine ⟨hInt.congr heq, ?_⟩
  rw [integral_congr_ae (heq.symm.mono fun _ h => congrArg abs h)]
  exact hBound

theorem singleForkFarShellRawParity_of_realizedV4
    (binding : SingleForkRestoredBindingV4Statement) (price : SingleForkFarShellRawParityV4Statement) :
    SingleForkFarShellRawParityStatement := by
  intro β hβ
  obtain ⟨f, C, hf, hC, N₀, hPrice⟩ := price β hβ
  refine ⟨f, C, hf, hC, N₀, ?_⟩
  intro D K tag hβD hN hfar htag hD j m hm
  obtain ⟨B⟩ := binding D K tag htag hD
  obtain ⟨hMeas, hBound⟩ := hPrice D K tag hβD hN hfar htag hD B.source j m hm
  let I := farShell D j m K.far
  have hInterior : I ⊆ physicalInterior := by
    rintro q ⟨_, _, hPos, hBelow, _⟩
    exact ⟨hPos, hBelow⟩
  have heq : B.source.bothOriginal =ᵐ[(freeMeasure D).restrict I] singleForkFarBothOriginalQuadratic D :=
    ae_mono (Measure.restrict_mono hInterior le_rfl) B.original
  exact ⟨hMeas.congr heq, hBound.mp (heq.mono fun _ h hb => h ▸ hb)⟩

end SKUpper
