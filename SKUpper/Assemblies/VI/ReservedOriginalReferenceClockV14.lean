module

public import SKUpper.Assemblies.VI.ReservedInvertibleClassTransportV14
public import SKUpper.Assemblies.VI.ReservedPhaseReferenceV15
public import SKUpper.Assemblies.VI.ReservedClassSevenOriginalReferenceV4
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.Assemblies.VI.ReservedClassTermTransportV6
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators Classical ENNReal
namespace SKUpper

private theorem scalarRowAdmissible_of_identity {D : Trial}
    (hclock : varianceMap D = id) : AdmissibleRow (responseScalarRow D) := by
  have hFloor : imageProfile D ∈ scalarFloor D.s := by
    change ENNReal.ofReal D.s ≤ (imageProfile D : Measure Level) {zeroOverlap}
    rw [imageProfile, ProbabilityMeasure.toMeasure_map, hclock, Measure.map_id]
    exact D.profile.property
  have hspeed : 0 ≤ scalarSpeed D :=
    add_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (reservedIncidentVarianceBounds D).1
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, hFloor,
    fun _ => le_rfl, fun _ => ⟨by simp [responseScalarRow], ?_, ?_⟩⟩
  · exact fun a b h => mul_le_mul_of_nonneg_left h hspeed
  · refine ⟨⟨scalarSpeed D, hspeed⟩, lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_⟩
    change dist (scalarSpeed D * (a : ℝ)) (scalarSpeed D * (b : ℝ)) ≤
      scalarSpeed D * dist (a : ℝ) (b : ℝ)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hspeed]

namespace ReservedClassTermRelabelV6

variable {D : Trial} {strict : Bool} {c : Fin 13} {H J : HistoryTree 4}
  {X : ConnectedSummand H} {Y : ConnectedSummand J} (R : ReservedClassTermRelabelV6 D strict c X Y)

include R in

theorem scalar_eq_identityV14 (hclock : varianceMap D = id)
    (matchLaw : MatchLabelledAncestorLevelsStatement) :
    scalarSourceCumulant D X 0 1 = scalarSourceCumulant D Y 0 1 := by
  let A := responseScalarRow D
  let G := X.history.original
  let L := Y.history.original
  let G' : OriginalTree X.arity := ⟨L.depth,L.tree,L.level,L.schedule,R.spin.trans L.labels⟩
  have hmeet (i j : Fin X.arity) :
      meetLevel G.level (G.labels i) (G.labels j) =
        meetLevel G'.level (G'.labels i) (G'.labels j) := R.meets i j
  have hLaw : nativeSpinLaw A G = nativeSpinLaw A G' :=
    matchLaw 1 X.arity A (scalarRowAdmissible_of_identity hclock)
      (Nat.zero_lt_of_lt (X.original 0).isLt) G G' hmeet
  have hMoment (B : Finset (Fin 3)) : scalarPairMoment D X 0 1 B = scalarPairMoment D Y 0 1 B := by
    let test (σ : Fin X.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (X.pair 0 1 b).1 0) * Paper.spinSign (σ (X.pair 0 1 b).2 0)
    calc
      _ = ∫ σ, test σ ∂nativeSpinLaw A G := by
        rw [integral_nativeSpinLaw]
        simp only [scalarPairMoment, hclock, Function.id_comp]
        rfl
      _ = ∫ σ, test σ ∂nativeSpinLaw A G' := by rw [hLaw]
      _ = _ := by
        rw [integral_nativeSpinLaw]
        simp only [scalarPairMoment, hclock, Function.id_comp]
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp only [test, G', Equiv.trans_apply]
        apply Finset.prod_congr rfl
        intro b _
        have hl : R.spin (X.pair 0 1 b).1 = (Y.pair 0 1 b).1 := congrArg Prod.fst (R.pair 0 1 b)
        have hr : R.spin (X.pair 0 1 b).2 = (Y.pair 0 1 b).2 := congrArg Prod.snd (R.pair 0 1 b)
        rw [hl,hr]
  simp only [scalarSourceCumulant,hMoment]

end ReservedClassTermRelabelV6

theorem ReservedInvertibleClassTransportV14.classValue_of_trialV14
    {D : Trial} {A B : ConnectedAppends D 4} {strict : Bool} {c : Fin 13}
    (R : ReservedInvertibleClassTransportV14 D strict c A B) (q : Level)
    {K : Constants D.β} {tag : TrialClass} (domain : SectionFive D K tag)
    (variance : VarianceMapTransportStatement) (matchLaw : MatchLabelledAncestorLevelsStatement) :
    componentClassValueWith D q A strict c = componentClassValueWith D q B strict c := by
  have clock := variance D K tag domain
  rw [componentClassValueWith_eq_classTermsV6, componentClassValueWith_eq_classTermsV6]
  apply congrArg (sourcePrefactor D true * ·)
  apply R.integral_eq
  intro H J X Y relabel
  have scalar : scalarSourceCumulant D X 0 1 = scalarSourceCumulant D Y 0 1 := by
    cases tag
    · exact relabel.scalar_eq_identityV14 clock matchLaw
    · exact relabel.scalar_eq clock.1 (responseScalarRow_admissibleV4 D clock.1 clock.2) matchLaw
    · exact relabel.scalar_eq clock.1 (responseScalarRow_admissibleV4 D clock.1 clock.2) matchLaw
  simp only [reservedClassTermValueV6, scalar, relabel.selected, relabel.physical_eq]

theorem reservedClassSevenOriginalReferenceV4_of_classSpanV14
    (supply : ReservedStrictClassTransportSpanV14Statement) :
    ReservedClassSevenOriginalReferenceV4Statement := by
  intro D K tag dom p q hq hqp hp A B
  have variance := Marked.trialVarianceTransportV4
  have compare := Marked.matchLabelledAncestorLevelsV3
  rcases hqp.eq_or_lt with rfl | hlt
  · obtain ⟨R⟩ := reservedInvertibleTiedClassTransportV14 hq hp A B 6
    simpa only [lt_irrefl,decide_false] using R.classValue_of_trialV14 q dom.2.2 variance compare
  · obtain ⟨span⟩ := supply D hq hlt hp A B 6
    simpa only [hlt,decide_true] using
      (span.fromReference.classValue_of_trialV14 q dom.2.2 variance compare).trans
        (span.fromPaired.classValue_of_trialV14 q dom.2.2 variance compare).symm

theorem reservedClassSevenOriginalReferenceV4_of_deps : ReservedClassSevenOriginalReferenceV4Statement :=
  reservedClassSevenOriginalReferenceV4_of_classSpanV14 reservedStrictClassTransportSpanV14_of_nativePaddingV15

theorem reservedClassSevenOccupiedOriginalExhaustionV3_of_deps :
    SourceRealizationStatement → RowKernelStatement → RowPathCompositionStatement → RowSemigroupStatement →
      PhysicalSourceNativeForkV3Statement → PhysicalSourceTreePairV3Statement →
        ReservedClassSevenOccupiedOriginalExhaustionV3Statement :=
  fun _ row _ semigroup fork pair =>
    reservedClassSevenOccupiedOriginalExhaustionV3_of_referenceV4 row semigroup fork pair
      reservedClassSevenOriginalReferenceV4_of_deps

end SKUpper
