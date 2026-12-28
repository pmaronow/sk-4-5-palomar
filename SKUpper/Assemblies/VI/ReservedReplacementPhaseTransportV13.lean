module
public import SKUpper.Assemblies.VI.ReservedInvertibleRankTransportV13
public import SKUpper.Assemblies.VI.ReservedReplacementTransportV11
public import SKUpper.Assemblies.VI.ReservedCanonicalConnectedMasksV11
public import SKUpper.Statements.VI.ReservedReceiverCoherentV4
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical

namespace SKUpper

theorem reservedReplacement_firstMaskV13 (strict : Bool) (O Q : TestedOrigin) :
    (componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn O) ↔
      componentClass strict O Q .prefix .thermal .whole = some 6 := by
  cases strict <;> cases O <;> cases Q <;> simp [componentClass,isDrawn]

theorem reservedReplacement_secondMaskV13 (strict : Bool) (O Q : TestedOrigin) :
    (componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn Q) ↔
      componentClass strict O Q .thermal .prefix .whole = some 6 := by
  cases strict <;> cases O <;> cases Q <;> simp [componentClass,isDrawn]

def reservedReplacementTermV13 (D : Trial) (q : Level) (a : ℝ) (rawError : Bool)
    {H : HistoryTree 4} (X : ConnectedSummand H) : ℝ :=
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  scalarSourceCumulant D X 0 1 *
    (if componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn O then
      reservedReplacementMoment (D := D) q a X true .prefix rawError +
        reservedReplacementMoment (D := D) q a X true .thermal rawError
    else if componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn Q then
      reservedReplacementMoment (D := D) q a X false .prefix rawError +
        reservedReplacementMoment (D := D) q a X false .thermal rawError
    else 0)

theorem ReservedClassTermRelabelV6.replacement_eqV13 {D : Trial} {strict : Bool}
    {H J : HistoryTree 4} {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : ReservedClassTermRelabelV6 D strict 6 X Y)
    (clock : VarianceClockGeometry D) (row : AdmissibleRow (responseScalarRow D))
    (matchLaw : MatchLabelledAncestorLevelsStatement) (q : Level) (a : ℝ) (rawError : Bool) :
    reservedReplacementTermV13 D q a rawError X = reservedReplacementTermV13 D q a rawError Y := by
  simp only [reservedReplacementTermV13, R.scalar_eq clock row matchLaw,
    reservedReplacement_firstMaskV13 strict, reservedReplacement_secondMaskV13 strict,
    R.selected, R.reservedReplacementMoment_eqV11]

structure ReservedInvertibleConnectedTransportV13 (D : Trial) (strict : Bool)
    (A B : ConnectedAppends D 4) where
  first : ReservedMoveTransportV6 D A.base B.base
  firstInverse : first.HasRankInverseV13
  second : ReservedWithinMoveAEV6 D A.base (fun u =>
    ∃ next : ReservedMoveTransportV6 D (u.apply A.first).after ((first.move u).apply B.first).after,
      next.HasRankInverseV13 ∧
        ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v =>
          Nonempty (ReservedClassTermRelabelV6 D strict 6 (A.summand u v)
            (B.summand (first.move u) (next.move v)))))

theorem ReservedInvertibleConnectedTransportV13.integral_eqV13 {D : Trial} {strict : Bool}
    {A B : ConnectedAppends D 4} (R : ReservedInvertibleConnectedTransportV13 D strict A B)
    (term : {H : HistoryTree 4} → ConnectedSummand H → ℝ)
    (same : ∀ {H J : HistoryTree 4} {X : ConnectedSummand H} {Y : ConnectedSummand J},
      ReservedClassTermRelabelV6 D strict 6 X Y → term X = term Y) :
    A.integral (fun u v => term (A.summand u v)) =
      B.integral (fun u v => term (B.summand u v)) := by
  let F (u : A.FirstChoice) := withinMoveIntegral (D := D) (u.apply A.first).after
    (fun v => term (A.summand u v))
  let G (u : B.FirstChoice) := withinMoveIntegral (D := D) (u.apply B.first).after
    (fun v => term (B.summand u v))
  have inner : ReservedWithinMoveAEV6 D A.base (fun u => F u = G (R.first.move u)) := by
    apply R.second.mono
    intro u receipt
    obtain ⟨next,inverse,law⟩ := receipt
    apply next.within_eq_of_inverse_congrV13 inverse
    exact law.mono fun v ⟨r⟩ => same r
  exact R.first.within_eq_of_inverse_congrV13 R.firstInverse inner

theorem ReservedInvertibleConnectedTransportV13.replacement_eq {D : Trial} {strict : Bool}
    {A B : ConnectedAppends D 4} (R : ReservedInvertibleConnectedTransportV13 D strict A B)
    (clock : VarianceClockGeometry D) (row : AdmissibleRow (responseScalarRow D))
    (matchLaw : MatchLabelledAncestorLevelsStatement) (q : Level) (a : ℝ) (rawError : Bool) :
    reservedReplacementWith D q a A rawError = reservedReplacementWith D q a B rawError :=
  congrArg (sourcePrefactor D true * ·)
    (R.integral_eqV13 (reservedReplacementTermV13 D q a rawError)
      (fun r => r.replacement_eqV13 clock row matchLaw q a rawError))

def reservedInvertibleConnectedTransport_of_canonicalV13 {D : Trial}
    (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton)
    (names : ∀ i, R.spin i = i) (strict : Bool)
    (laws : ReservedCanonicalConnectedTestLawsV9 A B R strict 6) :
    ReservedInvertibleConnectedTransportV13 D strict A B where
  first := R.moveTransport
  firstInverse := R.hasRankInverseV13
  second := by
    apply (reservedWithinMove_ae_legalV9 D A.base (by decide)).mono
    intro u hu
    let f := reservedCanonicalFirstRelabelV9 A B R u hu
    refine ⟨f.geometry.moveTransport,f.geometry.hasRankInverseV13,?_⟩
    have arity : 0 < (u.apply A.first).arity :=
      Nat.zero_lt_of_lt ((u.apply A.first).keep.spin 0).isLt
    apply (reservedWithinMove_ae_legalV9 D (u.apply A.first).after arity).mono
    intro v hv
    have n := reservedCanonicalSummand_namesAndMeetsV9 A B R names u hu v hv
    have t := laws u hu v hv
    exact ⟨⟨(reservedCanonicalSecondRelabelV9 A B R u hu v hv).geometry.spin,
      n.1,n.2.1,n.2.2.1,n.2.2.2,t.1,t.2⟩⟩

theorem reservedInvertibleTiedTransportV13 {D : Trial} {q : Level}
    (hq : 0 < q) (h1 : q < 1) (A B : protectedAppendsChoice D q q) :
    Nonempty (ReservedInvertibleConnectedTransportV13 D false A.val B.val) := by
  obtain ⟨R,names⟩ := reservedProtectedTiedSkeletonRelabelV8 hq h1 A B
  have tied : false = true → q < q := fun h => (Bool.false_ne_true h).elim
  exact ⟨reservedInvertibleConnectedTransport_of_canonicalV13 A.val B.val R names false
    (reservedProtectedConnectedTestLawsV11 A B R names false tied 6)⟩

theorem reservedReplacementTied_eqV13 {D : Trial} {q : Level}
    (hq : 0 < q) (h1 : q < 1) (A B : protectedAppendsChoice D q q)
    (clock : VarianceClockGeometry D) (row : AdmissibleRow (responseScalarRow D))
    (matchLaw : MatchLabelledAncestorLevelsStatement) (a : ℝ) (rawError : Bool) :
    reservedReplacementWith D q a A.val rawError = reservedReplacementWith D q a B.val rawError :=
  (reservedInvertibleTiedTransportV13 hq h1 A B).elim fun R =>
    R.replacement_eq clock row matchLaw q a rawError

structure ReservedReplacementStrictSpanV13 {D : Trial}
    (A B : ConnectedAppends D 4) where
  common : ConnectedAppends D 4
  fromReference : ReservedInvertibleConnectedTransportV13 D true A common
  fromPaired : ReservedInvertibleConnectedTransportV13 D true B common

def ReservedReplacementStrictSpanV13Statement : Prop :=
  ∀ (D : Trial) {p q : Level}, 0 < q → q < p → p < 1 →
    ∀ A B : protectedAppendsChoice D p q, Nonempty (ReservedReplacementStrictSpanV13 A.val B.val)

private theorem reservedReplacement_referenceValuesV13
    (strict : ReservedReplacementStrictSpanV13Statement)
    {D : Trial} (clock : VarianceClockGeometry D) (row : AdmissibleRow (responseScalarRow D))
    (matchLaw : MatchLabelledAncestorLevelsStatement) {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (A : protectedAppendsChoice D p q) (B : protectedAppendsChoice D q q)
    (a : ℝ) (rawError : Bool) :
    withProtectedAppends D q q (fun U => reservedReplacementWith D q a U rawError) -
      withProtectedAppends D p q (fun U => reservedReplacementWith D q a U rawError) =
    reservedReplacementWith D q a B.val rawError - reservedReplacementWith D q a A.val rawError := by
  have hA : Nonempty (protectedAppendsChoice D p q) := ⟨A⟩
  have hB : Nonempty (protectedAppendsChoice D q q) := ⟨B⟩
  rw [withProtectedAppends, withProtectedAppends, dite_eq_left hA, dite_eq_left hB]
  have tiedValue := reservedReplacementTied_eqV13 hq (hqp.trans hp)
    (Classical.choice hB) B clock row matchLaw a rawError
  obtain ⟨span⟩ := strict D hq hqp hp (Classical.choice hA) A
  have strictValue := (span.fromReference.replacement_eq clock row matchLaw q a rawError).trans
    (span.fromPaired.replacement_eq clock row matchLaw q a rawError).symm
  rw [tiedValue,strictValue]

theorem reservedReplacementReferenceDifferenceV4_of_strictSpanV13
    (strict : ReservedReplacementStrictSpanV13Statement)
    (variance : VarianceMapTransportStatement) (matchLaw : MatchLabelledAncestorLevelsStatement) :
    ReservedReplacementReferenceDifferenceV4Statement := by
  intro D K i E precision X test nonzero B exterior a ha C V receiver rawError z
  obtain ⟨clock,mass⟩ := trialClock_for_reservedTestV4 variance test
  have ordered := receiver.cover.paired.ordered z.val z.property
  exact reservedReplacement_referenceValuesV13 strict clock
    (responseScalarRow_admissibleV4 D clock mass) matchLaw ordered.1 ordered.2.1 ordered.2.2
    (receiver.cover.paired.strict z) (receiver.cover.paired.tied z) (min a 1) rawError

end SKUpper
