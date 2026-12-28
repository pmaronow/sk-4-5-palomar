module
public import SKUpper.Assemblies.VI.ReservedPaddingRankInverseV13
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace SKUpper

structure ReservedInvertibleClassTransportV14 (D : Trial) (strict : Bool) (c : Fin 13)
    (A B : ConnectedAppends D 4) where
  first : ReservedMoveTransportV6 D A.base B.base
  firstInverse : first.HasRankInverseV13
  second : ReservedWithinMoveAEV6 D A.base (fun u =>
    ∃ next : ReservedMoveTransportV6 D (u.apply A.first).after ((first.move u).apply B.first).after,
      next.HasRankInverseV13 ∧
        ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v =>
          Nonempty (ReservedClassTermRelabelV6 D strict c (A.summand u v)
            (B.summand (first.move u) (next.move v)))))

namespace ReservedInvertibleClassTransportV14

variable {D : Trial} {strict : Bool} {c : Fin 13} {A B C : ConnectedAppends D 4}

def toReplacement (R : ReservedInvertibleClassTransportV14 D strict 6 A B) :
    ReservedInvertibleConnectedTransportV13 D strict A B :=
  ⟨R.first,R.firstInverse,R.second⟩

def ofReplacement (R : ReservedInvertibleConnectedTransportV13 D strict A B) :
    ReservedInvertibleClassTransportV14 D strict 6 A B :=
  ⟨R.first,R.firstInverse,R.second⟩

def trans (R : ReservedInvertibleClassTransportV14 D strict c A B)
    (S : ReservedInvertibleClassTransportV14 D strict c B C) :
    ReservedInvertibleClassTransportV14 D strict c A C where
  first := R.first.transV10 S.first
  firstInverse := R.first.hasRankInverse_transV13 S.first R.firstInverse S.firstInverse
  second := by
    apply ReservedWithinMoveAEV6.of_and R.second (R.first.ae_pull S.second)
    intro u ra rb
    obtain ⟨M,mi,hM⟩ := ra
    obtain ⟨N,ni,hN⟩ := rb
    rw [ReservedMoveTransportV6.trans_moveV12]
    refine ⟨M.transV10 N,M.hasRankInverse_transV13 N mi ni,?_⟩
    apply ReservedWithinMoveAEV6.of_and hM (M.ae_pull hN)
    intro v p q
    rw [ReservedMoveTransportV6.trans_moveV12]
    exact ⟨p.some.transV12 q.some⟩

theorem integral_eq (R : ReservedInvertibleClassTransportV14 D strict c A B)
    (term : {H : HistoryTree 4} → ConnectedSummand H → ℝ)
    (same : ∀ {H J : HistoryTree 4} {X : ConnectedSummand H} {Y : ConnectedSummand J},
      ReservedClassTermRelabelV6 D strict c X Y → term X = term Y) :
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

theorem classValue_eq (R : ReservedInvertibleClassTransportV14 D strict c A B) (q : Level)
    (clock : VarianceClockGeometry D) (row : AdmissibleRow (responseScalarRow D))
    (matchLaw : MatchLabelledAncestorLevelsStatement) :
    componentClassValueWith D q A strict c = componentClassValueWith D q B strict c := by
  rw [componentClassValueWith_eq_classTermsV6,componentClassValueWith_eq_classTermsV6]
  exact congrArg (sourcePrefactor D true * ·)
    (R.integral_eq (reservedClassTermValueV6 D q strict c)
      (fun r => r.value_eq clock row matchLaw q))

end ReservedInvertibleClassTransportV14

def reservedInvertibleClassTransport_of_canonicalV14 {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton)
    (names : ∀ i, R.spin i = i) (strict : Bool) (c : Fin 13)
    (laws : ReservedCanonicalConnectedTestLawsV9 A B R strict c) :
    ReservedInvertibleClassTransportV14 D strict c A B where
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

theorem reservedInvertibleTiedClassTransportV14 {D : Trial} {q : Level}
    (hq : 0 < q) (h1 : q < 1) (A B : protectedAppendsChoice D q q) (c : Fin 13) :
    Nonempty (ReservedInvertibleClassTransportV14 D false c A.val B.val) := by
  obtain ⟨R,names⟩ := reservedProtectedTiedSkeletonRelabelV8 hq h1 A B
  have tied : false = true → q < q := fun h => (Bool.false_ne_true h).elim
  exact ⟨reservedInvertibleClassTransport_of_canonicalV14 A.val B.val R names false c
    (reservedProtectedConnectedTestLawsV11 A B R names false tied c)⟩

theorem reservedInvertibleStrictClassTransport_of_samePaddingV14 {D : Trial} {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) (A B : protectedAppendsChoice D p q)
    (S : ReservedProtectedStrictShapeV10 A.val.base p q)
    (T : ReservedProtectedStrictShapeV10 B.val.base p q)
    (same : ∀ j, S.reduced.bare j ↔ T.reduced.bare j) (c : Fin 13) :
    Nonempty (ReservedInvertibleClassTransportV14 D true c A.val B.val) := by
  obtain ⟨R,names,_,_,_⟩ := S.reduced.related T.reduced hq hqp hp same
  exact ⟨reservedInvertibleClassTransport_of_canonicalV14 A.val B.val R names true c
    (reservedProtectedConnectedTestLawsV11 A B R names true (fun _ => hqp) c)⟩

structure ReservedStrictClassTransportSpanV14 {D : Trial} (c : Fin 13)
    (A B : ConnectedAppends D 4) where
  common : ConnectedAppends D 4
  fromReference : ReservedInvertibleClassTransportV14 D true c A common
  fromPaired : ReservedInvertibleClassTransportV14 D true c B common

def ReservedStrictClassTransportSpanV14Statement : Prop :=
  ∀ (D : Trial) {p q : Level}, 0 < q → q < p → p < 1 →
    ∀ (A B : protectedAppendsChoice D p q) (c : Fin 13),
      Nonempty (ReservedStrictClassTransportSpanV14 c A.val B.val)

theorem reservedReplacementStrictSpanV13_of_classSpanV14
    (supply : ReservedStrictClassTransportSpanV14Statement) : ReservedReplacementStrictSpanV13Statement := by
  intro D p q hq hqp hp A B
  obtain ⟨span⟩ := supply D hq hqp hp A B 6
  exact ⟨⟨span.common,span.fromReference.toReplacement,span.fromPaired.toReplacement⟩⟩

theorem reservedComponentClassProtected_eq_of_classSpanV14
    (supply : ReservedStrictClassTransportSpanV14Statement)
    {D : Trial} (clock : VarianceClockGeometry D) (row : AdmissibleRow (responseScalarRow D))
    (matchLaw : MatchLabelledAncestorLevelsStatement)
    (p q : Level) (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1)
    (A B : protectedAppendsChoice D p q) (c : Fin 13) :
    componentClassValueWith D q A.val (decide (q < p)) c =
      componentClassValueWith D q B.val (decide (q < p)) c := by
  rcases hqp.eq_or_lt with rfl | sep
  · obtain ⟨R⟩ := reservedInvertibleTiedClassTransportV14 hq hp A B c
    simpa only [lt_irrefl,decide_false] using R.classValue_eq q clock row matchLaw
  · obtain ⟨span⟩ := supply D hq sep hp A B c
    simpa only [sep,decide_true] using (span.fromReference.classValue_eq q clock row matchLaw).trans
      (span.fromPaired.classValue_eq q clock row matchLaw).symm

theorem reservedClassReadoutChoiceAgreementV5_of_classSpanV14
    (supply : ReservedStrictClassTransportSpanV14Statement)
    (variance : VarianceMapTransportStatement) (matchLaw : MatchLabelledAncestorLevelsStatement) :
    ReservedClassReadoutChoiceAgreementV5Statement := by
  apply reservedClassReadoutChoiceAgreementV5_of_pointwise
  intro D K i E precision X test nonzero B exterior P charts r
  obtain ⟨clock,mass⟩ := trialClock_for_reservedTestV4 variance test
  have row := responseScalarRow_admissibleV4 D clock mass
  apply Filter.Eventually.of_forall
  intro z hz
  dsimp only
  have strictEq (h : Nonempty (protectedAppendsChoice D z.1 z.2)) (c : Fin 13) :
      componentClassValueWith D z.2 (Classical.choice h).val true c =
        componentClassValueWith D z.2 (P.strict ⟨z,hz⟩).val true c := by
    obtain ⟨span⟩ := supply D hz.1 hz.2.1 hz.2.2 (Classical.choice h) (P.strict ⟨z,hz⟩) c
    exact (span.fromReference.classValue_eq z.2 clock row matchLaw).trans
      (span.fromPaired.classValue_eq z.2 clock row matchLaw).symm
  have tiedEq (h : Nonempty (protectedAppendsChoice D z.2 z.2)) (c : Fin 13) :
      componentClassValueWith D z.2 (Classical.choice h).val false c =
        componentClassValueWith D z.2 (P.tied ⟨z,hz⟩).val false c := by
    obtain ⟨R⟩ := reservedInvertibleTiedClassTransportV14 hz.1 (hz.2.1.trans hz.2.2)
      (Classical.choice h) (P.tied ⟨z,hz⟩) c
    exact R.classValue_eq z.2 clock row matchLaw
  cases r
  · exact fun h => strictEq h 3
  · exact fun h => strictEq h 6
  · exact fun h => tiedEq h 6

end SKUpper
