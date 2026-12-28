module
public import SKUpper.Assemblies.VI.ReservedCanonicalSummandRelabelV9
public import SKUpper.Marked.GenealogyRanks

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace SKUpper

theorem reservedWithinMove_ae_legalV9 (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) :
    ReservedWithinMoveAEV6 D H (ReservedMoveLegalV4 D H) := by
  have hlegal := (addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1
  have hrank : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  constructor
  · intro i j ne
    exact True.intro
  · intro i
    exact hlegal
  · filter_upwards [hlegal] with a ha
    filter_upwards [hlegal] with b hb
    exact ⟨ha,hb⟩
  · filter_upwards [hlegal] with a ha
    exact fun _ => ha
  · filter_upwards [hlegal] with a ha
    let cut := {w : ℝ | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
    have hm : MeasurableSet cut := measurableSet_lt measurable_const
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    filter_upwards [ae_restrict_of_ae (s := cut) hrank,ae_restrict_mem (μ := freeRanks D.s) hm] with w hw hcut
    exact ⟨ha,hw,hcut⟩

def ReservedCanonicalConnectedTestLawsV9 {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton) (strict : Bool) (c : Fin 13) : Prop :=
  ∀ (u : A.FirstChoice) (hu : ReservedMoveLegalV4 D A.base u)
    (v : A.SecondChoice u) (hv : ReservedMoveLegalV4 D (u.apply A.first).after v),
    let first := reservedCanonicalFirstRelabelV9 A B R u hu
    let final := reservedCanonicalSecondRelabelV9 A B R u hu v hv
    let u' := (R.moveTransport (D := D)).move u
    let v' := (first.geometry.moveTransport (D := D)).move v
    let X := A.summand u v
    let Y := B.summand u' v'
    let e := final.geometry.spin
    (∀ p q r,
      (componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) p q r = some c) ↔
      (componentClass strict (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second) p q r = some c)) ∧
    (physicalSummandLaw D Y 2 3).map (reservedObservedRelabelV6 e) = physicalSummandLaw D X 2 3

def reservedConnectedMoveTransport_of_canonicalV9 {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton) (oldNames : ∀ i, R.spin i = i)
    (strict : Bool) (c : Fin 13) (laws : ReservedCanonicalConnectedTestLawsV9 A B R strict c) :
    ReservedConnectedMoveTransportV6 D strict c A B where
  first := R.moveTransport
  second := by
    apply (reservedWithinMove_ae_legalV9 D A.base (by decide)).mono
    intro u hu
    let first := reservedCanonicalFirstRelabelV9 A B R u hu
    refine ⟨first.geometry.moveTransport,?_⟩
    have arity : 0 < (u.apply A.first).arity :=
      Nat.zero_lt_of_lt ((u.apply A.first).keep.spin 0).isLt
    apply (reservedWithinMove_ae_legalV9 D (u.apply A.first).after arity).mono
    intro v hv
    have names := reservedCanonicalSummand_namesAndMeetsV9 A B R oldNames u hu v hv
    have tests := laws u hu v hv
    exact ⟨⟨(reservedCanonicalSecondRelabelV9 A B R u hu v hv).geometry.spin,
      names.1,names.2.1,names.2.2.1,names.2.2.2,tests.1,tests.2⟩⟩

end SKUpper
