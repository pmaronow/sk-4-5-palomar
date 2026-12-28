module
public import SKUpper.Assemblies.III.PairedSignedPartition
public import SKUpper.Assemblies.III.ReservedClassSevenNative

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.ReservedClassSeven
open ProtectedReuseChoiceV2

def FreshSlotObservations {D : Trial} {H : HistoryTree 4} (q : Level) (a : ℝ)
    (X : ConnectedSummand H) (originalFirst : Bool) (fresh : OverlapPart) : Prop :=
  let P := physicalSummandLaw D X 2 3
  let G := X.history.original
  let O := if originalFirst then X.first else X.second
  let F := if originalFirst then X.second else X.first
  let wO : Fin 3 := if originalFirst then 1 else 2
  let wF : Fin 3 := if originalFirst then 2 else 1
  let f := fun y : ObservedTreeSample D.N X.arity 3 =>
    physicalPairPart D G F y.1 y.2.1 (y.2.2 wF) fresh
  let r := fun y : ObservedTreeSample D.N X.arity 3 =>
    physicalProtectedPart q X y .whole * physicalPairPart D G O y.1 y.2.1 (y.2.2 wO) .prefix
  let u := reservedWholeSlot (D := D) a q X originalFirst
  Integrable f P ∧ (∫ y, f y ∂P) = 0 ∧
    Integrable (fun y => r y * f y) P ∧ Integrable (fun y => u y * f y) P

private theorem componentMoment_eq_replacements {D : Trial} {H : HistoryTree 4}
    (q : Level) (a : ℝ) (X : ConnectedSummand H) (originalFirst : Bool) (fresh : OverlapPart)
    (h : FreshSlotObservations (D := D) q a X originalFirst fresh) :
    physicalComponentMoment (D := D) q X (if originalFirst then .prefix else fresh)
        (if originalFirst then fresh else .prefix) .whole =
      reservedReplacementMoment (D := D) q a X originalFirst fresh false +
        reservedReplacementMoment (D := D) q a X originalFirst fresh true := by
  obtain ⟨hi, hmean, hr, hu⟩ := h
  rw [reservedReplacementMoment_split (D := D) q a X originalFirst fresh hi hmean hr hu]
  cases originalFirst
  · apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [Bool.false_eq_true, ite_false]
    ring
  · rfl

abbrev FreshSlotSelected {H : HistoryTree 4} (X : ConnectedSummand H) (originalFirst : Bool) : Prop :=
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  componentClass true O Q .prefix .prefix .whole = some 6 ∧
    !(isDrawn (if originalFirst then O else Q))

def replacementPayoff (D : Trial) (q : Level) (a : ℝ) (A : ConnectedAppends D 4)
    (raw : Bool) : AppendPayoff A := fun u v =>
  let X := A.summand u v
  scalarSourceCumulant D X 0 1 *
    (if FreshSlotSelected X true then
      reservedReplacementMoment (D := D) q a X true .prefix raw + reservedReplacementMoment (D := D) q a X true .thermal raw
    else if FreshSlotSelected X false then
      reservedReplacementMoment (D := D) q a X false .prefix raw + reservedReplacementMoment (D := D) q a X false .thermal raw
    else 0)

private theorem classSeven_payoff_eq (D : Trial) (q : Level) (a : ℝ)
    (A : ConnectedAppends D 4) (strict : Bool) (u : A.FirstChoice) (v : A.SecondChoice u)
    (h : ∀ originalFirst fresh, FreshSlotSelected (A.summand u v) originalFirst →
      FreshSlotObservations (D := D) q a (A.summand u v) originalFirst fresh) :
    componentPayoff D q A strict 6 u v =
      replacementPayoff D q a A false u v + replacementPayoff D q a A true u v := by
  classical
  let X := A.summand u v
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  let m := fun a b p => physicalComponentMoment (D := D) q X a b p
  have hcomponent :
      classifiedParts strict O Q m 6 =
      if FreshSlotSelected X true then m .prefix .prefix .whole + m .prefix .thermal .whole
      else if FreshSlotSelected X false then m .prefix .prefix .whole + m .thermal .prefix .whole
      else 0 := by
    simpa only [classifiedParts, FreshSlotSelected, O, Q, ite_true, Bool.false_eq_true, ite_false]
      using classSeven_component_sum strict O Q m
  change scalarSourceCumulant D X 0 1 * classifiedParts strict O Q m 6 = _
  rw [hcomponent]
  simp only [replacementPayoff, show A.summand u v = X from rfl]
  by_cases hleft : FreshSlotSelected X true
  · simp only [ite_eq_left hleft]
    have hprefix := componentMoment_eq_replacements (D := D) q a X true .prefix (h true .prefix hleft)
    have hthermal := componentMoment_eq_replacements (D := D) q a X true .thermal (h true .thermal hleft)
    change m .prefix .prefix .whole = _ at hprefix
    change m .prefix .thermal .whole = _ at hthermal
    rw [hprefix, hthermal]
    ring
  · simp only [ite_eq_right hleft]
    by_cases hright : FreshSlotSelected X false
    · simp only [ite_eq_left hright]
      have hprefix := componentMoment_eq_replacements (D := D) q a X false .prefix (h false .prefix hright)
      have hthermal := componentMoment_eq_replacements (D := D) q a X false .thermal (h false .thermal hright)
      change m .prefix .prefix .whole = _ at hprefix
      change m .thermal .prefix .whole = _ at hthermal
      rw [hprefix, hthermal]
      ring
    · simp [ite_eq_right hright]

set_option maxHeartbeats 800000 in

theorem classSeven_split_of_freshObservations (D : Trial) (q : Level) (a : ℝ)
    (A : ConnectedAppends D 4) (strict : Bool)
    (h : ∀ u v originalFirst fresh, FreshSlotSelected (A.summand u v) originalFirst →
      FreshSlotObservations (D := D) q a (A.summand u v) originalFirst fresh)
    (hcentered : AppendIntegrable A (replacementPayoff D q a A false))
    (hraw : AppendIntegrable A (replacementPayoff D q a A true)) :
    componentClassValueWith D q A strict 6 = reservedReplacementWith D q a A false +
      reservedReplacementWith D q a A true := by
  classical
  change sourcePrefactor D true * A.integral (componentPayoff D q A strict 6) =
    sourcePrefactor D true * A.integral (replacementPayoff D q a A false) +
      sourcePrefactor D true * A.integral (replacementPayoff D q a A true)
  have he : componentPayoff D q A strict 6 = fun u v =>
      replacementPayoff D q a A false u v + replacementPayoff D q a A true u v := by
    funext u v
    exact classSeven_payoff_eq D q a A strict u v (h u v)
  rw [he, appendIntegral_add _ _ _ hcentered hraw, mul_add]

def NativeFreshSlotStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (π : Measure (Level × Level)) (a C G V : ℝ),
    ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
    ReservedActualMeetCertificate D π i C V (min a 1) →
    ∀ᵐ z ∂π, ∀ p ∈ ({z.1,z.2} : Set Level),
      ∀ hasPacket : Nonempty (protectedAppendsChoice D p z.2),
        let A := (Classical.choice hasPacket).val
        (∀ u v originalFirst fresh, FreshSlotSelected (A.summand u v) originalFirst →
          FreshSlotObservations (D := D) z.2 (min a 1) (A.summand u v) originalFirst fresh) ∧
        AppendIntegrable A (replacementPayoff D z.2 (min a 1) A false) ∧
        AppendIntegrable A (replacementPayoff D z.2 (min a 1) A true)

theorem localSplit_of_nativeFreshSlot (fresh : NativeFreshSlotStatement) : LocalSplitStatement := by
  intro D K tag i π a C G V hD ha hC
  filter_upwards [fresh D K tag i π a C G V hD ha hC] with z hz
  intro _ p hp
  classical
  by_cases he : Nonempty (protectedAppendsChoice D p z.2)
  · obtain ⟨hf, hc, hr⟩ := hz p hp he
    simp only [componentClassValue, withProtectedAppends, dite_eq_left he]
    exact classSeven_split_of_freshObservations D z.2 (min a 1) (Classical.choice he).val
      (decide (z.2 < p)) hf hc hr
  · simp [componentClassValue, withProtectedAppends, he]

theorem reservedRawOverflowV2_of_nativeFreshSlot (fresh : NativeFreshSlotStatement)
    (budget : RawOverflowNormBudgetStatement) : ReservedGroupsClassSevenRawOverflowV2Statement :=
  reservedRawOverflowV2_of_budget (localSplit_of_nativeFreshSlot fresh) budget

end SKUpper.ReservedClassSeven
