module
public import SKUpper.Route.Marked.SingleSeparateIntegratedPrice
public import SKUpper.Assemblies.III.RouteSingleSeparateSupportedCurrent
public import SKUpper.Assemblies.III.RouteSingleSeparateTerminal

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon QuantitativePaper
open scoped Classical
namespace SKUpper.Route
open TaggedEarlierV3
set_option backward.isDefEq.respectTransparency false

def SingleSeparateSupportedPhysicalReadStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ (A : singleForkAppendsChoice D p) (b c : AddressChoice A.val.base.vertices),
      legalChoice D A.val.base.skeleton b → legalChoice D A.val.base.skeleton c →
      (choiceAddress D A.val.base.skeleton b).2 < (1 : Level) →
      (choiceAddress D A.val.base.skeleton c).2 < (1 : Level) →
      (singleForkFirstLocation A b).pays (singleForkFirstLocation A c) →
      let u : A.val.FirstChoice := .separate b c
      let U := u.apply A.val.first
      let T := U.after.skeleton
      let q := U.keep.vertex (singleTaggedVertex A)
      ∀ (R : SingleFirstSeparateChildRoster T q) (v : A.val.SecondChoice u),
        currentMoveLegal (D := D) U.after v → CurrentRankBelowTerminal (D := D) U.after v →
        taggedCurrentMoveAtCut (D := D) U.after q v →
        scalarPairMoment D (A.val.summand u v) 0 1 {0,1,2} =
          scalarColumnTransition D 0 (varianceMap D p) (fun x =>
            singleSeparateCurrentRead (D := D) U.after q
              (fun i => (R.C i).value D T q i x) (scalarColumnGradient D (varianceMap D p) x)
              (fun i => (R.C i).old D T q i 0 x)
              (fun i => (R.C i).rank D T q i 0 x) v) 0

theorem singleFirstSeparateScore_of_supportedPhysicalRead
    (physical : SingleSeparateSupportedPhysicalReadStatement) : SingleFirstSeparateScoreV1Statement := by
  intro D K tag htag dom p hp A b c T₀ hb hc bt ct
  by_cases paid : (singleForkFirstLocation A b).pays (singleForkFirstLocation A c)
  · let u : A.val.FirstChoice := .separate b c
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let q := U.keep.vertex (singleTaggedVertex A)
    have hu : currentMoveLegal (D := D) A.val.base u := ⟨hb,hc⟩
    have gate : atOriginalTag U.after (U.first,U.second) p := (singleForkFirstLocation_pays_iff A hp.2 b c hb hc).mp paid
    have term := singleSeparate_terminal_injective A hp.2 b c hb hc bt ct
    have atom := (compensatedSourceMarkedLimitWithAtoms_of_deps.2.2.2 D K tag ⟨dom.1,dom.2.1,dom⟩ htag).1 1
    obtain ⟨R,price⟩ := singleSeparate_integratedFirstRoster htag dom hp.2 A b c hb hc bt ct paid
    have level : T.level q = p := (singleForkCurrent_keepsUniqueCut A u hu).2
    let m := scalarColumnGradient D (varianceMap D p)
    let e := fun i => (R.C i).value D T q i
    let old := fun x i => (R.C i).old D T q i 0 x
    let rank := fun x i => (R.C i).rank D T q i 0 x
    have eq := singleForkRestrictedSecondMoment_eq_supportedCurrentTransition A hp.2 u hu atom term
      m e old rank (fun x i hi => (R.C i).old_of_not_on D T q i (R.fits _ hi) 0 x)
      (fun x i _ z no => by
        change ¬onAncestry T i (choiceAddress D T z).1 at no
        simp [rank,SingleSeparateChild.rank,no])
      (physical D K tag htag dom p hp A b c hb hc bt ct paid R)
    change (if atOriginalTag U.after (U.first,U.second) p then restrictedSecondMoment A.val 0 1 p u else 0) = _
    rw [ite_eq_left gate]
    refine eq.trans (Eq.trans ?_ price)
    change _ = oldAndCurrentIntegral (D := D) U.after (fun v =>
      scalarColumnTransition D 0 (varianceMap D (T.level q)) (fun x =>
        singleSeparateCurrentRead (D := D) U.after q (fun i => e i x)
          (scalarColumnGradient D (varianceMap D (T.level q)) x) (old x) (rank x) v) 0)
    rw [level]
  · exact singleFirstSeparateScore_of_not_pays A hp.2 b c hb hc paid

theorem singleTaggedSeparateRows_of_supportedPhysicalRead
    (physical : SingleSeparateSupportedPhysicalReadStatement) : SingleTaggedSeparateRowsV1Statement :=
  singleTaggedSeparateRows_of_score compensatedSourceMarkedLimitWithAtoms_of_deps
    taggedChildScalarFlow Marked.trialVarianceTransportV4
    (singleFirstSeparateScore_of_supportedPhysicalRead physical)

end SKUpper.Route
