module
public import SKUpper.Route.TaggedTiedFourFirstJetPrice
public import SKUpper.Route.TaggedTiedFourFirstSupport
import all SKUpper.Assemblies.III.TaggedEarlierV3

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper.Route

open TaggedEarlierV3 TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def TiedFourCurrentChildJetV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ (A : protectedAppendsChoice D p p) (u : A.val.FirstChoice),
        currentMoveLegal (D := D) A.val.base u → tiedFourFirstNonterminal A u →
          taggedTiedFirstBeforeGate A u →
            restrictedSecondMoment A.val 0 1 p u =
              scalarColumnTransition D 0 (varianceMap D p)
                (fun x => childPairCoefficient (tiedFourFirstChildJets A u x)) 0

theorem tiedProtectedGrouping_of_supportedRankChildJets
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (first : TiedFourFirstRankJetPriceStatement) (second : TiedFourCurrentChildJetV2Statement) :
    TiedProtectedGroupingV3Statement := by
  intro D K tag htag hD p hp A
  have rank := (source.2.2.2 D K tag ⟨hD.1,hD.2.1,hD⟩ htag).1
  rw [restrictedMoment_firstTag A.val 0 1 p p rank]
  calc
    _ = oldAndCurrentIntegral (D := D) A.val.base (fun u =>
        if taggedTiedFirstBeforeGate A u then
          scalarColumnTransition D 0 (varianceMap D p)
            (fun x => childPairCoefficient (tiedFourFirstChildJets A u x)) 0
        else 0) := by
      apply tiedFourFirst_oldAndCurrentIntegral_congr A hp.2 (rank 1)
      intro u hu supported
      let U := u.apply A.val.first
      change (if atOriginalTag U.after (U.first,U.second) p
        then restrictedSecondMoment A.val 0 1 p u else 0) = _
      have hGate : atOriginalTag U.after (U.first,U.second) p ↔ taggedTiedFirstBeforeGate A u :=
        taggedTiedFirstBeforeGate_iff A hp.2.2 u hu
      rw [hGate]
      by_cases gate : taggedTiedFirstBeforeGate A u
      · simp only [ite_eq_left gate]
        exact second D K tag htag hD p hp A u hu supported gate
      · simp only [ite_eq_right gate]
    _ = _ := first D K tag htag hD p hp A

end SKUpper.Route
