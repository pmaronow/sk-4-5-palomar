module
public import SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
public import SKUpper.MarkedAdapters.ActualMarkedHeatV4
import all SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
namespace SKUpper.Route.RestEndpoint

open private protectedPacketRestQuadratic_choice_eq from
  SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main

theorem restQuadratic_agrees {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (sectionFive : SectionFive D K tag) {p q : Level} (ordered : orderedOriginals D p q)
    (A B : protectedAppendsChoice D p q) (t : ℝ) :
    protectedPacketRestQuadraticV5 D q A.val t = protectedPacketRestQuadraticV5 D q B.val t := by
  have dom : sourceTestDomain D K tag := ⟨sectionFive.1,sectionFive.2.1,sectionFive⟩
  obtain ⟨source,realized,_⟩ := Marked.realizedRankFamilyV4 D K tag dom
  exact protectedPacketRestQuadratic_choice_eq dom source realized ordered A B t

theorem restQuadratic_eq_active {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (sectionFive : SectionFive D K tag) {p q : Level} (ordered : orderedOriginals D p q)
    (A : protectedAppendsChoice D p q) (t : ℝ) :
    protectedPacketRestQuadraticV5 D q A.val t = activeQuadratic D .protectedPair p q t := by
  have available : Nonempty (protectedAppendsChoice D p q) := ⟨A⟩
  rw [activeQuadratic,dite_eq_left available]
  exact restQuadratic_agrees sectionFive ordered A (Classical.choice available) t

example : PairedProtectedRestEndpointV6Statement :=
  fun _ _ _ dom _ _ ordered _ _ A _ => restQuadratic_eq_active dom.2.2 ordered A 1

end SKUpper.Route.RestEndpoint
