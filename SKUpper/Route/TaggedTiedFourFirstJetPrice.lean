module
public import SKUpper.Route.TaggedTiedFourFirstGates
public import SKUpper.Route.TaggedTiedFourFirstRankJet
public import SKUpper.Assemblies.III.RouteTiedTaggedTwoSame
import all SKUpper.Assemblies.III.TaggedEarlierV3

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper.Route

open TaggedEarlierV3 TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

inductive TiedFourFirstEndpoint
  | old (arm : Fin 4)
  | rank (arm : Fin 4) (w : ℝ)
  | vertex

namespace TiedFourFirstEndpoint

def oldAt (arm : Fin 4) : TiedFourFirstEndpoint → ℕ
  | .old j => if j = arm then 1 else 0
  | _ => 0

def rankAt (arm : Fin 4) : TiedFourFirstEndpoint → Option ℝ
  | .rank j w => if j = arm then some w else none
  | _ => none

def vertexJets (jet : ℝ × ℝ) : TiedFourFirstEndpoint → List (ℝ × ℝ)
  | .vertex => [jet]
  | _ => []

end TiedFourFirstEndpoint

def tiedFourFirstFreshEndpoint {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (a : AddressChoice A.val.base.vertices) : Option TiedFourFirstEndpoint :=
  let T := A.val.base.skeleton
  let t := (A.val.base.contraction.point [.advance]).1
  if choiceAddress D T a = (t,p) then some .vertex
  else match a with
  | .inl _ => none
  | .inr (i,w) =>
    if h : ∃ j : Fin 4, T.terminal j = i then some (.rank (Classical.choose h) w) else none

def tiedFourFirstEndpoints {D : Trial} {p : Level} (A : protectedAppendsChoice D p p) :
    A.val.FirstChoice → Option (TiedFourFirstEndpoint × TiedFourFirstEndpoint)
  | .oldPair i j _ => some (.old i,.old j)
  | .oldFresh i a => (tiedFourFirstFreshEndpoint A a).map (fun e => (.old i,e))
  | .separate a b =>
    (tiedFourFirstFreshEndpoint A a).bind fun e =>
      (tiedFourFirstFreshEndpoint A b).map fun f => (e,f)
  | .same a => (tiedFourFirstFreshEndpoint A a).map (fun e => (e,e))
  | .branch _ _ => none

def tiedFourFirstChildJets {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (u : A.val.FirstChoice) (x : ℝ) : List (ℝ × ℝ) :=
  let a := varianceMap D p
  let raw := childJetAt (scalarColumnGradient D a) x
  match tiedFourFirstEndpoints A u with
  | none => []
  | some (e,f) =>
    let arm (i : Fin 4) :=
      let original : ℕ := if i = 0 ∨ i = 1 then 1 else 0
      let n := original + e.oldAt i + f.oldAt i
      match (e.rankAt i).or (f.rankAt i) with
      | none => if n % 2 = 1 then raw else (1,0)
      | some w =>
        if n % 2 = 1 then
          childJetAt (tiedFourPairContinuation D a (varianceMap D (freeQuantile D w))) x
        else raw
    List.ofFn arm ++ e.vertexJets raw ++ f.vertexJets raw

def TiedFourFirstRankJetPriceStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : protectedAppendsChoice D p p,
      oldAndCurrentIntegral (D := D) A.val.base (fun u =>
        if taggedTiedFirstBeforeGate A u then
          scalarColumnTransition D 0 (varianceMap D p)
            (fun x => childPairCoefficient (tiedFourFirstChildJets A u x)) 0
        else 0) =
          scalarColumnTransition D 0 (varianceMap D p) (fourChildTrace D p) 0

def TiedFourCurrentChildJetStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ (A : protectedAppendsChoice D p p) (u : A.val.FirstChoice),
        currentMoveLegal (D := D) A.val.base u → taggedTiedFirstBeforeGate A u →
          restrictedSecondMoment A.val 0 1 p u =
            scalarColumnTransition D 0 (varianceMap D p)
              (fun x => childPairCoefficient (tiedFourFirstChildJets A u x)) 0

theorem tiedProtectedGrouping_of_rankChildJets
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (first : TiedFourFirstRankJetPriceStatement) (second : TiedFourCurrentChildJetStatement) :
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
      apply oldAndCurrentIntegral_congr A.val.base (by decide)
      intro u hu
      let U := u.apply A.val.first
      change (if atOriginalTag U.after (U.first,U.second) p
        then restrictedSecondMoment A.val 0 1 p u else 0) = _
      have hGate : atOriginalTag U.after (U.first,U.second) p ↔ taggedTiedFirstBeforeGate A u :=
        taggedTiedFirstBeforeGate_iff A hp.2.2 u hu
      rw [hGate]
      by_cases gate : taggedTiedFirstBeforeGate A u
      · simp only [ite_eq_left gate]
        exact second D K tag htag hD p hp A u hu gate
      · simp only [ite_eq_right gate]
    _ = _ := first D K tag htag hD p hp A

end SKUpper.Route
