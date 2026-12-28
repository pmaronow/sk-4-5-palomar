module
public import SKUpper.Assemblies.III.PairedProtectedSelectionV6
public import SKUpper.Assemblies.III.PairedRecoveryExteriorChartsV5
public import SKUpper.Statements.III.PairedOriginalThermalV5
public import SKUpper.Statements.III.TaggedCumulantSums
public import SKUpper.Assemblies.III.CrossedReuseRanks

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SKUpper

def ProtectedReuseChoiceV2.originalAppendV6 {D : Trial} {p q : Level}
    (pair : ProtectedReuseChoiceV2 D p q) (strict : Bool) :
    protectedAppendsChoice D (if strict then p else q) q := by
  cases strict
  · exact pair.tied
  · exact pair.strict

structure PairedOriginalThermalChartsOnV6 {D : Trial}
    (source : SourceChoices D) (realized : RealizedSourceChoices D source) : Prop where
  phase : ∀ (strict : Bool) (c : Fin 13), c = 0 ∨ c = 4 ∨ c = 5 →
    Nonempty (PairedAppendExteriorChartV5 D
      (pairedComponentClassValueV2 (protectedReuseSelectionOfRealizedV6 D source realized) strict c))

def PairedOriginalThermalChartsV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source),
      PairedOriginalThermalChartsOnV6 source realized

def originalPrefixPayoffV6 (D : Trial) {p q : Level} (A : protectedAppendsChoice D p q)
    (r s : Level) : ℝ :=
  let μ := observedTreeLaw (physicalRow D) A.val.base.original (fun _ : Fin 2 => 0)
    (fun i => if i = 0 then r else s)
  ∫ y, centeredPairClip D q (y.2.1 2) (y.2.1 3) *
    (enteringSelf D r y.1 (y.2.2 0) - expectedSelfOverlap D r) *
    (enteringSelf D s y.1 (y.2.2 1) - expectedSelfOverlap D s) ∂μ

def PairedOriginalPrefixFactorV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source) (p q : Level)
      (hp : IsPrescribed D p) (hq : IsPrescribed D q) (hqp : q < p),
      let pair := protectedReuseSelectionOfRealizedV6 D source realized p q hq.2.1 hqp hp.2.2
      (∀ strict : Bool,
        let r := if strict then p else q
        let A := pair.originalAppendV6 strict
        componentClassValueWith D q A.val strict 0 = sourcePrefactor D true *
          ∑ rs ∈ ({r,q} : Finset Level).product ({r,q} : Finset Level),
            restrictedCumulantSum D A.val 0 1 rs.1 rs.2 * originalPrefixPayoffV6 D A rs.1 rs.2)

def PairedOriginalPrefixCubicV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source) (p q : Level)
      (hp : IsPrescribed D p) (hq : IsPrescribed D q) (hqp : q < p),
      let pair := protectedReuseSelectionOfRealizedV6 D source realized p q hq.2.1 hqp hp.2.2
      ∀ strict : Bool,
        let r := if strict then p else q
        let A := pair.originalAppendV6 strict
        |originalPrefixPayoffV6 D A r r| ≤
          2 * (momentPower D r .overlap 3 + momentPower D q .overlap 3)

def PairedOriginalMixedEntranceV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source) (p q : Level)
      (hp : IsPrescribed D p) (hq : IsPrescribed D q) (hqp : q < p),
      let pair := protectedReuseSelectionOfRealizedV6 D source realized p q hq.2.1 hqp hp.2.2
      ∀ (strict : Bool),
        let A := pair.originalAppendV6 strict
        ∀ (u : A.val.FirstChoice) (v : A.val.SecondChoice u),
          legalMove D A.val.base.skeleton u → legalMove D (u.apply A.val.first).after.skeleton v →
          ∀ thermalSecond : Bool,
          let a := if thermalSecond then OverlapPart.prefix else OverlapPart.thermal
          let b := if thermalSecond then OverlapPart.thermal else OverlapPart.prefix
          let X := A.val.summand u v
          componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
            a b .whole = some 4 →
          ∀ᵐ y ∂physicalSummandLaw D X 2 3, y.2.2 1 = y.2.2 0 ∧ y.2.2 2 = y.2.2 0

end SKUpper
