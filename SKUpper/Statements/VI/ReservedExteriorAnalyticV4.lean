module
public import SKUpper.Statements.VI.ReservedCertificateInputsV3

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

def ReservedMoveLegalV4 (D : Trial) {k : ℕ} (H : HistoryTree k) :
    WithinMove H.vertices k → Prop
  | .oldPair .. => True
  | .oldFresh _ b | .same b => legalChoice D H.skeleton b
  | .separate b c => legalChoice D H.skeleton b ∧ legalChoice D H.skeleton c
  | .branch b w => legalChoice D H.skeleton b ∧ w ∈ Ioo 0 (1-D.s) ∧
      (choiceAddress D H.skeleton b).2 < freeQuantile D w

def ReservedClassFourSelectedV4 {H : HistoryTree 4} (X : ConnectedSummand H) : Prop :=
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  componentClass true O Q .thermal .prefix .privateResidual = some 3 ∨
    componentClass true O Q .prefix .thermal .privateResidual = some 3

def ReservedClassFourScalarBandV4Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (B : ℝ), 1 < β → 0 < B →
    ∃ L : ℝ, 0 < L ∧ ∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
      let K' := cast (congrArg Constants hβ.symm) K
      ∀ i E precision X, ReservedTrialTestV2On D K' i E precision X → orderedTest X ≠ 0 →
      ReservedExteriorOn D i X B →
      ∀ᵐ z ∂orderedTest X, ∀ (h : Nonempty (protectedAppendsChoice D z.1 z.2)),
        let A := (Classical.choice h).val
        ∀ (u : A.FirstChoice), ReservedMoveLegalV4 D A.base u →
          ∀ (v : A.SecondChoice u), ReservedMoveLegalV4 D (u.apply A.first).after v →
            ReservedClassFourSelectedV4 (A.summand u v) →
            |scalarSourceCumulant D (A.summand u v) 0 1| ≤ L * bandValue D.s i

def ReservedClassReadoutMeasurableV4Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) i E precision X,
    ReservedTrialTestV2On D K i E precision X → orderedTest X ≠ 0 →
    ∀ B : ℝ, ReservedExteriorOn D i X B →
      AEStronglyMeasurable (fun z => componentClassValue D z.1 z.2 3) (orderedTest X) ∧
      AEStronglyMeasurable (fun z => componentClassValue D z.1 z.2 6) (orderedTest X) ∧
      AEStronglyMeasurable (fun z => componentClassValue D z.2 z.2 6) (orderedTest X)

end SKUpper
