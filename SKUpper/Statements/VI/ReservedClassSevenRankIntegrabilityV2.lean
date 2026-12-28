module
public import SKUpper.Statements.VI.ReservedClassSevenPartsV2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace SKUpper

def reservedClassSevenRankPayoffV2 {D : Trial} (q : Level) (a : ℝ) (A : ConnectedAppends D 4)
    (rawError : Bool) (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  let first := componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn O
  let second := componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn Q
  scalarSourceCumulant D X 0 1 * (if first then
    reservedReplacementMoment (D := D) q a X true .prefix rawError +
      reservedReplacementMoment (D := D) q a X true .thermal rawError
  else if second then
    reservedReplacementMoment (D := D) q a X false .prefix rawError +
      reservedReplacementMoment (D := D) q a X false .thermal rawError
  else 0)

def ReservedWithinMoveIntegrableV2 {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : Prop :=
  let ω := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict
    {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  (∀ i, Integrable (fun a => F (.oldFresh i a)) ω) ∧
    ((∀ᵐ a ∂ω, Integrable (fun b => F (.separate a b)) ω) ∧
      Integrable (fun a => ∫ b, F (.separate a b) ∂ω) ω) ∧
    Integrable (fun a => cdf D (choiceAddress D H.skeleton a).2 * F (.same a)) ω ∧
    ((∀ᵐ a ∂ω, Integrable (fun w => F (.branch a w)) (ν a)) ∧
      Integrable (fun a => ∫ w, F (.branch a w) ∂(ν a)) ω)

def ReservedClassSevenRankIntegrableOnV2 {D : Trial} (q : Level) (a : ℝ)
    (A : ConnectedAppends D 4) : Prop :=
  ∀ rawError : Bool,
    (∀ u, ReservedWithinMoveIntegrableV2 (D := D) (u.apply A.first).after
      (reservedClassSevenRankPayoffV2 q a A rawError u)) ∧
    ReservedWithinMoveIntegrableV2 (D := D) A.base (fun u =>
      withinMoveIntegral (D := D) (u.apply A.first).after (reservedClassSevenRankPayoffV2 q a A rawError u))

def ReservedClassSevenAtChosenCopiesV2 (D : Trial) (π : Measure (Level × Level))
    (receives : (q : Level) → ConnectedAppends D 4 → Prop) : Prop :=
  ∀ᵐ z ∂π, ∀ tied : Bool,
    ∀ h : Nonempty (protectedAppendsChoice D (if tied then z.2 else z.1) z.2),
      receives z.2 (Classical.choice h).val

def ReservedClassSevenRankIntegrabilityV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (π : Measure (Level × Level)) (a C G V : ℝ),
    ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
    ReservedProjectionCertificateV2 D π i C V (min a 1) →
    ReservedClassSevenAtChosenCopiesV2 D π fun q A => ReservedClassSevenRankIntegrableOnV2 q (min a 1) A

end SKUpper
