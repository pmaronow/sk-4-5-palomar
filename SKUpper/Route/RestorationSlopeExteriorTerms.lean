module
public import SKUpper.Route.RestorationSlopeScheduled

@[expose] public section
noncomputable section
open MeasureTheory

namespace SKUpper.Route.RestorationSlopeExterior

open RestorationNative (Protection)
open Marked.NativeSchedule (AllGeometry HistoryFamily connectedAt)

def restFactor {D : Trial} {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (full : Bool) : SplitRawTreeTest D :=
  ⟨X.arity,X.history,fun _ => 1,appendRestMoment X full⟩

def protectedFactor {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (q : Level) (i j : Fin k) (full : Bool) : SplitRawTreeTest D :=
  ⟨X.arity,X.history,fun _ => 1,fun σ =>
    rawProtectedTest D q full (σ (X.original i)) (σ (X.original j))⟩

def combinedFactor {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (q : Level) (i j : Fin k) (full : Bool) : SplitRawTreeTest D :=
  ⟨X.arity,X.history,fun _ => 1,fun σ =>
    (protectedFactor (D := D) X q i j full).restTest σ * (restFactor (D := D) X full).restTest σ⟩

def factorSlope (D : Trial) (A : SourceChoices D) {k : ℕ} {H : HistoryTree k}
    (protect : Protection k) (t : ℝ) (full : Bool) (X : ConnectedSummand H) : ℝ :=
  let P : SplitRawTreeTest D := restFactor X full
  match protect with
  | none => splitSourceJet A t full [1] [P]
  | some (q,i,j) =>
    splitSourceJet A t full [1] [combinedFactor X q i j full] -
      splitSourceJet A t full [1] [protectedFactor X q i j full,P]

def term (D : Trial) (A : SourceChoices D) {k : ℕ} {H : HistoryTree k}
    (left right : Fin k) (protect : Protection k) (t : ℝ) (full : Bool)
    (X : ConnectedSummand H) : ℝ :=
  scalarSourceCumulant D X left right * factorSlope D A protect t full X

theorem term_false (D : Trial) (A : SourceChoices D) {k : ℕ} {H : HistoryTree k}
    (l r : Fin k) (protect : Protection k) (t : ℝ) (X : ConnectedSummand H) :
    term D A l r protect t false X = RestorationSlope.term D A l r protect t X := rfl

def packetValue (D : Trial) (A : SourceChoices D) {k : ℕ} (C : ConnectedAppends D k)
    (left right : Fin k) (protect : Protection k) (t : ℝ) (full paired : Bool) : ℝ :=
  sourcePrefactor D paired * C.integral (fun u v => term D A left right protect t full (C.summand u v))

def NativeIntegralMeasurableStatement : Prop :=
  ∀ {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (_dom : sourceTestDomain D K tag)
    {A : SourceChoices D} (g : AllGeometry A) {F : HistoryFamily I k}
    (left right : Fin k) (sel : Option ((I → Level) × Fin k × Fin k)),
    (∀ q i j, sel = some (q,i,j) → Measurable q) →
    ∀ (t : ℝ) (full : Bool),
      Measurable (fun x : I => (connectedAt A g F x).integral (fun u v =>
        term D A left right (sel.map (fun (q,i,j) => (q x,i,j))) t full
          ((connectedAt A g F x).summand u v)))

end SKUpper.Route.RestorationSlopeExterior
