module
public import SKUpper.Route.Marked.CubicRestorationProductBudget
public import SKUpper.Route.RestorationSlopeScheduled

@[expose] public section
noncomputable section
namespace SKUpper.Route.MarkedHeat.CubicRestoration
open SKUpper.Route.RestorationNative (Protection)
open SKUpper.Route.RestorationSlope (restFactor protectedFactor combinedFactor)

def quadraticFactorRestoration (D : Trial) (A : SourceChoices D) {k : ℕ} {H : HistoryTree k}
    (protect : Protection k) (t : ℝ) (X : ConnectedSummand H) : ℝ :=
  match protect with
  | none => restoredSplitJet A t [1] [restFactor X]
  | some (q,i,j) => restoredSplitJet A t [1] [combinedFactor X q i j] -
      restoredSplitJet A t [1] [protectedFactor X q i j, restFactor X]

def quadraticTermRestoration (D : Trial) (A : SourceChoices D) {k : ℕ} {H : HistoryTree k}
    (left right : Fin k) (protect : Protection k) (t : ℝ) (X : ConnectedSummand H) : ℝ :=
  scalarSourceCumulant D X left right * quadraticFactorRestoration D A protect t X

end SKUpper.Route.MarkedHeat.CubicRestoration
