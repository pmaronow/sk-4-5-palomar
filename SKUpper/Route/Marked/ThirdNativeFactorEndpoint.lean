module
public import SKUpper.Route.Marked.ThirdNativeFactorEvaluation

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy
open scoped BigOperators
namespace SKUpper.Route.MarkedHeat.ThirdNative

def FactorEndpointOn (D : Trial) : Prop :=
  ∀ {p : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D p color)) (pay : Fin 3 → Fin ds.length)
    (_allocated : ∀ t i, ((ds.get t).slots i).isSome = true ↔ t = pay i),
    let R := ∏ t : Fin ds.length, (ds.get t).rate
    let value := endpointFactors (ds.map FactorTests.raw)
    let meets := fun i => pairMeet (ds.get (pay i)).raw.history.original (factorTestsPair ds (pay i) i)
    (|value| ≤ R * ∏ i, cube D (meets i) ^ (1/3 : ℝ)) ∧
      ∀ z, (∀ i, meets i = z) → z < p →
        |value| ≤ R * ((cutCost D 8 * (varianceMap D z : ℝ)) * cube D z) ∨
          ∃ Y ∈ ds.map FactorTests.raw, ThreeChildrenAt Y.history.original.level Y.history.original.tree z

end SKUpper.Route.MarkedHeat.ThirdNative
