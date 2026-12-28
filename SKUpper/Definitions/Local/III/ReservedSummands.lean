module
public import SKUpper.Definitions.Local.III.SignedSummands

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

def reservedWholeSlot {D : Trial} {H : HistoryTree 4} (a : ℝ)
    (l : Level) (X : ConnectedSummand H) (originalFirst : Bool)
    (y : ObservedTreeSample D.N X.arity 3) : ℝ :=
  let G := X.history.original
  let V := if originalFirst then
      physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) .prefix
    else physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) .prefix
  let Bq := enteringSelf D l y.1 (y.2.2 0) - expectedSelfOverlap D l
  reservedClip D l a Bq V

def reservedReplacementPair {D : Trial} {H : HistoryTree 4} (q : Level) (a : ℝ)
    (X : ConnectedSummand H) (originalFirst : Bool) (fresh : OverlapPart)
    (rawError : Bool) (y : ObservedTreeSample D.N X.arity 3) : ℝ × ℝ :=
  let G := X.history.original
  let P := physicalSummandLaw D X 2 3
  let U := reservedWholeSlot (D := D) a q X originalFirst
  let m := ∫ y, U y ∂P
  let O := if originalFirst then X.first else X.second
  let F := if originalFirst then X.second else X.first
  let wO : Fin 3 := if originalFirst then 1 else 2
  let wF : Fin 3 := if originalFirst then 2 else 1
  let replacement := if rawError then
      physicalProtectedPart q X y .whole *
        physicalPairPart D G O y.1 y.2.1 (y.2.2 wO) .prefix - U y
    else U y - m
  (replacement, physicalPairPart D G F y.1 y.2.1 (y.2.2 wF) fresh)

def reservedReplacementMoment {D : Trial} {H : HistoryTree 4} (q : Level) (a : ℝ)
    (X : ConnectedSummand H) (originalFirst : Bool) (fresh : OverlapPart)
    (rawError : Bool) : ℝ :=
  ∫ y, let tests := reservedReplacementPair (D := D) q a X originalFirst fresh rawError y
       tests.1 * tests.2 ∂physicalSummandLaw D X 2 3

def reservedReplacementWith (D : Trial) (q : Level) (a : ℝ)
    (A : ConnectedAppends D 4) (rawError : Bool) : ℝ :=
  connectedQuadraticWith D true A 0 1 (fun X =>
    let O := X.history.testedOrigin X.first
    let Q := X.history.testedOrigin X.second
    let first := componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn O
    let second := componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn Q
    if first then
      reservedReplacementMoment (D := D) q a X true .prefix rawError +
        reservedReplacementMoment (D := D) q a X true .thermal rawError
    else if second then
      reservedReplacementMoment (D := D) q a X false .prefix rawError +
        reservedReplacementMoment (D := D) q a X false .thermal rawError
    else 0)

def reservedReplacementIntegral (D : Trial) (π : Measure (Level × Level)) (a : ℝ)
    (rawError : Bool) : ℝ :=
  let V := fun p q => withProtectedAppends D p q (fun A => reservedReplacementWith D q a A rawError)
  pairedExterior D π (fun z => V z.1 z.2) (fun z => V z.2 z.2)

def strictTestPrice (D : Trial) (π : Measure (Level × Level)) (b : ℝ) : ℝ :=
  endpointWidth D.N * Real.sqrt (orderedOverflow D π b / clockMass D.N D.β D.ρ)

def unsignedWithinMoveIntegral {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : ℝ :=
  withinMoveIntegral (D := D) H (fun u => match u with
    | .oldFresh _ _ => -(F u)
    | _ => F u)

def classFourUnsignedMass (D : Trial) (p q : Level) : ℝ :=
  if q < p then
    withProtectedAppends D p q (fun A =>
      sourcePrefactor D true * unsignedWithinMoveIntegral (D := D) A.base (fun u =>
        unsignedWithinMoveIntegral (D := D) (u.apply A.first).after (fun v =>
          let X := A.summand u v
          let O := X.history.testedOrigin X.first
          let Q := X.history.testedOrigin X.second
          if componentClass true O Q .thermal .prefix .privateResidual = some 3 ∨
              componentClass true O Q .prefix .thermal .privateResidual = some 3 then
            |scalarSourceCumulant D X 0 1|
          else 0)))
  else 0

def classFourVariation (D : Trial) (i : ℕ) (π : Measure (Level × Level)) :
    Measure (Level × Level) :=
  π.withDensity (fun z => ENNReal.ofReal
    (|responseWeight D z| * classFourUnsignedMass D z.1 z.2 / bandValue D.s i))

end SKUpper
