module
public import SKUpper.Definitions.Local.VI.ReservedPairedSourceV3
public import SKUpper.Statements.III.ReceiveProjectionKernels

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

def ReservedThermalLeavesSeparateV3 {k : ℕ} (G : OriginalTree k)
    (fresh : Fin k × Fin k) (retained : Fin k) : Prop :=
  let fork := commonFieldPath G.tree (G.labels fresh.1) (G.labels fresh.2)
  let depart := fun i => commonFieldPath G.tree (G.labels retained) (G.labels i)
  fresh.1 ≠ fresh.2 ∧ retained ≠ fresh.1 ∧ retained ≠ fresh.2 ∧
  ∃ d, fieldNodeDepth G.tree fork = some d ∧ G.level d = pairMeet G fresh ∧
    ∀ i ∈ [fresh.1, fresh.2],
      (∃ step rest, fork = depart i ++ (step :: rest)) ∨
      (∃ tail e, depart i = fork ++ tail ∧
        fieldNodeDepth G.tree (depart i) = some e ∧ G.level e = G.level d)

namespace ReservedPairedNativePieceV3

variable {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
  {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
  {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a rawError paired key)
  (y : P.native.occupied)

abbrev ThermalSample : Type := RepresentativeNativeSample D.N (P.native.rawTree y)

def thermalLaw : Measure (P.ThermalSample y) :=
  let G := P.native.rawTree y
  rawLaw (physicalRow D) G.level G.tree

def thermalPair : Fin (P.native.source y).second.arity × Fin (P.native.source y).second.arity :=
  let X := (P.native.source y).reservedSummand
  if key.originalFirst then X.second else X.first

def thermalLevel : Level := pairMeet (P.native.rawTree y) (P.thermalPair y)

def thermalStem : Fin (P.native.source y).second.arity :=
  (P.native.source y).reservedSummand.original 0

def thermalSpin (i : Fin (P.native.source y).second.arity) (z : P.ThermalSample y) :
    Configuration D.N :=
  let G := P.native.rawTree y
  spinAt (E := VectorBrownianSample D.N) (G.labels i) z.2

def thermalField (i : Fin (P.native.source y).second.arity) (r : Level)
    (z : P.ThermalSample y) : Fin D.N → ℝ :=
  let G := P.native.rawTree y
  fieldAlong (physicalRow D) G.level G.tree (G.labels i) 0 z.2 r

def thermalEntry : P.ThermalSample y → Fin D.N → ℝ :=
  P.thermalField y (P.thermalPair y).1 (P.thermalLevel y)

def thermalSideTime (i : Fin (P.retainedSides y).length) : Level :=
  pairMeet (P.native.rawTree y) (P.thermalStem y, (P.retainedSides y).get i)

def thermalTest (z : P.ThermalSample y) : ℝ :=
  (P.native.test y (P.native.finiteRead y z)).2.1

def thermalSubfields (retainStemSpin : Bool) : ReceivingSubfields (P.ThermalSample y) :=
  let early := revealedRawPrefix Prod.fst (P.thermalField y (P.thermalStem y))
    (P.retainedSides y).length (P.thermalSideTime y)
    (fun i => P.thermalSpin y ((P.retainedSides y).get i)) (P.thermalLevel y)
  let entering := early ⊔
    MeasurableSpace.comap (fun z : P.ThermalSample y => (z.1, P.thermalEntry y z)) inferInstance
  let stemSpin := if retainStemSpin then
    MeasurableSpace.comap (P.thermalSpin y (P.thermalStem y)) inferInstance else ⊥
  ⟨early, entering, (entering ⊔ stemSpin) ⊔ MeasurableSpace.comap (P.thermalTest y) inferInstance⟩

def thermalDraw (z : P.ThermalSample y) : Configuration D.N × Configuration D.N :=
  (P.thermalSpin y (P.thermalPair y).1 z, P.thermalSpin y (P.thermalPair y).2 z)

def thermalResidual (z : P.ThermalSample y) : ℝ :=
  overlap D.N (P.thermalDraw y z).1 (P.thermalDraw y z).2 -
    enteringSelf D (P.thermalLevel y) z.1 (P.thermalEntry y z)

theorem thermalResidual_eq_secondTest (hpart : key.freshPart = .thermal)
    (z : P.ThermalSample y) :
    P.thermalResidual y z = (P.native.test y (P.native.finiteRead y z)).2.2 := by
  let w : Fin 3 := if key.originalFirst then 2 else 1
  let M := P.native.source y
  have hpath : P.native.draw y (P.native.path w) = (P.thermalPair y).1 := by
    calc
      _ = reservedSourcePath M w := congrFun (P.paths y y.property) w
      _ = _ := by
        cases h : key.originalFirst <;>
          simp [h, w, M, reservedSourcePath, thermalPair] <;> rfl
  have hmark : P.native.mark y w = P.thermalLevel y := by
    calc
      _ = reservedSourceMark M w := congrFun (P.marks y y.property) w
      _ = _ := by
        cases h : key.originalFirst <;>
          simp [h, w, M, reservedSourceMark, thermalLevel, thermalPair] <;> rfl
  have hentry : (P.native.nativeRead y z).2.2 w = P.thermalEntry y z := by
    change P.thermalField y (P.native.draw y (P.native.path w)) (P.native.mark y w) z = _
    rw [hpath, hmark]
    rfl
  have htest : (P.native.test y (P.native.finiteRead y z)).2 =
      reservedReplacementPair (D := D) y.val.1.2 a M.reservedSummand key.originalFirst
        key.freshPart rawError (P.native.nativeRead y z) :=
    P.tests y y.property (P.native.nativeRead y z)
  rw [htest]
  change P.thermalResidual y z =
    physicalPairPart D (P.native.rawTree y) (P.thermalPair y) z.1
      (P.native.nativeRead y z).2.1 ((P.native.nativeRead y z).2.2 w) key.freshPart
  rw [hpart, hentry]
  rfl

def thermalDeparture (retainStemSpin : Bool) : Prop :=
  let G := P.native.rawTree y
  let fresh := P.thermalPair y
  let q := P.thermalLevel y
  let separate := ReservedThermalLeavesSeparateV3 G fresh
  (retainStemSpin = true → separate (P.thermalStem y)) ∧
  (∀ i, P.thermalSideTime y i ≤ q → separate ((P.retainedSides y).get i)) ∧
  ∀ j : Fin 3, (j = 0 ∨ j = (if key.originalFirst then 1 else 2)) →
    P.native.mark y j ≤ q ∨ separate (P.native.draw y (P.native.path j))

def unusedThermalKernel (retainStemSpin : Bool) : Prop :=
  ∃ Q : ProbabilityMeasure (P.ThermalSample y), Q.toMeasure = P.thermalLaw y ∧
    CompatibleContinuation Q (P.thermalSubfields y retainStemSpin).entering (P.thermalSubfields y retainStemSpin).kept
      (P.thermalDraw y) (fun z => receivingPairKernel D (P.thermalLevel y) z.1 (P.thermalEntry y z))

theorem thermalResidual_of_kernel (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    (hρ : 0 < D.ρ) (retainStemSpin : Bool) (h : P.unusedThermalKernel y retainStemSpin) :
    Integrable (P.thermalResidual y) (P.thermalLaw y) ∧
    (P.thermalLaw y)[P.thermalResidual y | (P.thermalSubfields y retainStemSpin).kept] =ᵐ[P.thermalLaw y] 0 ∧
    ∀ (W : P.ThermalSample y → ℝ) (B : ℝ), Measurable[(P.thermalSubfields y retainStemSpin).kept] W →
      (∀ z, |W z| ≤ B) →
      (P.thermalLaw y)[(fun z => W z * P.thermalResidual y z) | (P.thermalSubfields y retainStemSpin).early]
        =ᵐ[P.thermalLaw y] 0 := by
  obtain ⟨Q, hQ, hkernel⟩ := h
  let state := fun z : P.ThermalSample y => (z.1, P.thermalEntry y z)
  have hstate : Measurable[(P.thermalSubfields y retainStemSpin).entering] state :=
    Measurable.of_comap_le le_sup_right
  rw [← hQ]
  exact unary D hρ _ Q (P.thermalSubfields y retainStemSpin) le_sup_left (P.thermalLevel y)
    Prod.fst (P.thermalEntry y) (P.thermalDraw y) hstate.fst hstate.snd hkernel

theorem unusedThermal_paidProduct_zero (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    (hρ : 0 < D.ρ) (hpart : key.freshPart = .thermal) (retainStemSpin : Bool)
    (h : P.unusedThermalKernel y retainStemSpin) {B : ℝ} (bounded : ∀ z, |P.thermalTest y z| ≤ B) :
    (P.thermalLaw y)[(fun z =>
      (P.native.test y (P.native.finiteRead y z)).2.1 *
        (P.native.test y (P.native.finiteRead y z)).2.2) |
      (P.thermalSubfields y retainStemSpin).early] =ᵐ[P.thermalLaw y] 0 := by
  have htest : Measurable[(P.thermalSubfields y retainStemSpin).kept] (P.thermalTest y) :=
    Measurable.of_comap_le le_sup_right
  have hzero := (P.thermalResidual_of_kernel y unary hρ retainStemSpin h).2.2
    (P.thermalTest y) B htest bounded
  simpa only [P.thermalResidual_eq_secondTest y hpart, thermalTest] using hzero

end ReservedPairedNativePieceV3
end SKUpper
