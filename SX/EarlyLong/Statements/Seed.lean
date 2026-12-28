module
public import SX.EarlyLong.Statements.Geometry
public import UActualMoments
public import UNativeNearData
public import EnergyTailClock

@[expose] public section
open Filter MeasureTheory Set SKUpper
namespace SKSharp.EL
noncomputable section
open UpperFlank Heat Heat.Sites Heat.MarkedNames

def SeedConstant (s : Site) (q : Level) : Prop :=
  let G : JointTest 0 s.D.N := fun _ => 1
  let T := jointTree (emptyTimes q)
  jointExpect s.D s.time.1 T G = 1 ∧
    jointExpect s.D s.time.1 T (timesOverlap G (none,false) (none,true)) =
      expectedSelfOverlap s.D q

def SeedReadoutStatement : Prop :=
  SpineReadoutStatement → ∀ (s : Site) (q : Level),
    prescribedOriginal s.D q → SeedConstant s q

def SeedExpansionStatement : Prop :=
  StrictExpansionStatement → ∀ (s : Site) (q : Level),
    prescribedOriginal s.D q → SeedConstant s q →
      expectedSelfOverlap s.D q - imageGamma s.D (varianceMap s.D q) =
        s.term 3 q + s.term 4 q + s.term 5 q + s.term 6 q + s.rest q

def SeedMaskStatement : Prop := MaskTestStatement

def SeedBinaryStatement : Prop := BinaryTestStatement

def SeedTraceStatement : Prop :=
  OrderedTraceStatement → ∀ (s : Site) (η : Measure Level),
    η ≤ (freeMeasure s.D).restrict physicalInterior →
    ∀ i : Fin 8, AEStronglyMeasurable (s.term i) η

def SeedPredictorStatement : Prop :=
  ∀ β R far : ℝ, ∀ x : Band β R far, AEStronglyMeasurable x.s.predictor x.η

def SeedBandStatement : Prop :=
  ∀ β R far : ℝ, 0 < far → ∀ (x : Band β R far) (C H : ℝ), 0 ≤ C →
    AEStronglyMeasurable x.s.thermal x.η →
    (∀ q : Level, prescribedOriginal x.s.D q →
      |x.s.thermal q| ≤ C * (cdf x.s.D q + (varianceMap x.s.D q : ℝ)) *
        physicalThermalSquare x.s.D q) →
    (let v := bandValue x.s.D.s x.i
     (∫ q in {q : Level | v ≤ cdf x.s.D q},
       longitudinal x.s.D q + physicalThermalSquare x.s.D q ∂freeMeasure x.s.D) ≤
       H / (x.s.M * v)) →
    Paid x.η x.s.thermal (C * (2 + far) * H / x.s.M)

def ThermalStatement : Prop :=
  Uniform fun x b => Paid x.η x.s.thermal (b / x.s.M) ∧
    AEStronglyMeasurable x.s.predictor x.η

def SeedStatement : Prop := MeanSignTestStatement ∧ MaskTestStatement ∧ ThermalStatement

end
end SKSharp.EL
