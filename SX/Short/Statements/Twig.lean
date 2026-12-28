module
public import SX.Short.Statements.TwigOrdered
public import SX.Short.Statements.TwigShift

@[expose] public section

namespace SKSharp
noncomputable section
open Twig

def TwigMomentsStatement : Prop :=
  ∀ f, ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ Often f (fun b => Trim b ∧ Therm b C ∧ Cube b K)

structure ShortTwigInputs : Prop where
  trim : TrimStatement
  therm : ThermStatement
  shell : ShellStatement
  predictor : PredictorStatement
  cube : CubeStatement
  side : SideLawStatement
  named : NamedStatement
  increment : IncrementStatement
  pruned : PrunedStatement
  borel : BorelStatement
  slope : SlopeStatement
  control : SumControlStatement
  full : FullStatement
  disconnect : DisconnectedStatement
  clip : ClipIdentityStatement
  replacement : ReplacementStatement
  raw : OrdRawStatement
  scalar : OrdScalarStatement
  physical : OrdPhysicalStatement
  ready : ReadyStatement
  word : WordStatement
  rawScale : RawScaleStatement
  scaled : ScaledStatement
  pair : PairPricesStatement
  cost : EnergyCostStatement
  resolution : ResolutionStatement
  axial : AxialStatement
  drift : DriftStatement
  remove : RemoveStatement
  trace : TraceStatement
  residual : ResidualStatement
  direction : PhysicalStatement
  unscaled : UnscaledStatement

end
end SKSharp
