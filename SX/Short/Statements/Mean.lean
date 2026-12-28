module

public import SX.Short.Statements.MeanHigh
public import SX.Short.Statements.MeanRest
public import EnergyDrawThermalLaw

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

namespace Mean

variable {s n} {x : ShortCase s n}

def quadCap (x : ShortCase s n) (y : Slice x) (k : ℕ) :=
  shortMeanC k * earlyMeanLog x.D true y.j 200 *
    (y.b * integratedVariance x.D y.μ + earlyMeanScale x.D true y.j)

def parity (f : ShortFrame x) (a : ℕ) : Prop :=
  ∀ᵐ p ∂x.η₀, |f.meanU p| ≤
    |rightCurvature x.D (varianceMap x.D p)| * varianceIntegrand x.D p +
    (a:ℝ)*x.v*physicalThermalSquare x.D p

def DrawStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) (p : Level),
    (∫ ω, (centeredSelf x.D p ω)^2 ∂Path.law x.D) = varianceIntegrand x.D p ∧
    (∫ ω, Energy.V x.D p ω + 2*Path.covarianceForm x.D p (Path.x x.D p ω) ω ∂Path.law x.D) =
      physicalThermalSquare x.D p

def ParityStatement : Prop :=
  DrawStatement → SeedParityStatement →
    ∀ s : ShortScope, ∃ a : ℕ, ∀ {n} {x : ShortCase s n} (f : ShortFrame x), Core f → parity f a

def CapStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) (y : Slice x) a l,
    AEStronglyMeasurable f.meanU x.η₀ → parity f a → x.ShockEst l →
      ShortBill y.μ f.meanU (y.b * integratedVariance x.D y.μ + (a:ℝ)*x.v*x.shock l)

def ShockRateStatement : Prop :=
  ∀ (s : ShortScope) (a l : ℕ), ∀ᶠ k : ℕ in atTop, ∀ n,
    ∀ (x : ShortCase s n) (y : Slice x),
    y.b * integratedVariance x.D y.μ + (a:ℝ)*x.v*x.shock l ≤ quadCap x y k

def QuadraticStatement : Prop :=
  ShortInputs → ShortFrequently (fun x f k => ∀ y : Slice x, ShortBill y.μ f.meanU (quadCap x y k))

def LinearStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) (y : Slice x) k,
    x.meanSeed f y.ζ y.j k → ShortBill x.η₀ f.meanMixed (cash x k) →
      ShortBill y.μ f.meanL (cash x k + x.W*listAbs y.μ f.meanValue)

def CombineStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) (y : Slice x) k,
    ShortBill y.μ f.meanL (cash x k + x.W*listAbs y.μ f.meanValue) →
    (∀ a ∈ Finset.Icc 3 4, ShortBill x.η₀ (f.meanHigh a) (cash x k)) →
    ShortBill y.μ f.meanRest (cash x k) →
    Integrable f.meanC y.μ ∧ listAbs y.μ f.meanL + listAbs y.μ f.meanC ≤
      shortMeanJ x k + x.W*listAbs y.μ f.meanValue

def ReserveStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) (j k : ℕ),
    shortMeanJ x k + shortSeedConstant (4*k) k*shortPolynomial j*1*x.r^3*
      (x.A^(-(1/100:ℝ))+x.A^(-(10:ℝ))*(shortDyadic j)^2) ≤
    shortMeanC k * earlyMeanLog x.D true j 200 * earlyMeanScale x.D true j

end Mean

structure ShortMeanInputs : Prop where
  chart : ShortPanelExistStatement
  labels : ShortPanelLabelsStatement
  count : ShortPanelCountStatement
  prune : ShortPruneStatement
  support : ShortSupportStatement
  arms : ShortArmsStatement
  replacement : ShortReplacementStatement
  lists : ShortMeanListStatement
  seeds : ShortSeedFamilyStatement
  base : GrowthBaseStatement
  cut : GrowthTruncationStatement

structure ShortMeanLeaves : Prop where
  base : Mean.BaseStatement
  point : Mean.PointStatement
  strict : Mean.StrictStatement
  trace : Mean.TraceStatement
  spin : Mean.SpinStatement
  physical : Mean.PhysicalStatement
  off : Mean.OffStatement
  fresh : Mean.FreshStatement
  identity : Mean.IdentityStatement
  growth : Mean.GrowthStatement
  frame : Mean.FrameStatement
  fifth : Mean.FifthStatement
  site : Mean.SiteStatement
  restore : Mean.RestoreStatement
  restoreRate : Mean.RestoreRateStatement
  table : Mean.TableStatement
  geometry : Mean.GeometryStatement
  regular : Mean.RegularStatement
  young : Mean.YoungStatement
  powers : Mean.PowersStatement
  blocks : Mean.BlocksStatement
  far : Mean.FarStatement
  sections : Mean.SectionsStatement
  slots : Mean.SlotsStatement
  sum : Mean.SumStatement
  tableRate : Mean.TableRateStatement
  draw : Mean.DrawStatement
  parity : Mean.ParityStatement
  cap : Mean.CapStatement
  shockRate : Mean.ShockRateStatement
  linear : Mean.LinearStatement
  combine : Mean.CombineStatement
  reserve : Mean.ReserveStatement

end
end SKSharp
